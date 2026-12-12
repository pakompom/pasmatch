//! Verify Win32 import jumps through their actual IAT slots in both linked images.
use crate::{
    compiler::{build::Build, worker::Toolchain},
    inspect::coverage::n,
    native::{
        dccmap::MapFile,
        flow,
        image::{Image, Import},
        intervals,
        x86::Decoder,
    },
    util::{array, yes},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const THUNK_BYTES: u32 = 6;

#[derive(Debug, Deserialize, Serialize)]
pub(super) struct ImportBody {
    pub address: u32,
    pub bytes: usize,
    pub import: Import,
    pub reference: String,
    pub worker: String,
    pub reference_address: u32,
}

pub(super) fn physical_thunks(image: &Image) -> BTreeMap<Import, Vec<u32>> {
    let mut identities = BTreeMap::<_, Vec<_>>::new();
    // The instruction is FF 25 followed by a relocated absolute IAT address.
    // Consider every such jump, including possible duplicates absent from MAP.
    for &operand in &image.relocations {
        let Some(address) = operand.checked_sub(2) else {
            continue;
        };
        let Some(import) = image.imported_target(address) else {
            continue;
        };
        let Some(section) = image.section(address) else {
            continue;
        };
        if section.flags & 0x20000000 == 0
            || u64::from(address - section.address) + u64::from(THUNK_BYTES)
                > u64::from(section.raw_size)
            || image.has_relocation(address, 2)
            || operand
                .checked_add(1)
                .is_none_or(|next| image.has_relocation(next, 3))
        {
            continue;
        }
        // Keep export name case and distinguish ordinal imports from names.
        let identity = Import {
            dll: import.dll.to_ascii_lowercase(),
            name: import.name.clone(),
        };
        identities.entry(identity).or_default().push(address);
    }
    identities
}

// Relative offset, opcode ID and encoded width up to the reviewed call.
type InstructionPrefix = Vec<(u32, u32, usize)>;

struct CallSite {
    symbol: String,
    caller: String,
    offset: u32,
    length: u32,
    prefix: InstructionPrefix,
}

pub(super) struct Candidates {
    originals: BTreeMap<Import, Vec<u32>>,
    eligible: BTreeSet<u32>,
    sites: BTreeMap<u32, CallSite>,
}

/// Follow control flow to distinguish a call from bytes in a Delphi jump table.
fn call_site(
    image: &Image,
    decoder: &Decoder,
    start: u32,
    offset: u32,
    length: u32,
) -> Option<(u32, InstructionPrefix)> {
    let end = start.checked_add(length)?;
    let address = start.checked_add(offset)?;
    let flow = flow::decode(
        image,
        decoder,
        start,
        &[(start, end)],
        &flow::Symbols::default(),
    )
    .ok()?;
    let call = flow.instructions.iter().find(|i| i.address == address)?;
    if !matches!(call.bytes.as_slice(), [0xe8 | 0xe9, _, _, _, _]) {
        return None;
    }
    let displacement = i32::from_le_bytes(call.bytes[1..].try_into().ok()?);
    let prefix = flow
        .instructions
        .iter()
        .filter(|i| i.address <= address)
        .map(|i| (i.address - start, i.id, i.bytes.len()))
        .collect();
    Some((call.end().wrapping_add_signed(displacement), prefix))
}

impl Candidates {
    pub fn new(inventory: &Value, native: &Image, retained: &BTreeSet<u32>) -> Result<Self> {
        let functions = array(inventory, "functions");
        let mut imports = BTreeSet::new();
        let mut complete = BTreeSet::new();
        let mut occupied = Vec::new();
        for row in functions {
            let address = n(row, "ea");
            let end = address.checked_add(THUNK_BYTES);
            if yes(row, "import_thunk") {
                imports.insert(address);
                if !retained.contains(&address)
                    && n(row, "size") == THUNK_BYTES
                    && end.is_some_and(|end| row["chunks"] == json!([[address, end]]))
                {
                    complete.insert(address);
                    continue;
                }
            }
            occupied.extend(array(row, "chunks").iter().map(|chunk| {
                (
                    chunk[0].as_u64().unwrap() as u32,
                    chunk[1].as_u64().unwrap() as u32,
                )
            }));
        }
        let occupied = intervals::merge(occupied)?;
        complete.retain(|&address| {
            let end = address + THUNK_BYTES;
            let position = occupied.partition_point(|&(_, high)| high <= address);
            !occupied.get(position).is_some_and(|&(low, _)| low < end)
                && !imports
                    .range(..address)
                    .next_back()
                    .is_some_and(|&other| address - other < THUNK_BYTES)
                && imports.range(address + 1..end).next().is_none()
        });
        Ok(Self {
            originals: physical_thunks(native),
            eligible: complete,
            sites: BTreeMap::new(),
        })
    }

    pub fn with_call_sites(
        mut self,
        inventory: &Value,
        native: &Image,
        catalog: &crate::project::library::Library,
    ) -> Result<Self> {
        let rows = &catalog.stock_import_sites;
        if rows.is_empty() {
            return Ok(self);
        }
        ensure!(
            catalog
                .input_sha256
                .as_deref()
                .is_some_and(|sha| sha.eq_ignore_ascii_case(&native.file_sha256())),
            "Import call-site catalog belongs to a different PE"
        );
        let functions = array(inventory, "functions")
            .iter()
            .map(|f| (n(f, "ea"), f))
            .collect::<BTreeMap<_, _>>();
        let decoder = Decoder::new()?;
        for row in rows {
            let thunk = row.address;
            let start = row.caller;
            let offset = row.offset;
            let read_symbol = |s: &str| -> Result<String> {
                ensure!(
                    s.split_once('.')
                        .is_some_and(|(u, n)| !u.is_empty() && !n.is_empty()),
                    "Import call site needs a unit-qualified MAP symbol"
                );
                Ok(s.to_ascii_lowercase())
            };
            let end = start
                .checked_add(offset)
                .and_then(|site| site.checked_add(5));
            let high = functions
                .get(&start)
                .and_then(|f| {
                    array(f, "chunks").iter().find_map(|chunk| {
                        let high = u32::try_from(chunk[1].as_u64()?).ok()?;
                        (chunk[0].as_u64() == Some(u64::from(start))
                            && end.is_some_and(|end| end <= high))
                        .then_some(high)
                    })
                })
                .with_context(|| {
                    format!("Import call site lies outside its indexed caller {start:#x}")
                })?;
            let length = high - start;
            let (target, prefix) = call_site(native, &decoder, start, offset, length)
                .with_context(|| {
                    format!("Invalid native import call site {start:#x}+{offset:#x} for {thunk:#x}")
                })?;
            ensure!(
                target == thunk && native.imported_target(thunk).is_some(),
                "Import call site {start:#x}+{offset:#x} does not call {thunk:#x}"
            );
            let site = CallSite {
                symbol: read_symbol(&row.symbol)?,
                caller: read_symbol(&row.caller_symbol)?,
                offset,
                length,
                prefix,
            };
            ensure!(
                self.sites.insert(thunk, site).is_none(),
                "Duplicate import call site for {thunk:#x}"
            );
        }
        Ok(self)
    }

    pub fn compare(
        &self,
        image: &Image,
        map: &MapFile,
        reference: &str,
        worker: &str,
    ) -> Vec<ImportBody> {
        let linked = physical_thunks(image);
        let mut names = BTreeMap::<String, BTreeSet<u32>>::new();
        let mut labels = BTreeMap::<_, BTreeSet<_>>::new();
        for s in map.symbols.iter().filter(|s| s.section == 1) {
            names
                .entry(s.name.to_ascii_lowercase())
                .or_default()
                .insert(s.address);
            labels
                .entry(s.address)
                .or_default()
                .insert(s.name.to_ascii_lowercase());
        }
        let decoder = Decoder::new().ok();
        let mut result = Vec::new();
        for (import, original) in &self.originals {
            let Some(rebuilt) = linked.get(import) else {
                continue;
            };
            for &address in original.iter().filter(|a| self.eligible.contains(a)) {
                let reference_address = if original.len() == 1 && rebuilt.len() == 1 {
                    rebuilt[0]
                } else {
                    let Some(site) = self.sites.get(&address) else {
                        continue;
                    };
                    // Require a complete catalog for this repeated DLL/export, including
                    // any physical copy outside the indexed/eligible set.
                    if !original.iter().all(|a| self.sites.contains_key(a)) {
                        continue;
                    }
                    let Some(targets) = names.get(&site.symbol) else {
                        continue;
                    };
                    let normalized = |symbol: &str, addr| {
                        map.unit_at(addr).is_some_and(|u| {
                            symbol
                                .split_once('.')
                                .is_some_and(|(unit, _)| unit.eq_ignore_ascii_case(u))
                        })
                    };
                    let siblings = original
                        .iter()
                        .filter(|a| self.sites[a].symbol == site.symbol)
                        .collect::<BTreeSet<_>>();
                    // Delphi can publish two overloads with identical MAP spellings.
                    // Require every such physical entry in this build and verify the
                    // call selects its own occurrence in declaration order.
                    let candidates = targets
                        .iter()
                        .filter(|a| rebuilt.contains(a) && normalized(&site.symbol, **a))
                        .collect::<Vec<_>>();
                    if candidates.len() != siblings.len() || targets.len() != siblings.len() {
                        continue;
                    }
                    let Some(rank) = siblings.iter().position(|&&a| a == address) else {
                        continue;
                    };
                    let target = *candidates[rank];
                    if labels[&target].len() != 1 {
                        continue;
                    }
                    let Some(callers) = names.get(&site.caller) else {
                        continue;
                    };
                    let Some(decoder) = &decoder else {
                        continue;
                    };
                    let calls = callers
                        .iter()
                        .filter_map(|&caller| {
                            let end = caller.checked_add(site.offset)?.checked_add(5)?;
                            if !normalized(&site.caller, caller)
                                || !map
                                    .contributions
                                    .iter()
                                    .any(|&(low, high, _)| low <= caller && end <= high)
                                || labels.range(caller + 1..end).next().is_some()
                            {
                                return None;
                            }
                            let (destination, prefix) =
                                call_site(image, decoder, caller, site.offset, site.length)?;
                            (prefix == site.prefix).then_some(destination)
                        })
                        .collect::<Vec<_>>();
                    if calls.as_slice() != [target] {
                        continue;
                    }
                    target
                };
                let Some(end) = reference_address.checked_add(THUNK_BYTES) else {
                    continue;
                };
                if labels.contains_key(&reference_address)
                    && map
                        .contributions
                        .iter()
                        .any(|&(lo, hi, _)| lo <= reference_address && end <= hi)
                {
                    result.push(ImportBody {
                        address,
                        bytes: THUNK_BYTES as usize,
                        import: import.clone(),
                        reference: reference.to_owned(),
                        worker: worker.to_owned(),
                        reference_address,
                    });
                }
            }
        }
        result
    }

    pub fn compare_build(&self, build: &Build, tc: &Toolchain) -> Result<Vec<ImportBody>> {
        let map = MapFile::parse_image(&build.map_data, &build.image_data)?;
        let image = Image::parse(build.image_data.clone())?;
        let reference = build.executable.file_name().unwrap().to_string_lossy();
        Ok(self.compare(&image, &map, &reference, &tc.worker))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::{dccmap::Symbol, image::ImportName};

    fn image(base: u32, imports: &[(u32, &str, ImportName)]) -> Image {
        image_with_calls(base, imports, &[])
    }

    fn image_with_calls(
        base: u32,
        imports: &[(u32, &str, ImportName)],
        calls: &[(u32, u32)],
    ) -> Image {
        let mut bytes = vec![0u8; 256];
        for &(caller, target) in calls {
            let offset = caller as usize;
            bytes[offset] = 0x50;
            bytes[offset + 1] = 0xe8;
            bytes[offset + 2..offset + 6]
                .copy_from_slice(&target.wrapping_sub(caller + 6).to_le_bytes());
            bytes[offset + 6] = 0xc3;
        }
        let mut relocations = Vec::new();
        let mut slots = BTreeMap::new();
        for (index, (offset, dll, name)) in imports.iter().enumerate() {
            let slot = base + 128 + (index as u32 * 4);
            let start = *offset as usize;
            bytes[start..start + 2].copy_from_slice(&[0xFF, 0x25]);
            bytes[start + 2..start + 6].copy_from_slice(&slot.to_le_bytes());
            relocations.push(base + offset + 2);
            slots.insert(
                slot,
                Import {
                    dll: (*dll).into(),
                    name: name.clone(),
                },
            );
        }
        let mut image = Image::fixture(base, bytes, relocations);
        image.imports = slots;
        image
    }

    fn named(name: &str) -> ImportName {
        ImportName::Name(name.into())
    }

    fn indexed(address: u32, size: u32) -> Value {
        json!({"ea": address, "size": size, "chunks": [[address, address + size]], "import_thunk": true})
    }

    fn map(base: u32, offsets: &[u32]) -> MapFile {
        MapFile {
            symbols: offsets
                .iter()
                .enumerate()
                .map(|(i, offset)| Symbol {
                    address: base + offset,
                    section: 1,
                    name: format!("Fixture.Import{i}"),
                })
                .collect(),
            contributions: vec![(base, base + 128, "Fixture".into())],
            storage: Vec::new(),
        }
    }

    #[test]
    fn exact_thunks_use_dll_and_precisely_typed_export_identity() -> Result<()> {
        let native = image(
            0x1000,
            &[
                (0, "KERNEL32.DLL", named("Find")),
                (8, "FIRST.DLL", named("Close")),
                (16, "USER32.DLL", named("Focus")),
                (24, "FIRST.DLL", ImportName::Ordinal(23)),
                (32, "SECOND.DLL", ImportName::Ordinal(41)),
            ],
        );
        let rebuilt = image(
            0x3000,
            &[
                (8, "kernel32.dll", named("Find")),
                (16, "different.dll", named("Close")),
                (24, "user32.dll", named("focus")),
                (32, "first.dll", named("23")),
                (40, "second.dll", ImportName::Ordinal(41)),
            ],
        );
        let functions = [0, 8, 16, 24, 32].map(|offset| indexed(0x1000 + offset, 6));
        let inventory = json!({"functions": functions});
        let imports = Candidates::new(&inventory, &native, &BTreeSet::new())?;
        let result = imports.compare(
            &rebuilt,
            &map(0x3000, &[8, 16, 24, 32, 40]),
            "built.exe",
            "compiler",
        );
        assert_eq!(
            result
                .iter()
                .map(|body| (body.address, body.reference_address, body.bytes))
                .collect::<Vec<_>>(),
            [(0x1000, 0x3008, 6), (0x1020, 0x3028, 6)]
        );
        assert_eq!(result[0].import.dll, "kernel32.dll");
        assert_eq!(result[1].import.name, ImportName::Ordinal(41));
        assert_eq!(result[0].reference, "built.exe");
        assert_eq!(result[0].worker, "compiler");
        Ok(())
    }

    #[test]
    fn multiple_physical_thunks_are_ambiguous_even_with_one_label() -> Result<()> {
        let make = |base, offsets: &[u32]| {
            let thunks: Vec<_> = offsets
                .iter()
                .map(|&offset| (offset, "example.dll", named("Run")))
                .collect();
            image(base, &thunks)
        };
        let inventory = json!({"functions": [indexed(0x1000, 6)]});
        let rebuilt = make(0x3000, &[0]);
        let duplicate_native = make(0x1000, &[0, 8]);
        let imports = Candidates::new(&inventory, &duplicate_native, &BTreeSet::new())?;
        assert!(
            imports
                .compare(&rebuilt, &map(0x3000, &[0]), "built.exe", "compiler")
                .is_empty()
        );

        let native = make(0x1000, &[0]);
        let duplicate_rebuilt = make(0x3000, &[0, 8]);
        let imports = Candidates::new(&inventory, &native, &BTreeSet::new())?;
        assert!(
            imports
                .compare(
                    &duplicate_rebuilt,
                    &map(0x3000, &[0]),
                    "built.exe",
                    "compiler"
                )
                .is_empty()
        );
        assert_eq!(
            imports
                .compare(&rebuilt, &map(0x3000, &[0, 0]), "built.exe", "compiler")
                .len(),
            1
        );
        Ok(())
    }

    #[test]
    fn qualified_call_sites_distinguish_identical_export_overloads() -> Result<()> {
        let group = [
            (0, "example.dll", named("Run")),
            (8, "example.dll", named("Run")),
        ];
        let native = image_with_calls(0x1000, &group, &[(32, 0), (48, 8)]);
        let inventory = json!({"functions":[indexed(0x1000,6),indexed(0x1008,6),
            {"ea":0x1020,"chunks":[[0x1020,0x1027]]},{"ea":0x1030,"chunks":[[0x1030,0x1037]]}]});
        let mut catalog = json!({"input_sha256":native.file_sha256(),"stock_import_sites":[
            {"address":"0x1000","symbol":"Fixture.Run","caller":"0x1020","caller_symbol":"Fixture.First","offset":1},
            {"address":"0x1008","symbol":"Fixture.Run","caller":"0x1030","caller_symbol":"Fixture.Second","offset":1}]});
        let make = |c: &Value| {
            Candidates::new(&inventory, &native, &BTreeSet::new())?.with_call_sites(
                &inventory,
                &native,
                &serde_json::from_value(c.clone())?,
            )
        };
        let candidates = make(&catalog)?;
        let map_for = |base, offsets: &[(u32, &str)]| {
            let mut map = map(base, &[]);
            for &(offset, name) in offsets {
                map.symbols.push(Symbol {
                    section: 1,
                    address: base + offset,
                    name: format!("Fixture.{name}"),
                });
            }
            map
        };
        let labels = [(0, "Run"), (8, "Run"), (32, "First"), (48, "Second")];
        let rebuilt = image_with_calls(0x3000, &group, &[(32, 0), (48, 8)]);
        let mapped = map_for(0x3000, &labels);
        let matches = candidates.compare(&rebuilt, &mapped, "both.exe", "default");
        assert_eq!(
            matches
                .iter()
                .map(|b| (b.address, b.reference_address))
                .collect::<Vec<_>>(),
            [(0x1000, 0x3000), (0x1008, 0x3008)]
        );
        let exchanged = image_with_calls(0x3000, &group, &[(32, 8), (48, 0)]);
        assert!(
            candidates
                .compare(&exchanged, &mapped, "both.exe", "default")
                .is_empty()
        );
        // Each partial donor retains a different caller of the only physical
        // overload. Combining workers must never reuse that one declaration.
        for (base, caller, name, worker) in [
            (0x3000, 32, "First", "first"),
            (0x5000, 48, "Second", "second"),
        ] {
            let partial = image_with_calls(base, &group[..1], &[(caller, 0)]);
            let map = map_for(base, &[(0, "Run"), (caller, name)]);
            assert!(
                candidates
                    .compare(&partial, &map, "partial.exe", worker)
                    .is_empty()
            );
        }
        let mut aliases = map_for(0x3000, &labels);
        aliases.symbols.push(Symbol {
            address: 0x3000,
            section: 1,
            name: "Fixture.Alias".into(),
        });
        assert_eq!(
            candidates
                .compare(&rebuilt, &aliases, "both.exe", "default")
                .len(),
            1
        );
        catalog["stock_import_sites"].as_array_mut().unwrap().pop();
        assert!(
            make(&catalog)?
                .compare(&rebuilt, &mapped, "both.exe", "default")
                .is_empty()
        );
        catalog["stock_import_sites"][0]["offset"] = json!(2);
        assert!(make(&catalog).is_err());
        Ok(())
    }

    #[test]
    fn requires_exact_native_extent_and_executable_relocated_linked_code() -> Result<()> {
        let native = image(0x1000, &[(0, "example.dll", named("Run"))]);
        let mut rebuilt = image(0x3000, &[(0, "example.dll", named("Run"))]);
        let linked = map(0x3000, &[0]);
        let inventory = json!({"functions": [indexed(0x1000, 6)]});
        let excess = json!({"functions": [indexed(0x1000, 7)]});
        let overlap = json!({"functions": [indexed(0x1000, 6), {"ea": 0x1005, "size": 1, "chunks": [[0x1005, 0x1006]]}]});
        for (rows, retained) in [
            (&excess, BTreeSet::new()),
            (&overlap, BTreeSet::new()),
            (&inventory, BTreeSet::from([0x1000])),
        ] {
            let imports = Candidates::new(rows, &native, &retained)?;
            assert!(
                imports
                    .compare(&rebuilt, &linked, "built.exe", "compiler")
                    .is_empty()
            );
        }
        let imports = Candidates::new(&inventory, &native, &BTreeSet::new())?;
        assert!(
            imports
                .compare(&rebuilt, &map(0x3000, &[]), "built.exe", "compiler")
                .is_empty()
        );
        rebuilt.sections[0].flags &= !0x20000000;
        assert!(
            imports
                .compare(&rebuilt, &linked, "built.exe", "compiler")
                .is_empty()
        );
        rebuilt.sections[0].flags |= 0x20000000;
        rebuilt.relocations.clear();
        assert!(
            imports
                .compare(&rebuilt, &linked, "built.exe", "compiler")
                .is_empty()
        );
        Ok(())
    }
}
