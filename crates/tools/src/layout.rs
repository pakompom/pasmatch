//! Physical PE layout and named startup rows, independent of routine byte matching.
use pasmatch::pascal::model::DeclKind;
mod data;
mod ledger;
mod libraries;
mod references;

use anyhow::{Context, Result, ensure};
use goblin::pe::PE;
use pasmatch::{
    compiler::{build, worker::Toolchain},
    matching::{
        symbols::{Symbols, unit},
        unit_entries::{self, StartupTable},
    },
    native::{
        dccmap::{MapFile, Symbol},
        image::Image,
        index::NativeIndex,
        resources::{self, Key, PackageInfo},
        x86::Decoder,
    },
    project::Project,
    util::{array, string},
};
use serde::Serialize;
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    fs,
    path::Path,
};

#[derive(Serialize)]
struct Section {
    name: String,
    address: u32,
    virtual_size: u32,
    file_offset: u32,
    file_size: u32,
    flags: u32,
}
#[derive(Serialize)]
struct PeLayout {
    file_bytes: usize,
    image_base: u64,
    entry: u64,
    timestamp: u32,
    image_size: u32,
    section_alignment: u32,
    file_alignment: u32,
    subsystem: u16,
    sections: Vec<Section>,
    import_slots: usize,
    exports: usize,
    relocation_slots: usize,
}
impl PeLayout {
    fn read(bytes: &[u8], image: &Image) -> Result<Self> {
        let pe = PE::parse(bytes)?;
        let header = pe
            .header
            .optional_header
            .context("PE optional header missing")?;
        Ok(Self {
            file_bytes: bytes.len(),
            image_base: pe.image_base as u64,
            entry: pe.image_base as u64 + pe.entry as u64,
            timestamp: pe.header.coff_header.time_date_stamp,
            image_size: header.windows_fields.size_of_image,
            section_alignment: header.windows_fields.section_alignment,
            file_alignment: header.windows_fields.file_alignment,
            subsystem: header.windows_fields.subsystem,
            sections: pe
                .sections
                .iter()
                .map(|s| {
                    Ok(Section {
                        name: s.name()?.into(),
                        address: image
                            .base
                            .checked_add(s.virtual_address)
                            .context("section address overflow")?,
                        virtual_size: s.virtual_size,
                        file_offset: s.pointer_to_raw_data,
                        file_size: s.size_of_raw_data,
                        flags: s.characteristics,
                    })
                })
                .collect::<Result<_>>()?,
            import_slots: image.imports.len(),
            exports: pe.exports.len(),
            relocation_slots: image.relocations.len(),
        })
    }
}
#[derive(Serialize)]
struct SectionComparison {
    name: String,
    native_bytes: usize,
    rebuilt_bytes: usize,
    equal_bytes: usize,
    first_difference: Option<usize>,
    identical_bytes: bool,
    identical_layout: bool,
}
fn compare_sections(
    original: &[u8],
    native: &PeLayout,
    rebuilt_bytes: &[u8],
    rebuilt: &PeLayout,
) -> Result<Vec<SectionComparison>> {
    let names = native
        .sections
        .iter()
        .chain(&rebuilt.sections)
        .map(|s| s.name.as_str())
        .collect::<BTreeSet<_>>();
    let bytes = |file: &[u8], section: Option<&Section>| -> Result<Vec<u8>> {
        let Some(section) = section else {
            return Ok(Vec::new());
        };
        let start = section.file_offset as usize;
        let end = start
            .checked_add(section.file_size as usize)
            .context("Section file range overflow")?;
        Ok(file
            .get(start..end)
            .context("Section exceeds PE file")?
            .to_vec())
    };
    names
        .into_iter()
        .map(|name| {
            let a = native.sections.iter().find(|s| s.name == name);
            let b = rebuilt.sections.iter().find(|s| s.name == name);
            let left = bytes(original, a)?;
            let right = bytes(rebuilt_bytes, b)?;
            let first_difference = left
                .iter()
                .zip(&right)
                .position(|(a, b)| a != b)
                .or_else(|| (left.len() != right.len()).then_some(left.len().min(right.len())));
            Ok(SectionComparison {
                name: name.into(),
                native_bytes: left.len(),
                rebuilt_bytes: right.len(),
                equal_bytes: left.iter().zip(&right).filter(|(a, b)| a == b).count(),
                first_difference,
                identical_bytes: a.is_some() && b.is_some() && left == right,
                identical_layout: a.zip(b).is_some_and(|(a, b)| {
                    a.address == b.address
                        && a.virtual_size == b.virtual_size
                        && a.file_offset == b.file_offset
                        && a.file_size == b.file_size
                        && a.flags == b.flags
                }),
            })
        })
        .collect()
}

#[derive(Clone, Serialize)]
struct Anchor {
    name: String,
    unit: String,
    native: u32,
    rebuilt: u32,
}

/// Operand matching may treat identical implementations as interchangeable.
/// A physical library anchor needs the same qualified name in both inventories.
fn named_library_anchors(
    catalog: &pasmatch::project::library::Library,
    native_sha256: &str,
    map: &MapFile,
) -> Result<BTreeMap<String, (u32, u32)>> {
    if !catalog
        .input_sha256
        .as_deref()
        .is_some_and(|s| s.eq_ignore_ascii_case(native_sha256))
    {
        return Ok(BTreeMap::new());
    }
    let mut names = BTreeMap::<String, (BTreeSet<u32>, BTreeSet<u32>)>::new();
    for row in catalog.routines(true) {
        if row
            .symbol
            .split_once('.')
            .is_some_and(|(owner, _)| row.unit.eq_ignore_ascii_case(owner))
        {
            names
                .entry(row.symbol.to_ascii_lowercase())
                .or_default()
                .0
                .insert(row.address);
        }
    }
    for symbol in map.symbols.iter().filter(|s| s.section == 1) {
        if let Some((_, rebuilt)) = names.get_mut(&symbol.name.to_ascii_lowercase())
            && let Some((unit, _)) = symbol.name.split_once('.')
            && map
                .unit_at(symbol.address)
                .is_some_and(|u| u.eq_ignore_ascii_case(unit))
        {
            rebuilt.insert(symbol.address);
        }
    }
    Ok(names
        .into_iter()
        .filter(|(_, (native, rebuilt))| native.len() == 1 && rebuilt.len() == 1)
        .map(|(name, (native, rebuilt))| {
            (name, (*native.first().unwrap(), *rebuilt.first().unwrap()))
        })
        .collect())
}

#[derive(Serialize)]
struct UnitLayout {
    unit: String,
    anchors: usize,
    same_address: usize,
    native_first: u32,
    rebuilt_first: u32,
    min_shift: i64,
    max_shift: i64,
    order_preserved: bool,
    inversions: Vec<(Anchor, Anchor)>,
}
fn units(anchors: &[Anchor]) -> Vec<UnitLayout> {
    let mut grouped: BTreeMap<&str, Vec<&Anchor>> = BTreeMap::new();
    for a in anchors {
        grouped.entry(&a.unit).or_default().push(a);
    }
    let mut out = Vec::new();
    for (unit, mut rows) in grouped {
        rows.sort_by_key(|r| (r.native, r.rebuilt));
        let shifts = rows
            .iter()
            .map(|r| i64::from(r.rebuilt) - i64::from(r.native));
        out.push(UnitLayout {
            unit: unit.into(),
            anchors: rows.len(),
            same_address: rows.iter().filter(|r| r.native == r.rebuilt).count(),
            native_first: rows[0].native,
            rebuilt_first: rows.iter().map(|r| r.rebuilt).min().unwrap(),
            min_shift: shifts.clone().min().unwrap(),
            max_shift: shifts.max().unwrap(),
            order_preserved: rows.windows(2).all(|p| p[0].rebuilt <= p[1].rebuilt),
            inversions: rows
                .windows(2)
                .filter(|p| p[0].rebuilt > p[1].rebuilt)
                .map(|p| (p[0].clone(), p[1].clone()))
                .collect(),
        });
    }
    out.sort_by_key(|u| u.native_first);
    out
}
#[derive(Serialize)]
struct StartupRow {
    unit: String,
    native_index: usize,
    rebuilt_index: Option<usize>,
    native_init: u32,
    native_fini: u32,
    rebuilt_init: Option<u32>,
    rebuilt_fini: Option<u32>,
}
#[derive(Serialize)]
struct Layout {
    executable: String,
    identical_file: bool,
    identical_non_debug_sections: bool,
    section_comparisons: Vec<SectionComparison>,
    identical_startup: bool,
    native: PeLayout,
    rebuilt: PeLayout,
    native_startup: StartupTable,
    rebuilt_startup: StartupTable,
    startup_rows: Vec<StartupRow>,
    anchors: Vec<Anchor>,
    units: Vec<UnitLayout>,
    native_package: PackageInfo,
    rebuilt_package: PackageInfo,
    resources: Vec<ResourceDifference>,
    libraries: libraries::Libraries,
    missing_initializers: Vec<data::Initializer>,
    byte_ledger: ledger::Ledger,
    native_unit_limits: Value,
    rebuilt_contributions: Vec<pasmatch::native::dccmap::Contribution>,
    seconds: f64,
    compiler_invoked: bool,
    compiler_seconds: f64,
    compiler_reused: bool,
    import_differences: Vec<Value>,
}

#[derive(Serialize)]
struct ResourceDifference {
    kind: Key,
    name: Key,
    language: u32,
    native_bytes: Option<usize>,
    rebuilt_bytes: Option<usize>,
    identical: bool,
}
fn resource_evidence(
    original: &[u8],
    native: &Image,
    file: &[u8],
    rebuilt: &Image,
) -> Result<(PackageInfo, PackageInfo, Vec<ResourceDifference>)> {
    let a = resources::read(original, native)?;
    let b = resources::read(file, rebuilt)?;
    let package = |rows: &[resources::Resource<'_>]| {
        let data = rows
            .iter()
            .find(|r| r.kind == Key::Id(10) && r.name == Key::Name("PACKAGEINFO".into()))
            .context("Missing PACKAGEINFO resource")?;
        PackageInfo::parse(data.data)
    };
    let keys = a
        .iter()
        .chain(&b)
        .map(|r| (&r.kind, &r.name, r.language))
        .collect::<BTreeSet<_>>();
    let mut differences = Vec::new();
    for (kind, name, language) in keys {
        let find = |rows: &[resources::Resource<'_>]| {
            rows.iter()
                .position(|r| &r.kind == kind && &r.name == name && r.language == language)
        };
        let x = find(&a).map(|i| a[i].data);
        let y = find(&b).map(|i| b[i].data);
        differences.push(ResourceDifference {
            kind: kind.clone(),
            name: name.clone(),
            language,
            native_bytes: x.map(<[u8]>::len),
            rebuilt_bytes: y.map(<[u8]>::len),
            identical: x == y,
        });
    }
    Ok((package(&a)?, package(&b)?, differences))
}
fn address(row: &Value, field: &str) -> Result<u32> {
    let text = row[field]
        .as_str()
        .with_context(|| format!("Missing {field} address"))?;
    Ok(u32::from_str_radix(text.trim_start_matches("0x"), 16)?)
}
fn startup_rows(
    evidence: &Value,
    native: &StartupTable,
    rebuilt: &StartupTable,
    linked: &[Symbol],
    project: &Project,
) -> Result<Vec<StartupRow>> {
    let entries = unit_entries::entries(project)?;
    let mut out = Vec::new();
    for row in array(&evidence["startup"], "entries") {
        let name = string(row, "unit");
        let init = address(row, "init")?;
        let fini = address(row, "fini")?;
        let positions = native
            .pairs
            .iter()
            .enumerate()
            .filter(|(_, p)| **p == (init, fini))
            .map(|(i, _)| i)
            .collect::<Vec<_>>();
        ensure!(
            positions.len() == 1,
            "Native startup evidence for {name} is not unique or no longer matches the binary"
        );
        // The root's maintained filename and actual program name can differ.
        let linked_name = entries
            .iter()
            .find(|e| e.address == fini)
            .and_then(|e| e.linked_unit.as_deref())
            .unwrap_or(name);
        let finalizers: BTreeSet<_> = linked
            .iter()
            .filter(|s| {
                s.name
                    .eq_ignore_ascii_case(&format!("{linked_name}.finalization"))
            })
            .map(|s| s.address)
            .collect();
        let candidates = rebuilt
            .pairs
            .iter()
            .enumerate()
            .filter(|(_, (_, f))| *f != 0 && finalizers.contains(f))
            .collect::<Vec<_>>();
        let found = if candidates.len() == 1 {
            Some(candidates[0])
        } else {
            None
        };
        out.push(StartupRow {
            unit: name.into(),
            native_index: positions[0],
            rebuilt_index: found.map(|r| r.0),
            native_init: init,
            native_fini: fini,
            rebuilt_init: found.map(|r| r.1.0),
            rebuilt_fini: found.map(|r| r.1.1),
        });
    }
    for (i, &(init, fini)) in native.pairs.iter().enumerate() {
        if !out.iter().any(|r| r.native_index == i) {
            out.push(StartupRow {
                unit: String::new(),
                native_index: i,
                rebuilt_index: None,
                native_init: init,
                native_fini: fini,
                rebuilt_init: None,
                rebuilt_fini: None,
            });
        }
    }
    out.sort_by_key(|r| r.native_index);
    Ok(out)
}
impl Layout {
    fn at(&self, address: u32, json_output: bool) -> Result<String> {
        let initializers: Vec<_> = self
            .missing_initializers
            .iter()
            .filter(|r| r.native <= address && address < r.native + r.size as u32)
            .collect();
        let spans: Vec<_> = self
            .byte_ledger
            .spans
            .iter()
            .filter(|s| {
                s.address
                    .is_some_and(|a| a <= address && address < a + s.end - s.offset)
            })
            .collect();
        let libraries: Vec<_> = self
            .libraries
            .routines
            .iter()
            .filter(|r| {
                r.indexed_chunks
                    .iter()
                    .any(|(a, b)| *a <= address && address < *b)
            })
            .collect();
        let refs: Vec<_> = self
            .libraries
            .reference_pairs
            .iter()
            .filter(|r| {
                r.native == address
                    || r.witnesses
                        .iter()
                        .any(|w| w.native_site == address || w.routine == address)
            })
            .collect();
        if json_output {
            return Ok(serde_json::to_string_pretty(
                &serde_json::json!({"address":address,"spans":spans,"libraries":libraries,"references":refs,"missing_initializers":initializers}),
            )? + "\n");
        }
        let mut out = format!("Native address {address:08X}\n");
        for row in initializers {
            let _ = writeln!(
                out,
                "  Missing source initializer: {} ({})",
                row.name, row.source
            );
            if let Some(value) = &row.value {
                let _ = writeln!(out, "    = {value}");
            } else if let Some(issue) = &row.issue {
                let _ = writeln!(out, "    {issue}");
            }
        }
        for span in spans {
            if let Some(unit) = &span.context_unit {
                let _ = writeln!(out, "  Unit context: {unit} (ownership bracket)");
            }
            let _ = writeln!(
                out,
                "  {} {:08X}..{:08X}; file {:08X}..{:08X}; {}",
                span.section,
                span.address.unwrap(),
                span.address.unwrap() + span.end - span.offset,
                span.offset,
                span.end,
                span.kind
            );
            for claim in &span.claims {
                let _ = writeln!(
                    out,
                    "    {}: {} ({})",
                    claim.owner.as_deref().unwrap_or("—"),
                    claim.name,
                    claim.basis
                );
            }
        }
        for r in libraries {
            let _ = writeln!(out, "  {}: {}", r.name, r.status);
            if let Some(c) = &r.comparison {
                let _ = writeln!(out, "{}", c.render(8));
            }
        }
        for r in refs.iter().take(30) {
            let _ = writeln!(
                out,
                "  Reference {:08X} → {:08X}: {} uses; {}{}; {}",
                r.native,
                r.rebuilt,
                r.witnesses.len(),
                if r.established {
                    "established"
                } else {
                    "candidate only"
                },
                if r.conflicting { ", conflicting" } else { "" },
                r.identity
                    .as_deref()
                    .map(str::to_owned)
                    .unwrap_or_else(|| r.rebuilt_names.join(", "))
            );
            if let (Some(a), Some(b)) = (r.native_pointee, r.rebuilt_pointee) {
                let _ = writeln!(out, "    Relocated cell value: {a:08X} → {b:08X}");
            }
            for w in r.witnesses.iter().take(4) {
                let _ = writeln!(
                    out,
                    "    {} at {:08X} → {:08X}, routine {:08X}",
                    w.kind, w.native_site, w.rebuilt_site, w.routine
                );
            }
        }
        if refs.len() > 30 {
            let _ = writeln!(
                out,
                "  {} further reference pairs in --json",
                refs.len() - 30
            );
        }
        if out.lines().count() == 1 {
            let _ = writeln!(
                out,
                "  No file-backed range or RTL operand witness; inspect virtual storage in --json."
            );
        }
        Ok(out)
    }
    fn text(&self, details: bool, selected: Option<&str>) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "Physical executable layout (native → rebuilt)");
        if self.compiler_invoked {
            let _ = writeln!(
                out,
                "Build: {} (smart linked; no matching exports or address trampolines)",
                self.executable
            );
        } else {
            let _ = writeln!(
                out,
                "Executable: {} (existing artifact; no compiler invoked)",
                self.executable
            );
        }
        let _ = writeln!(
            out,
            "Files: {} → {} bytes; byte-identical: {}",
            self.native.file_bytes, self.rebuilt.file_bytes, self.identical_file
        );
        let _ = writeln!(
            out,
            "Non-debug section bytes and layout identical: {} (PE headers and debug metadata are separate)",
            self.identical_non_debug_sections
        );
        let _ = writeln!(
            out,
            "Native DATA globals without source initializers: {} ({} decoded; use --at HEX or --json)",
            self.missing_initializers.len(),
            self.missing_initializers
                .iter()
                .filter(|r| r.value.is_some())
                .count()
        );
        let _ = writeln!(
            out,
            "Image base: {:08X} → {:08X}; entry: {:08X} → {:08X}",
            self.native.image_base, self.rebuilt.image_base, self.native.entry, self.rebuilt.entry
        );
        let _ = writeln!(
            out,
            "Imports: {} → {}; exports: {} → {}; relocations: {} → {}",
            self.native.import_slots,
            self.rebuilt.import_slots,
            self.native.exports,
            self.rebuilt.exports,
            self.native.relocation_slots,
            self.rebuilt.relocation_slots
        );
        let _ = writeln!(
            out,
            "Section       Native VA    Rebuilt VA      Virtual bytes       File bytes"
        );
        let names = self
            .native
            .sections
            .iter()
            .chain(&self.rebuilt.sections)
            .map(|s| s.name.as_str())
            .collect::<BTreeSet<_>>();
        for name in names {
            let a = self.native.sections.iter().find(|s| s.name == name);
            let b = self.rebuilt.sections.iter().find(|s| s.name == name);
            let _ = writeln!(
                out,
                "{name:12} {:>9} → {:<9} {:>8} → {:<8} {:>8} → {}",
                a.map_or("—".into(), |s| format!("{:08X}", s.address)),
                b.map_or("—".into(), |s| format!("{:08X}", s.address)),
                a.map_or(0, |s| s.virtual_size),
                b.map_or(0, |s| s.virtual_size),
                a.map_or(0, |s| s.file_size),
                b.map_or(0, |s| s.file_size)
            );
        }
        let _ = writeln!(
            out,
            "Raw PE sections (includes section padding; not routine coverage):"
        );
        for row in &self.section_comparisons {
            let _ = writeln!(
                out,
                "  {:12} {:9}/{:9} equal file bytes; layout {}; bytes {}",
                row.name,
                row.equal_bytes,
                row.native_bytes,
                if row.identical_layout {
                    "same"
                } else {
                    "differs"
                },
                if row.identical_bytes {
                    "same"
                } else {
                    "differ"
                }
            );
        }
        let _ = writeln!(
            out,
            "InitExe table including addresses: {}",
            if self.identical_startup {
                "byte-identical"
            } else {
                "differs"
            }
        );
        let _ = writeln!(
            out,
            "Native file ledger: {} bytes, disjoint ranges (not match coverage)",
            self.byte_ledger.file_bytes
        );
        for (kind, bytes) in &self.byte_ledger.classified_bytes {
            let _ = writeln!(out, "  {kind:30} {bytes:9}");
        }
        if !self.byte_ledger.issues.is_empty() {
            let _ = writeln!(
                out,
                "Ledger evidence issues: {}",
                self.byte_ledger.issues.len()
            );
        }
        let live = |t: &StartupTable| t.pairs.iter().filter(|p| **p != (0, 0)).count();
        let same_rows = self
            .startup_rows
            .iter()
            .filter(|r| r.rebuilt_index == Some(r.native_index))
            .count();
        let _ = writeln!(
            out,
            "Startup: {} → {} rows; {} → {} live; {}/{} named rows at the same index",
            self.native_startup.pairs.len(),
            self.rebuilt_startup.pairs.len(),
            live(&self.native_startup),
            live(&self.rebuilt_startup),
            same_rows,
            self.startup_rows
                .iter()
                .filter(|r| !r.unit.is_empty())
                .count()
        );
        let _ = writeln!(
            out,
            "Zero pairs remain anonymous; PACKAGEINFO order does not identify startup rows."
        );
        let names = |p: &PackageInfo| {
            p.units
                .iter()
                .map(|u| u.name.to_lowercase())
                .collect::<BTreeSet<_>>()
        };
        let native_names = names(&self.native_package);
        let rebuilt_names = names(&self.rebuilt_package);
        let _ = writeln!(
            out,
            "PACKAGEINFO: {} → {} modules; {} native-only, {} rebuilt-only",
            self.native_package.units.len(),
            self.rebuilt_package.units.len(),
            native_names.difference(&rebuilt_names).count(),
            rebuilt_names.difference(&native_names).count()
        );
        let _ = writeln!(
            out,
            "Resources: {}/{} leaves byte-identical (including generated metadata)",
            self.resources.iter().filter(|r| r.identical).count(),
            self.resources.len()
        );
        for r in self.resources.iter().filter(|r| !r.identical) {
            let _ = writeln!(
                out,
                "  Resource {:?}/{:?}/{}: {:?} → {:?} bytes",
                r.kind, r.name, r.language, r.native_bytes, r.rebuilt_bytes
            );
        }
        if details {
            for (label, package, other) in [
                ("Native-only modules", &self.native_package, &rebuilt_names),
                ("Rebuilt-only modules", &self.rebuilt_package, &native_names),
            ] {
                let missing = package
                    .units
                    .iter()
                    .filter(|u| !other.contains(&u.name.to_lowercase()))
                    .map(|u| u.name.as_str())
                    .collect::<Vec<_>>();
                let _ = writeln!(out, "  {label}: {}", missing.join(", "));
            }
        }
        let rows = self
            .startup_rows
            .iter()
            .filter(|r| selected.is_none_or(|u| r.unit.eq_ignore_ascii_case(u)))
            .filter(|r| details || r.rebuilt_index != Some(r.native_index));
        for r in rows.take(if details || selected.is_some() {
            usize::MAX
        } else {
            10
        }) {
            let _ = writeln!(
                out,
                "  {:24} row {:3} → {}",
                r.unit,
                r.native_index,
                r.rebuilt_index
                    .map_or("unresolved".into(), |i| i.to_string())
            );
        }
        let _ = writeln!(out, "Selected libraries (current standalone build):");
        for (status, count) in &self.libraries.counts {
            let _ = writeln!(
                out,
                "  {status:14} {count:5} routines / {} indexed primary bytes",
                self.libraries.bytes[status]
            );
        }
        let _ = writeln!(
            out,
            "  {} further native RTL entries have no catalogue identity; {} differing import identities",
            self.libraries.uncatalogued.len(),
            self.import_differences.len()
        );
        let mut leads = self
            .libraries
            .reference_pairs
            .iter()
            .filter(|r| !r.established)
            .filter(|r| {
                selected.is_none_or(|u| {
                    r.rebuilt_names.iter().any(|n| {
                        n.split('.')
                            .next()
                            .is_some_and(|n| n.eq_ignore_ascii_case(u))
                    })
                })
            })
            .collect::<Vec<_>>();
        leads.sort_by_key(|r| std::cmp::Reverse(r.witnesses.len()));
        let _ = writeln!(out, "Unresolved operand correspondences (leads only):");
        for r in leads.iter().take(6) {
            let _ = writeln!(
                out,
                "  {:08X} → {:08X}, {:3} uses, {}{}",
                r.native,
                r.rebuilt,
                r.witnesses.len(),
                r.identity
                    .as_deref()
                    .map(str::to_owned)
                    .unwrap_or_else(|| r.rebuilt_names.join(", ")),
                if r.conflicting { " CONFLICT" } else { "" }
            );
        }
        for r in self
            .libraries
            .routines
            .iter()
            .filter(|r| r.status != "exact")
            .filter(|r| selected.is_none_or(|u| r.unit.eq_ignore_ascii_case(u)))
            .take(if details || selected.is_some() {
                usize::MAX
            } else {
                10
            })
        {
            let _ = writeln!(
                out,
                "  {:08X} {:48} {}{}",
                r.native,
                r.name,
                r.status,
                r.comparison.as_ref().map_or(String::new(), |c| format!(
                    " ({} → {} bytes, {} evidence issues)",
                    c.original_bytes,
                    c.rebuilt_bytes,
                    c.unresolved.len()
                ))
            );
        }
        let same = self
            .anchors
            .iter()
            .filter(|r| r.native == r.rebuilt)
            .count();
        let _ = writeln!(
            out,
            "Code symbols: {same}/{} at native addresses; {}/{} units retain the order of their known code symbols",
            self.anchors.len(),
            self.units.iter().filter(|u| u.order_preserved).count(),
            self.units.len()
        );
        let _ = writeln!(
            out,
            "Unit                     Symbols Native first Rebuilt first     Address shift range"
        );
        for u in self
            .units
            .iter()
            .filter(|u| selected.is_none_or(|s| u.unit.eq_ignore_ascii_case(s)))
            .take(if details || selected.is_some() {
                usize::MAX
            } else {
                15
            })
        {
            let _ = writeln!(
                out,
                "{:24} {:7}     {:08X}      {:08X} {:+10} .. {:+10}{}",
                u.unit,
                u.anchors,
                u.native_first,
                u.rebuilt_first,
                u.min_shift,
                u.max_shift,
                if u.order_preserved { "" } else { " reordered" }
            );
        }
        if let Some(selected) = selected {
            for unit in self
                .units
                .iter()
                .filter(|u| u.unit.eq_ignore_ascii_case(selected))
            {
                for (a, b) in &unit.inversions {
                    let _ = writeln!(
                        out,
                        "  Order: {} ({:08X} → {:08X}) precedes {} ({:08X} → {:08X}) in native code",
                        a.name, a.native, a.rebuilt, b.name, b.native, b.rebuilt
                    );
                }
            }
            for c in self
                .rebuilt_contributions
                .iter()
                .filter(|c| c.unit.eq_ignore_ascii_case(selected))
            {
                let _ = writeln!(
                    out,
                    "  Linked {} {}: {:08X}..{:08X} ({} bytes)",
                    c.unit,
                    c.class,
                    c.address,
                    c.end,
                    c.end - c.address
                );
            }
            for limit in self
                .native_unit_limits
                .as_array()
                .into_iter()
                .flatten()
                .filter(|r| string(r, "unit").eq_ignore_ascii_case(selected))
            {
                let _ = writeln!(
                    out,
                    "  Native bounds: start {:08X}..{:08X}, end {:08X}..{:08X}",
                    pasmatch::inspect::coverage::n(limit, "start_min"),
                    pasmatch::inspect::coverage::n(limit, "start_max"),
                    pasmatch::inspect::coverage::n(limit, "end_min"),
                    pasmatch::inspect::coverage::n(limit, "end_max")
                );
            }
        }
        let _ = writeln!(
            out,
            "Audit completed in {:.2}s (compiler {:.2}s, cached {}). Reference-or-boundary is not a proven exact body.",
            self.seconds, self.compiler_seconds, self.compiler_reused
        );
        let _ = writeln!(
            out,
            "Use --unit NAME for order inversions; --at HEX for byte/reference evidence; --json for the complete ledger. Native unit limits are evidence brackets, not exact contributions."
        );
        out
    }
}

fn existing_build(executable: &Path) -> Result<build::Build> {
    let executable = executable
        .canonicalize()
        .with_context(|| format!("Locate audited executable {}", executable.display()))?;
    ensure!(
        executable.is_file(),
        "Audited executable is not a file: {}",
        executable.display()
    );
    let map = executable.with_extension("map");
    let image_data = fs::read(&executable)
        .with_context(|| format!("Read audited executable {}", executable.display()))?;
    let map_data =
        fs::read_to_string(&map).with_context(|| format!("Read sibling MAP {}", map.display()))?;
    Ok(build::Build {
        directory: executable
            .parent()
            .context("Executable directory missing")?
            .into(),
        log: executable.with_extension("log"),
        executable,
        map,
        output: String::new(),
        status: 0,
        seconds: 0.0,
        reused: false,
        image_data,
        map_data,
    })
}

pub fn command(
    root: &Path,
    worker: Option<&str>,
    executable: Option<&Path>,
    details: bool,
    selected: Option<&str>,
    json: bool,
    at: Option<u32>,
) -> Result<String> {
    let started = std::time::Instant::now();
    let mut project = Project::open(root)?;
    let built = if let Some(executable) = executable {
        existing_build(executable)?
    } else {
        let worker = worker.or(project.settings.compiler.layout_worker.as_deref());
        let tc = Toolchain::load(root, worker)?;
        build::layout(&mut project, &tc)?.compilation
    };
    ensure!(
        built.status == 0,
        "Compilation failed; {}\n{}",
        built.log.display(),
        built
            .output
            .lines()
            .filter(|l| l.contains("Error:") || l.contains("Fatal:"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let original = fs::read(project.path("binary")?)?;
    let native = Image::parse(original.clone())?;
    let rebuilt = Image::parse(built.image_data.clone())?;
    let (native_package, rebuilt_package, resources) =
        resource_evidence(&original, &native, &built.image_data, &rebuilt)?;
    let map = MapFile::parse_image(&built.map_data, &built.image_data)?;
    let index = NativeIndex::read(&project.root, &project.path("cache")?)?;
    let decoder = Decoder::new()?;
    let mut symbols = Symbols::new(
        &mut project,
        &native,
        &rebuilt,
        &map.symbols,
        &decoder,
        &index.ranges,
    )?;
    symbols.resolve_overloads(&map.symbols, &decoder)?;
    let native_symbols: Vec<_> = project
        .library
        .routines(false)
        .map(|r| Symbol {
            address: r.address,
            name: r.symbol.clone(),
            section: 1,
        })
        .collect();
    // A distribution loader can be the PE entry while the annotated Delphi
    // program body contains the actual InitExe call and startup-table argument.
    let main_bodies: Vec<_> = project
        .bodies()?
        .into_iter()
        .filter(|body| body.program)
        .collect();
    ensure!(main_bodies.len() <= 1, "Multiple annotated program bodies");
    let native_main = main_bodies
        .first()
        .map_or(native.entry, |body| body.address);
    let native_startup =
        unit_entries::startup_table_at(&native, native_main, &native_symbols, &decoder)?;
    let rebuilt_startup = unit_entries::startup_table(&rebuilt, &map.symbols, &decoder)?;
    let evidence: Value =
        serde_json::from_slice(&fs::read(root.join("reference/unit_ownership.json"))?)?;
    let startup_rows = startup_rows(
        &evidence,
        &native_startup,
        &rebuilt_startup,
        &map.symbols,
        &project,
    )?;
    let owners: BTreeMap<_, _> = project
        .compiler
        .decls
        .iter()
        .filter(|d| d.kind == DeclKind::Routine)
        .filter_map(|d| d.meta.addr.map(|a| (a, unit(&d.source))))
        .collect();
    let named = named_library_anchors(&project.library, &native.file_sha256(), &map)?;
    let mut seen = BTreeSet::new();
    let anchors: Vec<_> = map
        .symbols
        .iter()
        .filter(|s| s.section == 1)
        .filter_map(|s| {
            // An external declaration can reside in any consumer unit; it does
            // not establish which native unit emitted the DLL import thunk.
            if rebuilt.imported_target(s.address).is_some() {
                return None;
            }
            let linked_owner = map.unit_at(s.address)?;
            let native = match named.get(&s.name.to_ascii_lowercase()) {
                Some(&(native, linked)) => (linked == s.address).then_some(native)?,
                None => {
                    let &native = symbols.linked.get(&s.address)?;
                    let owner = symbols
                        .evidence
                        .library_owners
                        .get(&native)
                        .or_else(|| owners.get(&native))?;
                    if !owner.eq_ignore_ascii_case(linked_owner) {
                        return None;
                    }
                    native
                }
            };
            index.ranges.get(&native)?;
            if symbols.images[0].imported_target(native).is_some()
                || !seen.insert((native, s.address))
            {
                return None;
            }
            Some(Anchor {
                name: s.name.clone(),
                unit: linked_owner.into(),
                native,
                rebuilt: s.address,
            })
        })
        .collect();
    let manifest = project.compiler.build()?;
    let ownership = pasmatch::inspect::coverage::report(
        &index.snapshot,
        &evidence,
        &manifest,
        &project.compiler.decls,
    )?;
    ensure!(
        array(&ownership, "conflicts").is_empty() && array(&ownership, "issues").is_empty(),
        "Native ownership evidence conflicts: {} {}",
        ownership["conflicts"],
        ownership["issues"]
    );
    let byte_ledger = ledger::audit(
        &original,
        &native,
        &index,
        &ownership,
        &symbols,
        &native_startup,
    )?;
    let libraries = libraries::audit(
        &project,
        &index,
        &map,
        &symbols,
        &decoder,
        &original,
        &built.image_data,
        &ownership,
    )?;
    let import_counts = |image: &Image| {
        let mut counts = BTreeMap::<pasmatch::native::image::Import, usize>::new();
        for import in image.imports.values() {
            *counts.entry(import.clone()).or_default() += 1;
        }
        counts
    };
    let left = import_counts(&native);
    let right = import_counts(&rebuilt);
    let import_differences = left
        .keys()
        .chain(right.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter(|key| left.get(*key) != right.get(*key))
        .map(|key| {
            serde_json::json!({
                "import": key,
                "native": left.get(key).copied().unwrap_or(0),
                "rebuilt": right.get(key).copied().unwrap_or(0),
            })
        })
        .collect();
    let section_comparisons = compare_sections(
        &original,
        &PeLayout::read(&original, &native)?,
        &built.image_data,
        &PeLayout::read(&built.image_data, &rebuilt)?,
    )?;
    let result = Layout {
        executable: built.executable.display().to_string(),
        identical_file: original == built.image_data,
        identical_non_debug_sections: section_comparisons
            .iter()
            .filter(|s| s.name != ".debug")
            .all(|s| s.identical_bytes && s.identical_layout),
        section_comparisons,
        identical_startup: native_startup.address == rebuilt_startup.address
            && native_startup.table == rebuilt_startup.table
            && native_startup.pairs == rebuilt_startup.pairs,
        missing_initializers: data::missing(
            &mut project,
            &native,
            &PeLayout::read(&original, &native)?,
        )?,
        native: PeLayout::read(&original, &native)?,
        rebuilt: PeLayout::read(&built.image_data, &rebuilt)?,
        native_startup,
        rebuilt_startup,
        startup_rows,
        units: units(&anchors),
        anchors,
        native_package,
        rebuilt_package,
        resources,
        libraries,
        byte_ledger,
        native_unit_limits: ownership["boundary_limits"].clone(),
        rebuilt_contributions: map.storage,
        seconds: started.elapsed().as_secs_f64(),
        compiler_invoked: executable.is_none(),
        compiler_seconds: built.seconds,
        compiler_reused: built.reused,
        import_differences,
    };
    if let Some(at) = at {
        Ok(result.at(at, json)?)
    } else if json {
        Ok(serde_json::to_string_pretty(&result)? + "\n")
    } else {
        Ok(result.text(details, selected))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    struct ExistingInputs(std::path::PathBuf);
    impl ExistingInputs {
        fn new() -> Self {
            let nonce = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let directory = std::env::temp_dir().join(format!(
                "pasmatch-layout-inputs-{}-{nonce}",
                std::process::id()
            ));
            fs::create_dir(&directory).unwrap();
            Self(directory)
        }
    }
    impl Drop for ExistingInputs {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    #[test]
    fn existing_input_requires_executable_file_and_sibling_map() {
        let inputs = ExistingInputs::new();
        let executable = inputs.0.join("ordinary game.exe");
        let error = existing_build(&executable).err().unwrap();
        assert!(error.to_string().contains("Locate audited executable"));

        fs::write(&executable, b"linked image bytes").unwrap();
        let error = existing_build(&executable).err().unwrap();
        assert!(error.to_string().contains("Read sibling MAP"));
        assert!(error.to_string().contains("ordinary game.map"));

        let error = existing_build(&inputs.0).err().unwrap();
        assert!(error.to_string().contains("not a file"));

        let map = executable.with_extension("map");
        fs::write(&map, "linked map symbols").unwrap();
        let built = existing_build(&executable).unwrap();
        assert_eq!(built.executable, executable.canonicalize().unwrap());
        assert_eq!(built.map, map.canonicalize().unwrap());
        assert_eq!(built.image_data, b"linked image bytes");
        assert_eq!(built.map_data, "linked map symbols");
        assert_eq!(built.seconds, 0.0);
        assert!(!built.reused);
    }
    fn layout(sections: Vec<Section>) -> PeLayout {
        PeLayout {
            file_bytes: 0,
            image_base: 0x400000,
            entry: 0,
            timestamp: 0,
            image_size: 0,
            section_alignment: 0x1000,
            file_alignment: 0x200,
            subsystem: 2,
            sections,
            import_slots: 0,
            exports: 0,
            relocation_slots: 0,
        }
    }
    fn section(name: &str, offset: u32, size: u32) -> Section {
        Section {
            name: name.into(),
            address: 0x401000,
            virtual_size: size,
            file_offset: offset,
            file_size: size,
            flags: 0x60000020,
        }
    }
    #[test]
    fn raw_section_comparison_separates_bytes_from_addresses_and_extent() {
        let native = layout(vec![section("CODE", 1, 3)]);
        let mut moved = section("CODE", 2, 3);
        moved.address += 0x1000;
        let rebuilt = layout(vec![moved]);
        let same = compare_sections(&[9, 1, 2, 3], &native, &[8, 9, 1, 2, 3], &rebuilt).unwrap();
        assert!(same[0].identical_bytes);
        assert!(!same[0].identical_layout);
        assert_eq!(same[0].first_difference, None);
        let changed = compare_sections(&[9, 1, 2, 3], &native, &[8, 9, 1, 7, 3], &rebuilt).unwrap();
        assert_eq!(changed[0].equal_bytes, 2);
        assert_eq!(changed[0].first_difference, Some(1));
        assert!(!changed[0].identical_bytes);
        let shorter = layout(vec![section("CODE", 1, 2)]);
        let changed = compare_sections(&[9, 1, 2, 3], &native, &[9, 1, 2], &shorter).unwrap();
        assert_eq!(changed[0].first_difference, Some(2));
        assert!(!changed[0].identical_bytes);
    }
    #[test]
    fn raw_section_comparison_distinguishes_absent_and_unbacked_sections() {
        let mut bss = section("BSS", 0, 0);
        bss.virtual_size = 0x200;
        let native = layout(vec![bss]);
        let mut bss = section("BSS", 0, 0);
        bss.virtual_size = 0x200;
        let same = compare_sections(&[], &native, &[], &layout(vec![bss])).unwrap();
        assert!(same[0].identical_bytes && same[0].identical_layout);
        let absent = compare_sections(&[], &native, &[], &layout(vec![])).unwrap();
        assert!(!absent[0].identical_bytes && !absent[0].identical_layout);
        assert!(compare_sections(&[], &layout(vec![section("CODE", 1, 1)]), &[], &native).is_err());
    }
    #[test]
    fn physical_library_names_require_unique_addresses_and_the_owning_contribution() {
        let row = |name: &str, address: u32| serde_json::json!({"symbol": name, "unit": "U", "address": format!("0x{address:x}"), "end":format!("0x{:x}",address+1)});
        let catalog = serde_json::json!({
            "input_sha256": "native",
            "matches": [row("U.T.Empty", 100), row("U.T.Overload", 101)],
            "stock_matches": [
                row("U.S.Empty", 110), row("u.t.overload", 102),
                row("U.T.Repeated", 103), row("U.T.Folded", 104), row("V.T.Foreign", 105)
            ]
        });
        let map = MapFile {
            symbols: [
                ("u.t.empty", 200),
                ("U.S.Empty", 220),
                ("U.T.Overload", 230),
                ("U.T.Repeated", 240),
                ("U.T.Repeated", 250),
                ("U.T.Folded", 310),
                ("V.T.Foreign", 320),
            ]
            .into_iter()
            .map(|(name, address)| Symbol {
                name: name.into(),
                address,
                section: 1,
            })
            .collect(),
            contributions: vec![(200, 300, "u".into()), (300, 400, "V".into())],
            storage: vec![],
        };
        assert_eq!(
            named_library_anchors(
                &serde_json::from_value(catalog.clone()).unwrap(),
                "native",
                &map
            )
            .unwrap(),
            BTreeMap::from([
                ("u.t.empty".into(), (100, 200)),
                ("u.s.empty".into(), (110, 220))
            ])
        );
        assert!(
            named_library_anchors(&serde_json::from_value(catalog).unwrap(), "other", &map)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn uniform_shift_is_distinct_from_reordering() {
        let anchors = [(10, 30), (20, 40), (50, 15), (60, 5)]
            .into_iter()
            .map(|(native, rebuilt)| Anchor {
                name: String::new(),
                unit: if native < 50 { "A" } else { "B" }.into(),
                native,
                rebuilt,
            })
            .collect::<Vec<_>>();
        let groups = units(&anchors);
        assert!(groups[0].order_preserved);
        assert_eq!((groups[0].min_shift, groups[0].max_shift), (20, 20));
        assert!(!groups[1].order_preserved);
        assert_eq!(groups[1].same_address, 0);
    }
}
