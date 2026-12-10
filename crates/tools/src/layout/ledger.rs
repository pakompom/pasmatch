//! A disjoint file partition. Unknown bytes remain explicit; virtual storage is separate.
use super::*;
use pasmatch::inspect::coverage::n;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(super) struct Claim {
    kind: String,
    pub owner: Option<String>,
    pub name: String,
    pub basis: String,
}
#[derive(Serialize)]
pub(super) struct Span {
    pub offset: u32,
    pub end: u32,
    pub address: Option<u32>,
    pub section: String,
    pub kind: String,
    pub context_unit: Option<String>,
    pub claims: Vec<Claim>,
    pub zero_bytes: u32,
}
#[derive(Serialize)]
pub(super) struct VirtualStorage {
    section: String,
    address: u32,
    end: u32,
}
#[derive(Serialize)]
pub(super) struct Ledger {
    pub file_bytes: usize,
    pub classified_bytes: BTreeMap<String, usize>,
    pub spans: Vec<Span>,
    pub zero_initialized_storage: Vec<VirtualStorage>,
    pub issues: Vec<String>,
}

fn file_spans(image: &Image, file_size: usize, address: u32, size: u32) -> Option<Vec<(u32, u32)>> {
    let end = address.checked_add(size)?;
    let mut cursor = address;
    let mut spans = Vec::new();
    while cursor < end {
        let section = image.section(cursor)?;
        let displacement = cursor.checked_sub(section.address)?;
        let available = section.raw_size.checked_sub(displacement)?;
        let length = available.min(end - cursor);
        if length == 0 {
            return None;
        }
        let offset = section.offset.checked_add(displacement)?;
        if offset.checked_add(length)? as usize > file_size {
            return None;
        }
        spans.push((offset, length));
        cursor = cursor.checked_add(length)?;
    }
    Some(spans)
}

pub(super) fn audit(
    file: &[u8],
    image: &Image,
    index: &NativeIndex,
    ownership: &Value,
    symbols: &Symbols,
    startup: &StartupTable,
) -> Result<Ledger> {
    let pe = PE::parse(file)?;
    let headers = pe
        .header
        .optional_header
        .context("PE header")?
        .windows_fields
        .size_of_headers;
    // Events refer to file offsets, so a chunk shared by multiple IDA functions
    // is counted once and both owners survive in the output.
    let mut events = BTreeMap::<u32, Vec<(usize, bool)>>::new();
    let mut claims = Vec::new();
    let mut issues = Vec::new();
    let mut add = |address: u32, size: u32, claim: Claim| {
        if size == 0 {
            return;
        }
        // A resource or routine can cross adjacent section boundaries. Prove
        // every byte is backed before registering any part of the claim; a
        // readable memory dump alone does not establish section membership.
        if let Some(spans) = file_spans(image, file.len(), address, size) {
            for (offset, length) in spans {
                let id = claims.len();
                claims.push(claim.clone());
                events.entry(offset).or_default().push((id, true));
                events.entry(offset + length).or_default().push((id, false));
            }
        } else if !image.section(address).is_some_and(|s| {
            address >= s.address + s.raw_size && address + size <= s.address + s.virtual_size
        }) {
            issues.push(format!(
                "{} at {address:08X}+{size:X} has no complete file or zero-initialized range",
                claim.name
            ));
        }
    };
    let function_owners: BTreeMap<_, _> = array(ownership, "functions")
        .iter()
        .map(|f| (n(f, "ea"), f))
        .collect();
    let entries: BTreeMap<_, _> = startup
        .pairs
        .iter()
        .enumerate()
        .flat_map(|(i, (a, b))| {
            [
                (*a, format!("startup[{i}].initialization")),
                (*b, format!("startup[{i}].finalization")),
            ]
        })
        .filter(|(a, _)| *a != 0)
        .collect();
    for f in array(&index.snapshot, "functions") {
        let address = n(f, "ea");
        let owner = function_owners
            .get(&address)
            .and_then(|r| r["unit"].as_str())
            .map(str::to_owned);
        let category = function_owners
            .get(&address)
            .map_or("unresolved", |r| string(r, "category"));
        let name = entries.get(&address).cloned().unwrap_or_else(|| {
            symbols
                .evidence
                .names
                .get(&address)
                .cloned()
                .unwrap_or_else(|| string(f, "name").into())
        });
        for chunk in array(f, "chunks") {
            let (lo, hi) = (
                chunk[0].as_u64().unwrap() as u32,
                chunk[1].as_u64().unwrap() as u32,
            );
            add(
                lo,
                hi - lo,
                Claim {
                    kind: format!("routine.{category}"),
                    owner: owner.clone(),
                    name: name.clone(),
                    basis: format!("native index chunk; function {address:08X}"),
                },
            );
        }
    }
    for c in array(&index.snapshot, "classes") {
        let vmt = n(c, "vmt");
        let owner = array(ownership, "units")
            .iter()
            .find(|u| n(u, "low") <= vmt && vmt <= n(u, "high"))
            .and_then(|u| u["unit"].as_str())
            .map(str::to_owned);
        let name = string(c, "name");
        add(
            vmt - 76,
            76,
            Claim {
                kind: "class-metadata".into(),
                owner: owner.clone(),
                name: format!("{name}.VMT header"),
                basis: "native VMT inventory".into(),
            },
        );
        // Do not infer a contiguous VMT from the number of methods: inherited
        // and overridden slots retain their actual offsets.
        for slot in array(c, "virtual_methods") {
            if let Some(offset) = slot["offset"].as_u64() {
                add(
                    vmt + offset as u32,
                    4,
                    Claim {
                        kind: "class-metadata".into(),
                        owner: owner.clone(),
                        name: format!("{name}.VMT+{offset:X}"),
                        basis: "native VMT slot".into(),
                    },
                );
            }
        }
        let class_name = n(&c["header"], "ClassName");
        if let Some(length) = image.read(class_name, 1).first() {
            add(
                class_name,
                1 + u32::from(*length),
                Claim {
                    kind: "class-metadata".into(),
                    owner,
                    name: format!("{name}.ClassName"),
                    basis: "VMT ClassName pointer and shortstring length".into(),
                },
            );
        }
    }
    for (&address, &size) in &symbols.evidence.sizes {
        if index.ranges.contains_key(&address) {
            continue;
        }
        add(
            address,
            size as u32,
            Claim {
                kind: "declared-data".into(),
                owner: None,
                name: symbols
                    .evidence
                    .names
                    .get(&address)
                    .cloned()
                    .unwrap_or_default(),
                basis: "maintained declaration type and native address".into(),
            },
        );
    }
    add(
        startup.address,
        startup.table - startup.address + startup.pairs.len() as u32 * 8,
        Claim {
            kind: "startup-table".into(),
            owner: Some("Rangers".into()),
            name: "unit initialization/finalization table".into(),
            basis: "native InitExe argument and table count".into(),
        },
    );
    if let Some(tls) = pe
        .header
        .optional_header
        .as_ref()
        .and_then(|h| h.data_directories.get_tls_table())
        .filter(|d| d.size != 0)
    {
        add(
            image.base + tls.virtual_address,
            tls.size,
            Claim {
                kind: "tls-directory".into(),
                owner: Some("linker".into()),
                name: "PE TLS directory".into(),
                basis: "PE data directory RVA and size".into(),
            },
        );
    }
    for r in resources::read(file, image)? {
        add(
            r.address,
            r.data.len() as u32,
            Claim {
                kind: "resource-payload".into(),
                owner: None,
                name: format!("{:?}/{:?}/{}", r.kind, r.name, r.language),
                basis: "PE resource leaf RVA and size".into(),
            },
        );
    }
    let mut boundaries = BTreeSet::from([0, headers, file.len() as u32]);
    let mut zero_initialized_storage = Vec::new();
    for s in &pe.sections {
        if s.size_of_raw_data != 0 {
            ensure!(
                s.pointer_to_raw_data + s.size_of_raw_data <= file.len() as u32,
                "Section extends beyond file"
            );
            boundaries.extend([
                s.pointer_to_raw_data,
                s.pointer_to_raw_data + s.size_of_raw_data,
            ]);
            if s.virtual_size < s.size_of_raw_data {
                boundaries.insert(s.pointer_to_raw_data + s.virtual_size);
            }
        }
        if s.virtual_size > s.size_of_raw_data {
            zero_initialized_storage.push(VirtualStorage {
                section: s.name()?.into(),
                address: image.base + s.virtual_address + s.size_of_raw_data,
                end: image.base + s.virtual_address + s.virtual_size,
            });
        }
    }
    boundaries.extend(events.keys());
    let boundaries: Vec<_> = boundaries.into_iter().collect();
    let mut active = BTreeSet::new();
    let mut spans = Vec::new();
    let mut classified_bytes = BTreeMap::new();
    for pair in boundaries.windows(2) {
        let (offset, end) = (pair[0], pair[1]);
        for &(id, start) in events.get(&offset).into_iter().flatten() {
            if start {
                active.insert(id);
            } else {
                active.remove(&id);
            }
        }
        let section = pe.sections.iter().find(|s| {
            s.size_of_raw_data > 0
                && s.pointer_to_raw_data <= offset
                && end <= s.pointer_to_raw_data + s.size_of_raw_data
        });
        let address =
            section.map(|s| image.base + s.virtual_address + offset - s.pointer_to_raw_data);
        let name = section
            .map(|s| s.name())
            .transpose()?
            .unwrap_or("")
            .to_string();
        let claims = active
            .iter()
            .map(|id| claims[*id].clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let kinds: BTreeSet<_> = claims.iter().map(|c| c.kind.as_str()).collect();
        let kind = if kinds.len() > 1 {
            "overlap"
        } else if let Some(kind) = kinds.first() {
            kind
        } else if offset < headers {
            "pe-headers"
        } else if let Some(s) = section {
            if offset >= s.pointer_to_raw_data + s.virtual_size {
                "file-alignment"
            } else {
                match name.as_str() {
                    ".idata" => "import-directory",
                    ".reloc" => "relocation-directory",
                    ".rsrc" => "resource-directory-or-padding",
                    ".rdata" => "unclassified-readonly",
                    _ => "unclassified",
                }
            }
        } else {
            "unmapped-file"
        }
        .to_string();
        let zero_bytes = file[offset as usize..end as usize]
            .iter()
            .filter(|b| **b == 0)
            .count() as u32;
        *classified_bytes.entry(kind.clone()).or_default() += (end - offset) as usize;
        spans.push(Span {
            offset,
            end,
            address,
            section: name,
            kind,
            context_unit: address
                .and_then(|a| {
                    array(ownership, "units")
                        .iter()
                        .find(|u| n(u, "low") <= a && a + end - offset <= n(u, "high") + 1)
                })
                .and_then(|u| u["unit"].as_str())
                .map(str::to_owned),
            claims,
            zero_bytes,
        });
    }
    ensure!(
        classified_bytes.values().sum::<usize>() == file.len(),
        "Byte ledger does not cover the file exactly"
    );
    // This inventory is not a source-match percentage: function chunks may
    // include instructions, inline tables and as-yet-unvalidated tails.
    Ok(Ledger {
        file_bytes: file.len(),
        classified_bytes,
        spans,
        zero_initialized_storage,
        issues,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use pasmatch::matching::symbols::{Evidence, ImageSymbols};
    use serde_json::json;

    fn two_section_resource() -> Vec<u8> {
        let mut file = vec![0; 0x3000];
        file[..2].copy_from_slice(b"MZ");
        file[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
        file[0x80..0x84].copy_from_slice(b"PE\0\0");
        file[0x84..0x86].copy_from_slice(&0x14cu16.to_le_bytes());
        file[0x86..0x88].copy_from_slice(&2u16.to_le_bytes());
        file[0x94..0x96].copy_from_slice(&224u16.to_le_bytes());
        file[0x98..0x9a].copy_from_slice(&0x10bu16.to_le_bytes());
        for (offset, value) in [
            (16, 0x1000u32),
            (28, 0x400000),
            (32, 0x1000),
            (36, 0x200),
            (56, 0x3000),
            (60, 0x400),
            (92, 16),
            (112, 0x1000), // Resource directory RVA and size.
            (116, 0x60),
        ] {
            file[0x98 + offset..0x9c + offset].copy_from_slice(&value.to_le_bytes());
        }
        for (index, name, rva) in [(0, b".rsrc", 0x1000u32), (1, b".data", 0x2000)] {
            let section = 0x178 + index * 40;
            file[section..section + name.len()].copy_from_slice(name);
            for (offset, value) in [
                (8, 0x1000),
                (12, rva),
                (16, 0x1000),
                (20, rva),
                (36, 0x40000040),
            ] {
                file[section + offset..section + offset + 4].copy_from_slice(&value.to_le_bytes());
            }
        }
        // RT_BITMAP / #1 / language 0; the sixteen payload bytes straddle
        // .rsrc and .data, like a resource in a complete unpacked PE dump.
        for (directory, key, child) in [
            (0x1000, 2u32, 0x80000018u32),
            (0x1018, 1, 0x80000030),
            (0x1030, 0, 0x48),
        ] {
            file[directory + 14..directory + 16].copy_from_slice(&1u16.to_le_bytes());
            file[directory + 16..directory + 20].copy_from_slice(&key.to_le_bytes());
            file[directory + 20..directory + 24].copy_from_slice(&child.to_le_bytes());
        }
        file[0x1048..0x104c].copy_from_slice(&0x1ff8u32.to_le_bytes());
        file[0x104c..0x1050].copy_from_slice(&16u32.to_le_bytes());
        file[0x1ff8..0x2008].fill(0x5a);
        file
    }

    fn resource_ledger(file: &[u8], image: &Image, overlap: bool) -> Result<Ledger> {
        let mut evidence = Evidence::default();
        if overlap {
            evidence.sizes.insert(0x402000, 4);
        }
        let symbols = Symbols {
            images: [image, image],
            evidence,
            linked: BTreeMap::new(),
            link_names: BTreeMap::new(),
            states: [ImageSymbols::default(), ImageSymbols::default()],
            pending: Vec::new(),
            short_comparisons: BTreeSet::new(),
            short_copies: BTreeSet::new(),
            literal_calls: BTreeSet::new(),
        };
        audit(
            file,
            image,
            &NativeIndex {
                ranges: Default::default(),
                snapshot: json!({}),
            },
            &json!({}),
            &symbols,
            &StartupTable {
                address: 0,
                table: 0,
                pairs: Vec::new(),
            },
        )
    }

    #[test]
    fn resource_claim_crosses_backed_sections_without_losing_overlap_evidence() -> Result<()> {
        let file = two_section_resource();
        let image = Image::parse(file.clone())?;
        for overlap in [false, true] {
            let ledger = resource_ledger(&file, &image, overlap)?;
            assert!(ledger.issues.is_empty(), "{:?}", ledger.issues);
            assert_eq!(ledger.classified_bytes.values().sum::<usize>(), file.len());
            assert_eq!(
                ledger.classified_bytes["resource-payload"],
                if overlap { 12 } else { 16 }
            );
            if overlap {
                assert_eq!(ledger.classified_bytes["overlap"], 4);
            }
            let resource_spans = ledger
                .spans
                .iter()
                .filter(|s| s.claims.iter().any(|c| c.kind == "resource-payload"))
                .collect::<Vec<_>>();
            assert_eq!(
                resource_spans.iter().map(|s| s.end - s.offset).sum::<u32>(),
                16
            );
            assert_eq!(resource_spans.first().unwrap().section, ".rsrc");
            assert_eq!(resource_spans.last().unwrap().section, ".data");
        }
        Ok(())
    }

    #[test]
    fn split_claim_rejects_virtual_gaps_unbacked_tails_and_truncated_files() -> Result<()> {
        for gap in ["virtual gap", "unbacked tail", "truncated file"] {
            let file = two_section_resource();
            let mut image = Image::parse(file.clone())?;
            let file_size = match gap {
                "virtual gap" => {
                    image.sections[1].address += 4;
                    file.len()
                }
                "unbacked tail" => {
                    image.sections[0].raw_size -= 4;
                    file.len()
                }
                _ => 0x2004,
            };
            assert!(
                file_spans(&image, file_size, 0x401ff8, 16).is_none(),
                "{gap}"
            );
            if gap != "truncated file" {
                let ledger = resource_ledger(&file, &image, false)?;
                assert_eq!(ledger.issues.len(), 1, "{gap}");
                assert!(
                    !ledger.classified_bytes.contains_key("resource-payload"),
                    "{gap}"
                );
            }
        }
        Ok(())
    }
}
