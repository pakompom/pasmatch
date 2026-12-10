//! Original FB09 debug records in the August 2000 SR1 demo.
//! Format reference: project-jedi/jcl, jcl/source/windows/JclTD32.pas.
//! Borland extends the CodeView records with 32-bit type/name indices.
use anyhow::{Context, Result, ensure};
use capstone::arch::x86::{X86OperandType, X86Reg};
use pasmatch::native::{image::Image, x86::Decoder};
use serde::Serialize;
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

pub mod compare;

/// Decode compiler unit dependencies in a frozen raw TD32 export.
///
/// These records describe compiled dependencies, including implicit and added
/// owner references. They do not establish literal source `uses` clauses.
/// Raw bytes and unrelated fields are preserved; malformed records leave
/// the export unchanged. The 0x26 count includes its owning unit as the first
/// name reference; the 0x25 count excludes its separately stored owner name.
pub fn decode_unit_dependency_records(raw: &mut Value) -> Result<()> {
    let Some(modules) = raw["modules"].as_array() else {
        return Ok(());
    };
    if !modules.iter().any(|module| {
        pasmatch::util::array(module, "symbols")
            .iter()
            .any(|symbol| matches!(symbol["kind"].as_u64(), Some(0x24..=0x26)))
    }) {
        return Ok(());
    }
    let names = raw["names"].as_array().context("No saved TD32 names")?;
    let mut module_names = BTreeMap::new();
    for module in modules {
        let index = u32::try_from(
            module["index"]
                .as_u64()
                .context("Missing TD32 module index")?,
        )?;
        let name = module["name"]
            .as_str()
            .context("Missing TD32 module name")?;
        ensure!(
            index != 0 && !name.is_empty(),
            "Invalid TD32 module reference"
        );
        ensure!(
            module_names.insert(index, name).is_none(),
            "Duplicate TD32 module index {index}"
        );
    }
    let mut updates = vec![];
    for (module_index, module) in modules.iter().enumerate() {
        for (symbol_index, symbol) in pasmatch::util::array(module, "symbols").iter().enumerate() {
            let Some(kind @ 0x24..=0x26) = symbol["kind"].as_u64() else {
                continue;
            };
            let record = pasmatch::util::unhex(
                symbol["raw"]
                    .as_str()
                    .context("Missing raw TD32 dependency record")?,
            )?;
            let fields = decode_unit_dependency_record(&record, kind as u16, names, &module_names)
                .with_context(|| format!("TD32 dependency in module {}", module["name"]))?;
            updates.push((module_index, symbol_index, fields));
        }
    }
    for (module_index, symbol_index, fields) in updates {
        raw["modules"][module_index]["symbols"][symbol_index]
            .as_object_mut()
            .context("Invalid TD32 symbol object")?
            .extend(fields);
    }
    Ok(())
}

fn decode_unit_dependency_record(
    record: &[u8],
    kind: u16,
    names: &[Value],
    modules: &BTreeMap<u32, &str>,
) -> Result<serde_json::Map<String, Value>> {
    ensure!(
        usize::from(u16_at(record, 0)?) + 2 == record.len(),
        "Invalid TD32 dependency record length"
    );
    ensure!(
        u16_at(record, 2)? == kind,
        "TD32 dependency record kind mismatch"
    );
    let mut fields = serde_json::Map::new();
    if kind == 0x24 {
        ensure!(
            (record.len() - 4).is_multiple_of(4),
            "Invalid TD32 module reference payload length"
        );
        let mut references = vec![];
        for offset in (4..record.len()).step_by(4) {
            let index = u32_at(record, offset)?;
            let name = modules
                .get(&index)
                .with_context(|| format!("Unknown TD32 module reference {index}"))?;
            references.push(serde_json::json!({"module_index":index, "name":name}));
        }
        fields.insert("reference_count".into(), references.len().into());
        fields.insert("module_references".into(), references.into());
    } else {
        let (count, start) = if kind == 0x25 {
            let index = u32_at(record, 4)?;
            fields.insert("name_index".into(), index.into());
            fields.insert("name".into(), dependency_name(names, index)?.into());
            fields.insert("flags".into(), u32_at(record, 8)?.into());
            (usize::from(u16_at(record, 12)?), 14)
        } else {
            let count = usize::from(u16_at(record, 4)?);
            ensure!(count != 0, "TD32 unit_info2 has no owning unit reference");
            (count, 6)
        };
        ensure!(
            record.len() == start + count * 4,
            "Invalid TD32 name reference count"
        );
        let mut references = vec![];
        for offset in (start..record.len()).step_by(4) {
            let index = u32_at(record, offset)?;
            references.push(serde_json::json!({
                "name_index":index, "name":dependency_name(names, index)?
            }));
        }
        fields.insert("reference_count".into(), count.into());
        fields.insert("name_references".into(), references.into());
    }
    Ok(fields)
}

fn dependency_name(names: &[Value], index: u32) -> Result<&str> {
    let name = names
        .get(index as usize)
        .and_then(Value::as_str)
        .with_context(|| format!("Unknown TD32 dependency name reference {index}"))?;
    ensure!(
        index != 0 && !name.is_empty(),
        "Invalid TD32 dependency name reference"
    );
    Ok(name)
}

#[cfg(test)]
mod dependency_tests {
    use super::decode_unit_dependency_records;
    use serde_json::{Value, json};

    fn classes() -> Value {
        let mut names = vec![json!(""); 0x2c67];
        for (index, name) in [
            (1, "System"),
            (3, "Windows"),
            (8, "Consts"),
            (10, "Classes"),
            (0x40e, "SysInit"),
            (0x24dd, "SysUtils"),
            (0x2bfd, "ActiveX"),
            (0x2c66, "TypInfo"),
        ] {
            names[index] = json!(name);
        }
        let mut modules: Vec<_> = [
            (1, "System"),
            (2, "SysInit"),
            (3, "Windows"),
            (5, "SysUtils"),
            (7, "ActiveX"),
            (8, "Consts"),
            (9, "TypInfo"),
        ]
        .into_iter()
        .map(|(index, name)| {
            json!({
                "index":index, "name":name, "symbols":[]
            })
        })
        .collect();
        // Original D5 Classes records. Name indices differ from module indices.
        modules.push(json!({"index":10, "name":"Classes", "symbols":[
            {"kind":0x24,"raw":"1e00240008000000090000000100000002000000050000000300000007000000"},
            {"kind":0x25,"raw":"280025000a00000000000000070008000000662c0000010000000e040000dd24000003000000fd2b0000"},
            {"kind":0x26,"raw":"2400260008000a00000008000000662c0000010000000e040000dd24000003000000fd2b0000"}
        ]}));
        json!({"names":names, "modules":modules})
    }

    fn replace_record(raw: &mut Value, symbol: usize, modify: impl FnOnce(&mut Vec<u8>)) {
        let record = &mut raw["modules"][7]["symbols"][symbol]["raw"];
        let mut bytes = pasmatch::util::unhex(record.as_str().unwrap()).unwrap();
        modify(&mut bytes);
        *record = bytes
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
            .into();
    }

    fn reject_unchanged(mut raw: Value) {
        let original = raw.clone();
        assert!(decode_unit_dependency_records(&mut raw).is_err());
        assert_eq!(raw, original);
    }

    #[test]
    fn native_dependency_records_resolve_distinct_index_spaces_in_order() {
        let mut raw = classes();
        let original = raw.clone();
        decode_unit_dependency_records(&mut raw).unwrap();
        let records = raw["modules"][7]["symbols"].as_array().unwrap();
        let expected = [
            "Consts", "TypInfo", "System", "SysInit", "SysUtils", "Windows", "ActiveX",
        ];
        let module_names: Vec<_> = records[0]["module_references"]
            .as_array()
            .unwrap()
            .iter()
            .map(|reference| reference["name"].as_str().unwrap())
            .collect();
        let name_names: Vec<_> = records[1]["name_references"]
            .as_array()
            .unwrap()
            .iter()
            .map(|reference| reference["name"].as_str().unwrap())
            .collect();
        assert_eq!(module_names, expected);
        assert_eq!(name_names, expected);
        assert_eq!(records[0]["module_references"][1]["module_index"], 9);
        assert_eq!(records[1]["name_references"][1]["name_index"], 0x2c66);
        assert_eq!(records[0]["reference_count"], 7);
        assert_eq!(records[1]["reference_count"], 7);
        assert_eq!(records[1]["name_index"], 10);
        assert_eq!(records[1]["name"], "Classes");
        assert_eq!(records[1]["flags"], 0);
        assert_eq!(records[2]["reference_count"], 8);
        assert_eq!(
            records[2]["name_references"][0],
            json!({"name_index":10,"name":"Classes"})
        );
        assert_eq!(
            &records[2]["name_references"].as_array().unwrap()[1..],
            records[1]["name_references"].as_array().unwrap()
        );
        for index in 0..3 {
            assert_eq!(
                records[index]["raw"],
                original["modules"][7]["symbols"][index]["raw"]
            );
        }
    }

    #[test]
    fn unit_info_flags_are_preserved_without_interpretation() {
        let mut raw = classes();
        replace_record(&mut raw, 1, |bytes| {
            bytes[8..12].copy_from_slice(&0x81000002u32.to_le_bytes())
        });
        decode_unit_dependency_records(&mut raw).unwrap();
        assert_eq!(raw["modules"][7]["symbols"][1]["flags"], 0x81000002u32);
    }

    #[test]
    fn units_without_dependencies_retain_the_unit_info2_owner() {
        let mut raw = classes();
        for (index, record) in [
            "02002400",
            "0c0025000a000000000000000000",
            "0800260001000a000000",
        ]
        .into_iter()
        .enumerate()
        {
            raw["modules"][7]["symbols"][index]["raw"] = json!(record);
        }
        decode_unit_dependency_records(&mut raw).unwrap();
        let records = &raw["modules"][7]["symbols"];
        assert_eq!(records[0]["reference_count"], 0);
        assert_eq!(records[1]["reference_count"], 0);
        assert_eq!(records[2]["reference_count"], 1);
        assert_eq!(
            records[2]["name_references"],
            json!([{"name_index":10,"name":"Classes"}])
        );
    }

    #[test]
    fn dependency_record_lengths_and_counts_are_exact() {
        for symbol in 0..3 {
            let mut raw = classes();
            replace_record(&mut raw, symbol, |bytes| {
                bytes.pop();
            });
            reject_unchanged(raw);
            let mut raw = classes();
            replace_record(&mut raw, symbol, |bytes| bytes.push(0));
            reject_unchanged(raw);
        }
        for (symbol, count_offset) in [(1, 12), (2, 4)] {
            let mut raw = classes();
            replace_record(&mut raw, symbol, |bytes| {
                bytes[count_offset..count_offset + 2].copy_from_slice(&1u16.to_le_bytes())
            });
            reject_unchanged(raw);
        }
        let mut raw = classes();
        replace_record(&mut raw, 0, |bytes| {
            bytes.push(0);
            let length = (bytes.len() - 2) as u16;
            bytes[..2].copy_from_slice(&length.to_le_bytes());
        });
        reject_unchanged(raw);
        let mut raw = classes();
        raw["modules"][7]["symbols"][2]["raw"] = json!("040026000000");
        reject_unchanged(raw);
    }

    #[test]
    fn dependency_references_must_exist_in_their_own_tables() {
        for (symbol, offset, index) in [
            (0, 4, 0x2c66), // Valid name index, absent module index.
            (1, 4, 0),      // Invalid owning unit name.
            (1, 14, 2),     // Existing module index, absent name index.
            (2, 6, u32::MAX),
        ] {
            let mut raw = classes();
            replace_record(&mut raw, symbol, |bytes| {
                bytes[offset..offset + 4].copy_from_slice(&index.to_le_bytes())
            });
            reject_unchanged(raw);
        }
    }

    #[test]
    fn dependency_kind_must_match_the_saved_record_header() {
        let mut raw = classes();
        raw["modules"][7]["symbols"][0]["kind"] = json!(0x25);
        reject_unchanged(raw);
    }

    #[test]
    fn unknown_symbols_and_exports_without_dependency_records_are_untouched() {
        let mut raw = json!({"modules":[{"symbols":[{"kind":0x1234,"raw":"uninterpreted"}]}]});
        let original = raw.clone();
        decode_unit_dependency_records(&mut raw).unwrap();
        assert_eq!(raw, original);
        decode_unit_dependency_records(&mut Value::Null).unwrap();
    }
}

/// Resolve native global storage from an existing export, without reopening TD32.
pub fn frozen_global_sizes(data: &Value) -> Result<BTreeMap<u32, usize>> {
    if data.is_null() {
        return Ok(BTreeMap::new());
    }
    let records = data["raw"]["types"]
        .as_object()
        .context("No saved TD32 types")?
        .iter()
        .map(|(key, row)| {
            Ok((
                key.parse::<u32>()?,
                pasmatch::util::unhex(pasmatch::util::string(row, "raw"))?,
            ))
        })
        .collect::<Result<BTreeMap<_, _>>>()?;
    let aggregates = pasmatch::util::array(data, "aggregates")
        .iter()
        .filter_map(|a| {
            Some((
                a["type_index"].as_u64()? as u32,
                a["size"].as_u64()? as usize,
            ))
        })
        .collect::<BTreeMap<_, _>>();
    fn size(
        i: u32,
        records: &BTreeMap<u32, Vec<u8>>,
        aggregates: &BTreeMap<u32, usize>,
        depth: usize,
    ) -> Result<usize> {
        ensure!(depth < 16, "Recursive TD32 storage type");
        if let Some(size) = aggregates.get(&i) {
            return Ok(*size);
        }
        if i < 0x1000 {
            return Ok(match i {
                0x10 | 0x20 | 0x30 | 0x61 | 0x68 | 0x69 | 0x70 => 1,
                0x11 | 0x21 | 0x31 | 0x71 | 0x72 | 0x73 => 2,
                0x32 | 0x40 | 0x74 | 0x75 => 4,
                0x41 | 0x76 => 8,
                0x42 => 10,
                _ => 0,
            });
        }
        let r = records.get(&i).context("Missing TD32 storage type")?;
        Ok(match u16_at(r, 2)? {
            2 | 0x36 | 0x38 | 0x39 => 4,
            0x31 => {
                let (_, lo) = numeric(r, 12)?;
                let (_, hi) = numeric(r, 12 + lo)?;
                usize::from(u16_at(r, 12 + lo + hi)?)
            }
            7 => size(u16_at(r, 6)?.into(), records, aggregates, depth + 1)?,
            _ => 0,
        })
    }
    let mut result = BTreeMap::new();
    for module in pasmatch::util::array(&data["raw"], "modules") {
        for symbol in pasmatch::util::array(module, "symbols") {
            if !matches!(symbol["kind"].as_u64(), Some(0x201 | 0x202)) {
                continue;
            }
            if let (Some(address), Some(typ)) =
                (symbol["address"].as_u64(), symbol["type_index"].as_u64())
                && let Ok(size) = size(typ as u32, &records, &aggregates, 0)
                && size > 0
            {
                result.insert(address as u32, size);
            }
        }
    }
    Ok(result)
}

#[cfg(test)]
mod frozen_tests {
    use super::frozen_global_sizes;
    use serde_json::json;

    #[test]
    fn global_subrange_uses_its_stored_width() {
        let data = json!({"aggregates":[],"raw":{
            "types":{"4194":{"raw":"14003100331000002d72000000000380ffff00000200"}},
            "modules":[{"symbols":[{"kind":0x202,"address":0x401000,"type_index":4194}]}]
        }});
        assert_eq!(frozen_global_sizes(&data).unwrap()[&0x401000], 2);
    }
}

fn u16_at(data: &[u8], offset: usize) -> Result<u16> {
    Ok(u16::from_le_bytes(
        data.get(offset..offset + 2)
            .context("Truncated TD32 word")?
            .try_into()?,
    ))
}
fn u32_at(data: &[u8], offset: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(
        data.get(offset..offset + 4)
            .context("Truncated TD32 dword")?
            .try_into()?,
    ))
}

struct Subsection {
    kind: u16,
    module: u16,
    offset: usize,
    size: usize,
}
#[derive(Clone, Serialize)]
pub struct SourceLine {
    pub file: String,
    pub line: u16,
    pub address: u32,
}
#[derive(Serialize)]
pub struct DebugInstruction {
    pub address: u32,
    pub text: String,
    pub annotations: Vec<String>,
}
#[derive(Serialize)]
pub struct Member {
    pub ordinal: usize,
    pub name: String,
    pub kind: &'static str,
    pub type_index: u32,
    pub declaration: String,
    pub offset: Option<i64>,
    pub virtual_slot: Option<u32>,
}
#[derive(Serialize)]
pub struct Aggregate {
    pub name: String,
    pub type_index: u32,
    pub size: i64,
    pub base: Option<String>,
    pub members: Vec<Member>,
}
#[derive(Serialize)]
pub struct Local {
    pub name: String,
    pub frame_offset: i32,
    pub type_index: u32,
    pub declaration: String,
}
#[derive(Serialize)]
pub struct Procedure {
    pub name: String,
    pub module: String,
    pub address: u32,
    pub size: u32,
    pub type_index: u32,
    pub declaration: String,
    pub locals: Vec<Local>,
    pub lines: Vec<SourceLine>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub instructions: Vec<DebugInstruction>,
}
pub struct DebugInfo {
    names: Vec<String>,
    types: Vec<Vec<u8>>,
    pub procedures: Vec<Procedure>,
    raw_symbols: Vec<(String, Vec<u8>)>,
    debug_bytes: Vec<u8>,
    segment_bases: Vec<u32>,
    program_modules: BTreeSet<String>,
}
impl DebugInfo {
    pub fn open(path: &Path) -> Result<Self> {
        Self::read(path, false)
    }
    fn open_comparison(path: &Path) -> Result<Self> {
        Self::read(path, true)
    }
    fn read(path: &Path, comparison: bool) -> Result<Self> {
        let bytes = fs::read(path)?;
        let image = Image::open(path)?;
        let trailer = bytes.len().checked_sub(8).context("No TD32 trailer")?;
        ensure!(
            &bytes[trailer..trailer + 4] == b"FB09",
            "No FB09 debug information"
        );
        let base = bytes
            .len()
            .checked_sub(u32_at(&bytes, trailer + 4)? as usize)
            .context("Invalid TD32 base")?;
        let data = &bytes[base..];
        ensure!(&data[..4] == b"FB09", "Invalid FB09 header");
        let mut directory = u32_at(data, 4)? as usize;
        let mut sections = vec![];
        loop {
            let header = u16_at(data, directory)? as usize;
            let stride = u16_at(data, directory + 2)? as usize;
            let count = u32_at(data, directory + 4)? as usize;
            ensure!(stride == 12, "Unexpected FB09 directory record");
            for i in 0..count {
                let p = directory + header + i * stride;
                sections.push(Subsection {
                    kind: u16_at(data, p)?,
                    module: u16_at(data, p + 2)?,
                    offset: u32_at(data, p + 4)? as usize,
                    size: u32_at(data, p + 8)? as usize,
                });
            }
            directory = u32_at(data, directory + 8)? as usize;
            if directory == 0 {
                break;
            }
        }
        let section_data = |s: &Subsection| -> Result<&[u8]> {
            data.get(s.offset..s.offset + s.size)
                .context("Truncated TD32 subsection")
        };
        let mut result = Self {
            names: vec![String::new()],
            types: vec![],
            procedures: vec![],
            raw_symbols: vec![],
            debug_bytes: data.to_vec(),
            segment_bases: image
                .sections
                .iter()
                .map(|section| section.address)
                .collect(),
            program_modules: BTreeSet::new(),
        };
        let names = section_data(
            sections
                .iter()
                .find(|s| s.kind == 0x130)
                .context("No TD32 name table")?,
        )?;
        let count = u32_at(names, 0)?;
        let mut p = 4;
        for _ in 0..count {
            let start = p + 1;
            p = start + usize::from(*names.get(p).context("Truncated TD32 name")?);
            // The length byte is modulo 256; names have a NUL terminator.
            while *names.get(p).context("Unterminated TD32 name")? != 0 {
                p += 256;
            }
            result.names.push(
                encoding_rs::WINDOWS_1251
                    .decode(&names[start..p])
                    .0
                    .into_owned(),
            );
            p += 1;
        }
        let types = section_data(
            sections
                .iter()
                .find(|s| s.kind == 0x12b)
                .context("No TD32 type table")?,
        )?;
        let count = u32_at(types, 4)?;
        for i in 0..count as usize {
            let offset = u32_at(types, 8 + i * 4)? as usize;
            let size = usize::from(u16_at(types, offset)?) + 2;
            result.types.push(
                types
                    .get(offset..offset + size)
                    .context("Truncated TD32 type")?
                    .to_vec(),
            );
        }
        let mut modules = BTreeMap::new();
        for s in sections.iter().filter(|s| s.kind == 0x120) {
            modules.insert(
                s.module,
                result.name(u32_at(section_data(s)?, 8)?)?.to_owned(),
            );
        }
        let mut lines = vec![];
        for s in sections.iter().filter(|s| s.kind == 0x127) {
            let source = section_data(s)?;
            for i in 0..usize::from(u16_at(source, 0)?) {
                let file = u32_at(source, 4 + i * 4)? as usize;
                let name = result.name(u32_at(source, file + 2)?)?.to_owned();
                if name.to_ascii_lowercase().ends_with(".dpr")
                    && let Some(module) = modules.get(&s.module)
                {
                    result.program_modules.insert(
                        module
                            .trim_start_matches('@')
                            .replace('@', ".")
                            .to_ascii_lowercase(),
                    );
                }
                for j in 0..usize::from(u16_at(source, file)?) {
                    let table = u32_at(source, file + 6 + j * 4)? as usize;
                    let segment = usize::from(u16_at(source, table)?);
                    let section = image
                        .sections
                        .get(segment - 1)
                        .context("Unknown source segment")?;
                    let count = usize::from(u16_at(source, table + 2)?);
                    for k in 0..count {
                        lines.push(SourceLine {
                            file: name.to_owned(),
                            line: u16_at(source, table + 4 + count * 4 + k * 2)?,
                            address: section.address + u32_at(source, table + 4 + k * 4)?,
                        });
                    }
                }
            }
        }
        lines.sort_by_key(|line| line.address);
        for s in sections.iter().filter(|s| s.kind == 0x125) {
            let symbols = section_data(s)?;
            result.raw_symbols.push((
                modules.get(&s.module).cloned().unwrap_or_default(),
                symbols.to_vec(),
            ));
            let mut p = 4;
            let mut current = None;
            while p < symbols.len() {
                let size = usize::from(u16_at(symbols, p)?) + 2;
                ensure!(size >= 4, "Invalid TD32 symbol length");
                let record = symbols.get(p..p + size).context("Truncated TD32 symbol")?;
                match u16_at(record, 2)? {
                    0x204 | 0x205 => {
                        let segment = usize::from(u16_at(record, 32)?);
                        let section = image
                            .sections
                            .get(segment.checked_sub(1).context("Invalid TD32 segment")?)
                            .context("Unknown TD32 segment")?;
                        let type_index = u32_at(record, 36)?;
                        result.procedures.push(Procedure {
                            name: result
                                .name(u32_at(record, 40)?)?
                                .trim_start_matches('@')
                                .replace('@', "."),
                            module: modules.get(&s.module).cloned().unwrap_or_default(),
                            address: section.address + u32_at(record, 28)?,
                            size: u32_at(record, 16)?,
                            type_index,
                            declaration: if comparison {
                                String::new()
                            } else {
                                result.describe(type_index, 0)?
                            },
                            locals: vec![],
                            lines: vec![],
                            instructions: vec![],
                        });
                        current = Some(result.procedures.len() - 1);
                    }
                    0x200 => {
                        if let Some(i) = current {
                            let type_index = u32_at(record, 8)?;
                            let local = Local {
                                name: result.name(u32_at(record, 12)?)?.to_owned(),
                                frame_offset: u32_at(record, 4)? as i32,
                                type_index,
                                declaration: if comparison {
                                    String::new()
                                } else {
                                    result.describe(type_index, 0)?
                                },
                            };
                            result.procedures[i].locals.push(local);
                        }
                    }
                    6 => current = None,
                    _ => (),
                }
                p += size;
            }
        }
        for procedure in &mut result.procedures {
            let start = lines.partition_point(|line| line.address < procedure.address);
            procedure.lines = lines[start..]
                .iter()
                .take_while(|line| line.address < procedure.address + procedure.size)
                .cloned()
                .collect();
        }
        Ok(result)
    }
    fn name(&self, index: u32) -> Result<&str> {
        self.names
            .get(index as usize)
            .map(String::as_str)
            .context("Unknown TD32 name index")
    }
    fn record(&self, index: u32) -> Result<&[u8]> {
        self.types
            .get(index.checked_sub(0x1000).context("Primitive TD32 type")? as usize)
            .map(Vec::as_slice)
            .context("Unknown TD32 type index")
    }
    fn qualified_name(&self, index: u32) -> Result<String> {
        Ok(self.name(index)?.trim_start_matches('@').replace('@', "."))
    }
    fn disassemble(&self, image: &Image, procedure: &Procedure) -> Result<Vec<DebugInstruction>> {
        let decoder = Decoder::new()?;
        decoder
            .decode(
                procedure.address,
                image.read_exact(procedure.address, procedure.size as usize)?,
            )?
            .into_iter()
            .map(|instruction| {
                let mut annotations = vec![];
                for line in procedure
                    .lines
                    .iter()
                    .filter(|line| line.address == instruction.address)
                {
                    annotations.push(format!("{}:{}", line.file, line.line));
                }
                for operand in &instruction.operands {
                    match operand.op_type {
                        X86OperandType::Imm(target) if instruction.call || instruction.jump => {
                            if let Some(callee) =
                                self.procedures.iter().find(|p| p.address == target as u32)
                            {
                                annotations.push(callee.name.clone());
                            }
                        }
                        X86OperandType::Mem(memory)
                            if memory.base().0 == X86Reg::X86_REG_EBP as u16 =>
                        {
                            if let Some(local) = procedure
                                .locals
                                .iter()
                                .find(|local| i64::from(local.frame_offset) == memory.disp())
                            {
                                annotations.push(local.name.clone());
                            }
                        }
                        _ => (),
                    }
                }
                Ok(DebugInstruction {
                    address: instruction.address,
                    text: instruction.text,
                    annotations,
                })
            })
            .collect()
    }
    fn property(&self, record: &[u8], depth: usize) -> Result<String> {
        let flags = u32_at(record, 8)?;
        let mut description = self.describe(u32_at(record, 4)?, depth + 1)?;
        // Borland property accessors: bits 1/2 distinguish methods from offsets.
        for (position, bit, mode) in [(18, 2, "read"), (22, 4, "write")] {
            let value = u32_at(record, position)?;
            if flags & bit == 0 {
                description.push_str(&format!(" {mode} [Self+{value:#x}]"));
            } else if value != 0 {
                description.push_str(&format!(" {mode} {}", self.qualified_name(value)?));
            }
        }
        Ok(description)
    }
    fn aggregate(&self, index: u32) -> Result<Aggregate> {
        let record = self.record(index)?;
        let fields = self.record(u32_at(record, 6)?)?;
        ensure!(u16_at(fields, 2)? == 0x204, "Expected TD32 field list");
        let mut aggregate = Aggregate {
            name: self.qualified_name(u32_at(record, 24)?)?,
            type_index: index,
            size: numeric(record, 28)?.0,
            base: None,
            members: vec![],
        };
        let mut p = 4;
        while p < fields.len() {
            if fields[p] >= 0xf0 {
                p += usize::from(fields[p] & 15);
                continue;
            }
            let leaf = u16_at(fields, p)?;
            match leaf {
                0x40a => p += 8, // synthetic VMT member
                0x400 => {
                    aggregate.base = Some(self.describe(u32_at(fields, p + 2)?, 0)?);
                    p += 8 + numeric(fields, p + 8)?.1;
                }
                0x406 => {
                    let type_index = u32_at(fields, p + 2)?;
                    let property =
                        type_index >= 0x1000 && u16_at(self.record(type_index)?, 2)? == 0x35;
                    let (offset, size) = numeric(fields, p + 16)?;
                    aggregate.members.push(Member {
                        ordinal: aggregate.members.len() + 1,
                        name: self.name(u32_at(fields, p + 8)?)?.to_owned(),
                        kind: if property { "property" } else { "field" },
                        type_index,
                        declaration: self.describe(type_index, 0)?,
                        offset: (!property).then_some(offset),
                        virtual_slot: None,
                    });
                    p += 16 + size;
                }
                0x408 => {
                    let count = u16_at(fields, p + 2)?;
                    ensure!(count == 1, "TD32 method group has {count} overloads");
                    let method = self.record(u32_at(fields, p + 4)?)?;
                    ensure!(u16_at(method, 2)? == 0x207, "Expected TD32 method list");
                    let type_index = u32_at(method, 6)?;
                    aggregate.members.push(Member {
                        ordinal: aggregate.members.len() + 1,
                        name: self.name(u32_at(fields, p + 8)?)?.to_owned(),
                        kind: "method",
                        type_index,
                        declaration: self.describe(type_index, 0)?,
                        offset: None,
                        virtual_slot: if method.len() >= 18 {
                            Some(u32_at(method, 14)?)
                        } else {
                            None
                        },
                    });
                    p += 12;
                }
                _ => anyhow::bail!("Unknown TD32 field leaf {leaf:#x} in {}", aggregate.name),
            }
        }
        Ok(aggregate)
    }
    fn arguments(&self, index: u32, depth: usize) -> Result<String> {
        let record = self.record(index)?;
        ensure!(u16_at(record, 2)? == 0x201, "Expected TD32 argument list");
        (0..usize::from(u16_at(record, 4)?))
            .map(|i| self.describe(u32_at(record, 6 + i * 4)?, depth + 1))
            .collect::<Result<Vec<_>>>()
            .map(|a| a.join(", "))
    }
    fn describe(&self, index: u32, depth: usize) -> Result<String> {
        if depth > 12 {
            return Ok(format!("type#{index:x}"));
        }
        if index < 0x1000 {
            return Ok(match index {
                3 => "void".into(),
                0x30 => "Boolean".into(),
                0x40 => "Single".into(),
                0x41 => "Double".into(),
                0x74 => "Integer".into(),
                0x75 => "Cardinal".into(),
                _ => format!("primitive#{index:x}"),
            });
        }
        let record = self.record(index)?;
        let leaf = u16_at(record, 2)?;
        Ok(match leaf {
            2 => {
                let target = u32_at(record, 6)?;
                let name = self.describe(target, depth + 1)?;
                if target >= 0x1000 && u16_at(self.record(target)?, 2)? == 4 {
                    name
                } else {
                    format!("^{name}")
                }
            }
            4..=6 => self.qualified_name(u32_at(record, 24)?)?,
            0x31 => self.name(u32_at(record, 8)?)?.to_owned(),
            0x35 => self.property(record, depth)?,
            0x39 => self.qualified_name(u32_at(record, 4)?)?,
            8 | 0x34 => {
                let result = u32_at(record, 4)?;
                let arguments = self.arguments(u32_at(record, 12)?, depth)?;
                let mut declaration = if result == 3 {
                    format!("procedure({arguments})")
                } else {
                    format!(
                        "function({arguments}): {}",
                        self.describe(result, depth + 1)?
                    )
                };
                if leaf == 0x34 {
                    declaration.push_str(" of object");
                }
                declaration
            }
            9 => format!(
                "method({}): {}",
                self.arguments(u32_at(record, 20)?, depth)?,
                self.describe(u32_at(record, 4)?, depth + 1)?
            ),
            _ => format!("type#{index:x} (leaf {leaf:#x})"),
        })
    }
}
fn numeric(record: &[u8], offset: usize) -> Result<(i64, usize)> {
    let tag = u16_at(record, offset)?;
    Ok(match tag {
        0..0x8000 => (i64::from(tag), 2),
        0x8000 => (
            i64::from(*record.get(offset + 2).context("Truncated numeric leaf")? as i8),
            3,
        ),
        0x8001 => (i64::from(u16_at(record, offset + 2)? as i16), 4),
        0x8002 => (i64::from(u16_at(record, offset + 2)?), 4),
        0x8003 => (i64::from(u32_at(record, offset + 2)? as i32), 6),
        0x8004 => (i64::from(u32_at(record, offset + 2)?), 6),
        _ => anyhow::bail!("Unknown TD32 numeric leaf {tag:#x}"),
    })
}
pub fn command(
    binary: &Path,
    selector: &str,
    types: bool,
    lines: bool,
    asm: bool,
    json: bool,
    rebuilt: Option<&Path>,
) -> Result<i32> {
    if let Some(rebuilt) = rebuilt {
        ensure!(
            !types && !lines && !asm,
            "TD32 --compare compares procedure metadata; --type, --lines and --asm are inspection options"
        );
        return compare::command(binary, rebuilt, selector, json);
    }
    let mut debug = DebugInfo::open(binary)?;
    let needle = selector.to_ascii_lowercase();
    if types {
        let mut aggregates = vec![];
        for (i, record) in debug.types.iter().enumerate() {
            if matches!(u16_at(record, 2)?, 4 | 5)
                && debug
                    .name(u32_at(record, 24)?)?
                    .to_ascii_lowercase()
                    .contains(&needle)
            {
                aggregates.push(debug.aggregate(i as u32 + 0x1000)?);
            }
        }
        ensure!(
            !aggregates.is_empty(),
            "No TD32 class/record matches {selector}"
        );
        if json {
            println!("{}", serde_json::to_string_pretty(&aggregates)?);
        } else {
            for aggregate in aggregates {
                println!(
                    "{}: {} bytes [type {:#x}]",
                    aggregate.name, aggregate.size, aggregate.type_index
                );
                if let Some(base) = aggregate.base {
                    println!("  inherits {base}");
                }
                for m in aggregate.members {
                    let mut location = String::new();
                    if let Some(offset) = m.offset {
                        location.push_str(&format!(" at {offset:#x}"));
                    }
                    if let Some(slot) = m.virtual_slot {
                        location.push_str(&format!(" virtual {slot:#x}"));
                    }
                    println!(
                        "  {:3} {:8} {}: {}{}",
                        m.ordinal, m.kind, m.name, m.declaration, location
                    );
                }
            }
        }
        return Ok(0);
    }
    if asm {
        let image = Image::open(binary)?;
        for i in 0..debug.procedures.len() {
            if debug.procedures[i]
                .name
                .to_ascii_lowercase()
                .contains(&needle)
            {
                debug.procedures[i].instructions =
                    debug.disassemble(&image, &debug.procedures[i])?;
            }
        }
    }
    let procedures: Vec<_> = debug
        .procedures
        .iter()
        .filter(|p| p.name.to_ascii_lowercase().contains(&needle))
        .collect();
    ensure!(
        !procedures.is_empty(),
        "No TD32 procedure matches {selector}"
    );
    if json {
        println!("{}", serde_json::to_string_pretty(&procedures)?);
    } else {
        for p in procedures {
            println!(
                "{} at {:#x}, {} bytes\n  {}",
                p.name, p.address, p.size, p.declaration
            );
            for local in &p.locals {
                println!(
                    "  EBP{}{:#x}  {}: {} [type {:#x}]",
                    if local.frame_offset < 0 { '-' } else { '+' },
                    local.frame_offset.unsigned_abs(),
                    local.name,
                    local.declaration,
                    local.type_index
                );
            }
            if lines && !asm {
                for line in &p.lines {
                    println!("  {:#x}  {}:{}", line.address, line.file, line.line);
                }
            }
            for instruction in &p.instructions {
                let annotations = if instruction.annotations.is_empty() {
                    String::new()
                } else {
                    format!(" ; {}", instruction.annotations.join(", "))
                };
                println!(
                    "  {:#x}  {}{}",
                    instruction.address, instruction.text, annotations
                );
            }
        }
    }
    Ok(0)
}
