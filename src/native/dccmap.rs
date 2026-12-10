//! DCC32 detailed MAP files: public symbols and linker unit contributions.

use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Symbol {
    pub address: u32,
    pub name: String,
    pub section: u16,
}

#[derive(Debug, Serialize)]
pub struct Contribution {
    pub unit: String,
    pub class: String,
    pub section: String,
    pub address: u32,
    pub end: u32,
}
#[derive(Debug, Serialize)]
pub struct MapFile {
    pub symbols: Vec<Symbol>,
    pub contributions: Vec<(u32, u32, String)>,
    pub storage: Vec<Contribution>,
}

pub type SourceLines = BTreeMap<String, BTreeMap<u32, BTreeSet<usize>>>;

/// An entry PC can have multiple source records. Keep them all, including a
/// zero for records attributed to an include instead of the staged unit.
fn source_lines(text: &str, code_base: u32, units: &BTreeSet<&str>) -> SourceLines {
    let mut result = SourceLines::new();
    let mut active = None;
    for line in text.lines() {
        if let Some(header) = line.strip_prefix("Line numbers for ") {
            active = header
                .strip_suffix(") segment .text")
                .and_then(|h| h.split_once('('))
                .and_then(|(unit, file)| {
                    let unit = unit.to_ascii_lowercase();
                    let basename = file.rsplit(['/', '\\']).next()?;
                    let main = ["pas", "dpr"].iter().any(|extension| {
                        basename.eq_ignore_ascii_case(&format!("{unit}.{extension}"))
                    });
                    units.contains(unit.as_str()).then_some((unit, main))
                });
            continue;
        }
        if let Some((unit, main)) = &active {
            let mut fields = line.split_ascii_whitespace();
            while let (Some(number), Some(location)) = (fields.next(), fields.next()) {
                let Some(offset) = location.strip_prefix("0001:") else {
                    break;
                };
                let (Ok(line), Ok(offset)) =
                    (number.parse::<usize>(), u32::from_str_radix(offset, 16))
                else {
                    break;
                };
                if let Some(pc) = code_base.checked_add(offset) {
                    result
                        .entry(unit.clone())
                        .or_default()
                        .entry(pc)
                        .or_default()
                        .insert(if *main { line } else { 0 });
                }
            }
        }
    }
    result
}

impl MapFile {
    pub fn parse(text: &str) -> Result<Self> {
        Ok(Self::parse_bases(text, &BTreeMap::new())?.0)
    }

    pub fn read(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path)?;
        for extension in ["exe", "dll", "bpl"] {
            let binary = path.with_extension(extension);
            if binary.is_file() {
                return Self::parse_image(&text, &fs::read(binary)?);
            }
        }
        Self::parse(&text)
    }

    pub fn parse_image(text: &str, bytes: &[u8]) -> Result<Self> {
        Ok(Self::parse_image_with_source_lines(text, bytes, &BTreeSet::new())?.0)
    }

    pub fn parse_image_with_source_lines(
        text: &str,
        bytes: &[u8],
        units: &BTreeSet<&str>,
    ) -> Result<(Self, SourceLines)> {
        let pe = goblin::pe::PE::parse(bytes)?;
        let mut sections = BTreeMap::new();
        for section in &pe.sections {
            let name = section.name()?.to_ascii_lowercase();
            let name = match name.as_str() {
                "code" => ".text",
                "data" => ".data",
                "bss" => ".bss",
                _ => &name,
            };
            sections.insert(
                name.to_owned(),
                pe.image_base as u32 + section.virtual_address,
            );
        }
        let (map, bases) = Self::parse_bases(text, &sections)?;
        let lines = if let Some(base) = bases.get(&1).filter(|_| !units.is_empty()) {
            source_lines(text, *base, units)
        } else {
            SourceLines::new()
        };
        Ok((map, lines))
    }

    fn parse_bases(
        text: &str,
        sections: &BTreeMap<String, u32>,
    ) -> Result<(Self, BTreeMap<u16, u32>)> {
        let mut bases = BTreeMap::new();
        let mut symbols = BTreeSet::new();
        let mut contributions = Vec::new();
        let mut storage = Vec::new();
        let mut owners = Vec::new();
        let mut legacy = false;
        for line in text.lines() {
            let fields: Vec<_> = line.split_whitespace().collect();
            let Some((segment, offset)) = fields.first().and_then(|f| f.split_once(':')) else {
                continue;
            };
            if segment.len() != 4 || offset.len() != 8 {
                continue;
            }
            let (Ok(segment), Ok(offset)) = (
                u16::from_str_radix(segment, 16),
                u32::from_str_radix(offset, 16),
            ) else {
                continue;
            };
            if fields.len() >= 4 && fields[1].ends_with('H') && fields[2].starts_with('.') {
                if fields[2] == ".text" {
                    legacy = offset == 0;
                }
                // Delphi 7 combines DATA/BSS into one segment. The first row
                // establishes its base; the BSS row must not replace it.
                if let std::collections::btree_map::Entry::Vacant(e) = bases.entry(segment) {
                    let base = if legacy {
                        sections
                            .get(fields[2])
                            .copied()
                            .context("Delphi 7 MAP requires its linked PE image")?
                            .checked_sub(offset)
                            .context("Invalid legacy MAP section offset")?
                    } else {
                        offset
                    };
                    e.insert(base);
                }
            } else if let Some(base) = bases.get(&segment) {
                if fields.len() >= 3 {
                    let attrs: BTreeMap<_, _> = fields[2..]
                        .iter()
                        .filter_map(|p| p.split_once('='))
                        .collect();
                    if let Some(unit) = attrs.get("M") {
                        let low = base + offset;
                        let high = low
                            .checked_add(u32::from_str_radix(fields[1], 16)?)
                            .ok_or_else(|| anyhow::anyhow!("MAP contribution overflows Win32"))?;
                        owners.push((segment, low, high, (*unit).to_owned()));
                        storage.push(Contribution {
                            unit: (*unit).into(),
                            class: attrs.get("C").copied().unwrap_or("").into(),
                            section: attrs.get("S").copied().unwrap_or("").into(),
                            address: low,
                            end: high,
                        });
                        if attrs.get("C") == Some(&"CODE") && attrs.get("S") == Some(&".text") {
                            contributions.push((low, high, (*unit).to_owned()));
                        }
                    }
                } else if fields.len() == 2
                    && fields[1]
                        .chars()
                        .all(|c| c.is_alphanumeric() || "_.@$".contains(c))
                {
                    symbols.insert(Symbol {
                        // D5 encodes absolute TLS markers as a negative section offset.
                        address: base.wrapping_add(offset),
                        name: fields[1].into(),
                        section: segment,
                    });
                }
            }
        }
        ensure!(!symbols.is_empty(), "No linked symbols in MAP");
        let mut symbols = symbols.into_iter().collect::<Vec<_>>();
        if legacy {
            for symbol in &mut symbols {
                let units = owners
                    .iter()
                    .filter(|(segment, low, high, _)| {
                        *segment == symbol.section
                            && *low <= symbol.address
                            && symbol.address < *high
                    })
                    .map(|(_, _, _, unit)| unit)
                    .collect::<BTreeSet<_>>();
                if units.len() == 1 {
                    symbol.name = format!("{}.{}", units.first().unwrap(), symbol.name);
                }
            }
        }
        Ok((
            Self {
                symbols,
                contributions,
                storage,
            },
            bases,
        ))
    }

    pub fn unit_at(&self, address: u32) -> Option<&str> {
        self.contributions
            .iter()
            .find(|(low, high, _)| *low <= address && address < *high)
            .map(|(_, _, name)| name.as_str())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn detailed_lines_distinguish_unit_source_from_includes_and_other_units() {
        let map = "Line numbers for Mods(Mods.pas) segment .text\n\n 10 0001:00000020   11 0001:00000020   33 0001:00000040\nLine numbers for Mods(Common.inc) segment .text\n 19 0001:00000040\nLine numbers for Other(Mods.pas) segment .text\n 40 0001:00000020";
        let records = source_lines(map, 0x401000, &BTreeSet::from(["mods"]));
        assert_eq!(records["mods"][&0x401020], BTreeSet::from([10, 11]));
        assert_eq!(records["mods"][&0x401040], BTreeSet::from([0, 33]));
        assert!(!records.contains_key("other"));
        let program = source_lines(
            "Line numbers for Main(Z:\\build\\Main.dpr) segment .text\n 25 0001:00000100\nLine numbers for Main(Helper.inc) segment .text\n 1 0001:00000110",
            0x401000,
            &BTreeSet::from(["main"]),
        );
        assert_eq!(program["main"][&0x401100], BTreeSet::from([25]));
        assert_eq!(program["main"][&0x401110], BTreeSet::from([0]));
    }

    #[test]
    fn delphi7_relative_and_unqualified_map() -> Result<()> {
        let text = "0001:00000000 00000200H .text CODE\n0002:00000000 000000A0H .data DATA\n0002:000000A0 00000100H .bss BSS\n0001:00000010 00000020 C=CODE S=.text M=Alpha\n0002:00001000 00000020 C=BSS S=.bss M=Alpha\n0001:00000010 Work\n0002:00001004 State\n";
        let (map, _) = MapFile::parse_bases(
            text,
            &BTreeMap::from([(".text".into(), 0x401000), (".data".into(), 0x404000)]),
        )?;
        assert_eq!(map.symbols[0].name, "Alpha.Work");
        assert_eq!(map.symbols[0].address, 0x401010);
        assert_eq!(map.symbols[1].address, 0x405004);
        assert_eq!(map.unit_at(0x401010), Some("Alpha"));
        assert!(MapFile::parse(text).is_err());
        Ok(())
    }
    #[test]
    fn duplicate_publics_and_contributions() -> Result<()> {
        let map = MapFile::parse(
            "0001:00401000 00000200H .text CODE\n0001:00000010 00000020 C=CODE S=.text M=Alpha\n0001:00000010 Alpha.Work\n0001:00000010 Alpha.Work\n0001:00000010 Alpha.Alias\n",
        )?;
        assert_eq!(map.symbols.len(), 2);
        assert_eq!(map.unit_at(0x40102f), Some("Alpha"));
        assert_eq!(map.unit_at(0x401030), None);
        Ok(())
    }
}
