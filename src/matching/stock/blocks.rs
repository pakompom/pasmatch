//! Paired linker contributions surrounding complete C object code.

use super::{VerifiedBody, chunks, lifecycle, n, string};
use crate::project::library::{Bss, Object, Span};
use crate::{
    matching::symbols::Symbols,
    native::{dccmap::MapFile, flow, image::Image, intervals, x86::Decoder},
};
use anyhow::{Context, Result, ensure};
use capstone::arch::x86::X86OperandType;
use serde_json::Value;
use std::{collections::BTreeMap, ops::Range};

impl Span {
    fn pair(&self, reference: u32) -> Result<Pair> {
        let size = self
            .end
            .checked_sub(self.address)
            .filter(|&n| n != 0)
            .context("Empty or reversed stock object span")?;
        let end = reference
            .checked_add(size)
            .context("Stock object span overflow")?;
        Ok(Pair {
            native: self.address..self.end,
            reference: reference..end,
        })
    }
}

struct Pair {
    native: Range<u32>,
    reference: Range<u32>,
}

impl Pair {
    fn translate(&self, address: u32) -> u32 {
        self.reference.start + (address - self.native.start)
    }

    fn size(&self) -> usize {
        self.native.len()
    }
}

fn linked(symbols: &Symbols, map: &MapFile, address: u32, name: &str, code: bool) -> Result<u32> {
    let mut hits = map.symbols.iter().filter(|s| {
        (s.section == 1) == code
            && s.name.eq_ignore_ascii_case(name)
            && symbols.linked.get(&s.address) == Some(&address)
    });
    let hit = hits
        .next()
        .with_context(|| format!("No linked object anchor {name}"))?;
    ensure!(
        hits.next().is_none(),
        "Ambiguous linked object anchor {name}"
    );
    Ok(hit.address)
}

fn same_target(symbols: &Symbols, ranges: &[Pair], native: u32, reference: u32) -> bool {
    if let Some(pair) = ranges.iter().find(|r| r.native.contains(&native)) {
        return pair.translate(native) == reference;
    }
    if ranges.iter().any(|r| r.reference.contains(&reference)) {
        return false;
    }
    let evidence = &symbols.evidence;
    if let Some(&address) = symbols.linked.get(&reference)
        && evidence.canonical(address) == evidence.canonical(native)
    {
        return true;
    }
    let identity = |image: usize, address| {
        symbols.images[image]
            .imports
            .get(&address)
            .or_else(|| symbols.images[image].imported_target(address))
    };
    identity(0, native).is_some_and(|api| identity(1, reference) == Some(api))
}

fn compare_range(
    symbols: &Symbols,
    ranges: &[Pair],
    pair: &Pair,
    mut fixups: BTreeMap<u32, usize>,
) -> Result<()> {
    let [native, reference] = symbols.images;
    let sites = |image: &Image, range: &Range<u32>| -> Result<Vec<u32>> {
        let i = image.relocations.partition_point(|&a| a < range.start);
        ensure!(
            i == 0 || image.relocations[i - 1].saturating_add(4) <= range.start,
            "Relocation crosses object start"
        );
        image.relocations[i..]
            .iter()
            .take_while(|&&a| a < range.end)
            .map(|&a| {
                ensure!(range.end - a >= 4, "Relocation crosses object end");
                Ok(a - range.start)
            })
            .collect()
    };
    let offsets = sites(native, &pair.native)?;
    ensure!(
        offsets == sites(reference, &pair.reference)?,
        "Stock object relocation slots differ"
    );
    for offset in offsets {
        let site = pair.native.start + offset;
        ensure!(
            same_target(
                symbols,
                ranges,
                native.u32(site).context("Truncated native pointer")?,
                reference
                    .u32(pair.reference.start + offset)
                    .context("Truncated linked pointer")?
            ) && fixups.insert(site, 4).is_none(),
            "Unresolved stock object pointer at {site:#x}"
        );
    }
    let left = native.read_exact(pair.native.start, pair.size())?;
    let right = reference.read_exact(pair.reference.start, pair.size())?;
    let mut previous = 0;
    for (site, width) in fixups {
        let next = (site - pair.native.start) as usize;
        ensure!(
            previous <= next && next + width <= left.len(),
            "Overlapping or truncated object fixup at {site:#x}"
        );
        ensure!(
            left[previous..next] == right[previous..next],
            "Stock object bytes differ before fixup at {site:#x}"
        );
        previous = next + width;
    }
    ensure!(
        left[previous..] == right[previous..],
        "Stock object bytes differ at the end of {:#x}",
        pair.native.start
    );
    Ok(())
}

fn counter(image: &Image, decoder: &Decoder, start: u32, offset: u32) -> Result<(bool, u32)> {
    // Require a complete instruction at the reviewed unit-entry boundary.
    let site = start
        .checked_add(offset)
        .context("Lifecycle operand overflow")?;
    let body = decoder.decode_prefix(start, image.read(start, (offset + 5) as usize))?;
    let ins = body
        .iter()
        .find(|i| i.address + 2 == site)
        .context("Missing unit lifecycle instruction boundary")?;
    lifecycle::counter_operand(image, ins)
        .with_context(|| format!("Expected relocated unit lifecycle counter at {site:#x}"))
}

fn bss_pair(
    symbols: &Symbols,
    map: &MapFile,
    decoder: &Decoder,
    unit: &str,
    row: &Bss,
) -> Result<Pair> {
    let [native, reference] = symbols.images;
    let mut contributions = map.storage.iter().filter(|s| {
        s.class == "BSS" && s.section == row.section && s.unit.eq_ignore_ascii_case(unit)
    });
    let contribution = contributions.next().context("Missing stock object BSS")?;
    let pair = row.span.pair(contribution.address)?;
    ensure!(
        contributions.next().is_none() && contribution.end == pair.reference.end,
        "Ambiguous stock object BSS extent"
    );
    for (image, range) in [(native, &pair.native), (reference, &pair.reference)] {
        ensure!(
            lifecycle::uninitialized(image, range.start, range.end),
            "Stock object BSS must be uninitialized writable storage"
        );
    }
    let mut operations = BTreeMap::new();
    for anchor in &row.anchors {
        ensure!(anchor.offset <= 64, "Unexpected unit lifecycle offset");
        let start = linked(symbols, map, anchor.address, &anchor.symbol, true)?;
        let (opcode, left) = counter(native, decoder, anchor.address, anchor.offset)?;
        let (other, right) = counter(reference, decoder, start, anchor.offset)?;
        ensure!(
            opcode == other
                && left == pair.native.start
                && right == pair.reference.start
                && operations.insert(opcode, anchor.address).is_none(),
            "Unit lifecycle sites disagree on stock BSS counter"
        );
    }
    ensure!(
        operations.len() == 2 && operations[&true] != operations[&false],
        "Expected paired increment and decrement of stock BSS counter"
    );
    Ok(pair)
}

fn relative_fixups(
    symbols: &Symbols,
    decoder: &Decoder,
    (address, ranges): (u32, &[(u32, u32)]),
    pairs: &[Pair],
    fixups: &mut BTreeMap<u32, usize>,
) -> Result<()> {
    let [native, reference] = symbols.images;
    let resolver = crate::matching::symbols::FlowSymbols { symbols, image: 0 };
    let walk = flow::decode(native, decoder, address, ranges, &resolver)?;
    let tables = intervals::merge(
        walk.cases
            .iter()
            .map(|(&a, t)| (a, a + t.bytes.len() as u32))
            .chain(walk.tables.iter().map(|(&a, b)| (a, a + b.len() as u32)))
            .collect(),
    )?;
    let code = &pairs[0];
    for &(lo, hi) in ranges {
        let mut cursor = lo;
        for (start, end) in tables
            .iter()
            .copied()
            .filter(|&(a, b)| a < hi && lo < b)
            .chain([(hi, hi)])
        {
            ensure!(
                cursor <= start && end <= hi,
                "Cross-chunk stock object table"
            );
            let len = (start - cursor) as usize;
            let linked = code.translate(cursor);
            let left = decoder.decode(cursor, native.read_exact(cursor, len)?)?;
            let right = decoder.decode(linked, reference.read_exact(linked, len)?)?;
            ensure!(
                left.len() == right.len(),
                "Different stock object instruction boundaries"
            );
            for (a, b) in left.iter().zip(&right) {
                ensure!(
                    code.translate(a.address) == b.address
                        && a.id == b.id
                        && a.bytes.len() == b.bytes.len(),
                    "Different stock object instruction at {:#x}",
                    a.address
                );
                if !a.call && !a.jump {
                    continue;
                }
                match (
                    a.operands.first().map(|o| &o.op_type),
                    b.operands.first().map(|o| &o.op_type),
                ) {
                    (Some(X86OperandType::Imm(target)), Some(X86OperandType::Imm(other))) => {
                        let site = a.address + u32::from(a.imm_offset);
                        let width = usize::from(a.imm_size);
                        ensure!(
                            matches!(width, 1 | 2 | 4)
                                && a.imm_offset != 0
                                && a.imm_offset == b.imm_offset
                                && a.imm_size == b.imm_size
                                && usize::from(a.imm_offset) + width == a.bytes.len()
                                && same_target(symbols, pairs, *target as u32, *other as u32)
                                && *fixups.entry(site).or_insert(width) == width,
                            "Stock object transfer differs at {site:#x}"
                        );
                    }
                    (Some(X86OperandType::Imm(_)), _) | (_, Some(X86OperandType::Imm(_))) => {
                        anyhow::bail!("Stock object transfer encoding changed")
                    }
                    _ => {}
                }
            }
            cursor = end;
        }
    }
    Ok(())
}

impl Object {
    pub(super) fn verify(
        &self,
        symbols: &Symbols,
        map: &MapFile,
        decoder: &Decoder,
        functions: &BTreeMap<u32, &Value>,
    ) -> Result<Vec<VerifiedBody>> {
        let code = self.code.span.pair(linked(
            symbols,
            map,
            self.code.span.address,
            &self.code.start_symbol,
            true,
        )?)?;
        ensure!(
            code.reference.end
                == linked(
                    symbols,
                    map,
                    self.code.span.end,
                    &self.code.end_symbol,
                    true,
                )?
                && map.contributions.iter().any(|(lo, hi, unit)| {
                    *lo <= code.reference.start
                        && code.reference.end < *hi
                        && unit.eq_ignore_ascii_case(&self.unit)
                }),
            "Stock object code bounds disagree with its unit"
        );
        let mut pairs = vec![code];
        for data in &self.data {
            let address = linked(symbols, map, data.span.address, &data.symbol, false)?;
            let pair = data.span.pair(address)?;
            ensure!(
                map.storage.iter().any(|s| {
                    s.unit.eq_ignore_ascii_case(&self.unit)
                        && s.class == "DATA"
                        && s.section == ".data"
                        && s.address == pair.reference.start
                        && s.end == pair.reference.end
                }),
                "Stock object data bounds disagree with its unit"
            );
            pairs.push(pair);
        }
        let backed = pairs.len();
        for row in &self.bss {
            pairs.push(bss_pair(symbols, map, decoder, &self.unit, row)?);
        }
        for (index, pair) in pairs.iter().enumerate() {
            for other in &pairs[..index] {
                let overlaps = |a: &Range<u32>, b: &Range<u32>| a.start < b.end && b.start < a.end;
                ensure!(
                    !overlaps(&pair.native, &other.native)
                        && !overlaps(&pair.reference, &other.reference),
                    "Overlapping stock object spans"
                );
            }
        }

        let code = &pairs[0];
        let mut bodies = Vec::new();
        let mut fixups = BTreeMap::new();
        for (&address, row) in functions {
            let ranges = chunks(row).collect::<Vec<_>>();
            if !ranges
                .iter()
                .any(|&(low, high)| low < code.native.end && code.native.start < high)
            {
                continue;
            }
            let ranges = intervals::merge(ranges)?;
            let bytes = ranges
                .iter()
                .map(|&(low, high)| (high - low) as usize)
                .sum();
            let [(start, _), ..] = ranges.as_slice() else {
                anyhow::bail!("Missing stock object function ranges");
            };
            let end = ranges.last().unwrap().1;
            let category = string(row, "category");
            ensure!(
                address == *start
                    && code.native.contains(&address)
                    && end <= code.native.end
                    && bytes == n(row, "size") as usize
                    && matches!(category, "stdlib" | "third_party")
                    && string(row, "unit").eq_ignore_ascii_case(&self.unit),
                "Conflicting ownership of stock object function at {address:#x}"
            );
            relative_fixups(symbols, decoder, (address, &ranges), &pairs, &mut fixups)?;
            bodies.push(VerifiedBody {
                address,
                end,
                name: symbols
                    .evidence
                    .names
                    .get(&address)
                    .map_or_else(|| string(row, "name").to_owned(), Clone::clone),
                bytes,
                reference: code.translate(address),
                third_party: category == "third_party",
            });
        }
        compare_range(symbols, &pairs, code, fixups)?;
        for pair in &pairs[1..backed] {
            compare_range(symbols, &pairs, pair, BTreeMap::new())?;
        }
        Ok(bodies)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::dccmap::Symbol;
    use serde_json::json;

    #[test]
    fn object_proof_resolves_targets_and_retains_only_indexed_bodies() -> Result<()> {
        let fixture = |base: u32, callee: u32, pointer: u32, relocation: u32, padding: u8| {
            let mut code = vec![0xb8];
            code.extend_from_slice(&(base + pointer).to_le_bytes());
            code.push(0xe8);
            code.extend_from_slice(&(callee - 10).to_le_bytes());
            code.extend_from_slice(&[0xc3, padding]);
            code.resize(0x30, 0xc3);
            Image::fixture(base, code, vec![base + relocation])
        };
        let native = fixture(0x1000, 0x20, 0, 1, 0x90);
        let reference = fixture(0x2000, 0x22, 0, 1, 0x90);
        let changed_branch = fixture(0x2000, 0x20, 0, 1, 0x90);
        let changed_pointer = fixture(0x2000, 0x22, 2, 1, 0x90);
        let missing_relocation = fixture(0x2000, 0x22, 0, 2, 0x90);
        let changed_padding = fixture(0x2000, 0x22, 0, 1, 0xcc);
        let mut symbols = Symbols {
            linked: BTreeMap::from([(0x2000, 0x1000), (0x200c, 0x100c), (0x2022, 0x1020)]),
            ..Symbols::fixture(&native, &reference)
        };
        let map = MapFile {
            symbols: vec![
                Symbol {
                    address: 0x2000,
                    name: "Probe.Start".into(),
                    section: 1,
                },
                Symbol {
                    address: 0x200c,
                    name: "Probe.Finalization".into(),
                    section: 1,
                },
            ],
            contributions: vec![(0x2000, 0x2010, "Probe".into())],
            storage: Vec::new(),
        };
        let object: Object = serde_json::from_value(json!({
            "unit": "Probe",
            "code": {
                "address": "0x1000", "end": "0x100C",
                "start_symbol": "Probe.Start", "end_symbol": "Probe.Finalization"
            }
        }))?;
        let function = json!({
            "category": "stdlib", "unit": "Probe", "name": "sub_1000",
            "chunks": [[0x1000, 0x100b]], "size": 11,
        });
        let functions = BTreeMap::from([(0x1000, &function)]);
        let decoder = Decoder::new()?;
        let proved = object.verify(&symbols, &map, &decoder, &functions)?;
        assert_eq!(proved.len(), 1);
        assert_eq!(proved[0].address, 0x1000);
        assert_eq!(proved[0].reference, 0x2000);
        assert_eq!(proved[0].bytes, 11);
        for changed in [
            &changed_branch,
            &changed_pointer,
            &missing_relocation,
            &changed_padding,
        ] {
            symbols.images[1] = changed;
            assert!(object.verify(&symbols, &map, &decoder, &functions).is_err());
        }
        Ok(())
    }
}
