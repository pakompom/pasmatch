//! Reviewed constant data used by otherwise complete stock routine proofs.

use super::{Symbols, full_body, function};
use crate::native::{dccmap::MapFile, image::Image, x86::Decoder};
use crate::project::library::{Library, ManagedStringArray, Table};
use anyhow::{Result, ensure};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Literals {
    atoms: BTreeMap<u32, Vec<u8>>,
    tables: Vec<Table>,
    managed_arrays: BTreeMap<(u32, u32), ManagedStringArray>,
}

fn payload(image: &Image, address: u32, size: usize) -> Option<&[u8]> {
    let at = image.relocations.partition_point(|&site| site < address);
    let straddles = at != 0 && image.relocations[at - 1].saturating_add(4) > address;
    (size > 0 && size <= 65536 && !straddles && !image.has_relocation(address, size))
        .then(|| image.read_exact(address, size).ok())
        .flatten()
}

fn code_atom(image: &Image, address: u32, data: &[u8]) -> bool {
    image
        .section(address)
        .is_some_and(|section| section.flags & 0xa0000000 == 0x20000000)
        && payload(image, address, data.len()) == Some(data)
}

fn string_array(image: &Image, address: u32, count: u32) -> Option<Vec<&[u8]>> {
    let size = count.checked_mul(4)?;
    let end = address.checked_add(size)?;
    if !(1..=4096).contains(&count)
        || !address.is_multiple_of(4)
        || !image.section(address).is_some_and(|section| {
            section.flags & 0xa0000000 == 0x80000000 && end - section.address <= section.raw_size
        })
        || image.has_relocation(address.saturating_sub(3), 3)
    {
        return None;
    }
    (address..end)
        .step_by(4)
        .map(|slot| {
            let pointer = image.u32(slot)?;
            if pointer == 0 && !image.has_relocation(slot, 4) {
                return Some(&[][..]);
            }
            if !image.relocated(slot) || image.has_relocation(slot + 1, 3) {
                return None;
            }
            let start = pointer.checked_sub(8)?;
            let length = image.u32(pointer - 4)? as usize;
            if !(1..65536).contains(&length) || image.u32(start)? != u32::MAX {
                return None;
            }
            let data = image.read_exact(start, length + 9).ok()?;
            (data.last() == Some(&0) && code_atom(image, start, data)).then(|| &data[8..8 + length])
        })
        .collect()
}

fn finalized_array(symbols: &Symbols, image: usize, site: u32, count: u32) -> Option<u32> {
    let img = symbols.images[image];
    let instructions = img.read_exact(site, 21).ok()?;
    // mov eax, array; mov ecx, count; mov edx, [type info]; call @FinalizeArray
    if instructions[0] != 0xb8
        || instructions[5] != 0xb9
        || instructions[10..12] != [0x8b, 0x15]
        || instructions[16] != 0xe8
        || img.u32(site + 6)? != count
        || !img.relocated(site + 1)
        || !img.relocated(site + 12)
    {
        return None;
    }
    let type_cell = img.u32(site + 12)?;
    if !img.relocated(type_cell) || symbols.rtti(image, img.u32(type_cell)?, &[])? != "rtti:10:" {
        return None;
    }
    let destination = (site + 21).wrapping_add(img.u32(site + 17)?);
    symbols
        .identity(image, destination, 0, false, 0)?
        .is_symbol("System.@FinalizeArray")
        .then_some(img.u32(site + 1)?)
}

impl Literals {
    pub(super) fn read(catalog: &Library, native: &Image) -> Result<Self> {
        let mut atoms = BTreeMap::new();
        let mut tables = Vec::new();
        let mut managed_arrays = BTreeMap::new();
        for atom in &catalog.stock_literals {
            ensure!(
                !atom.bytes.is_empty(),
                "Expected hex bytes for stock literal at {:#x}",
                atom.address
            );
            let data = crate::util::unhex(&atom.bytes)?;
            ensure!(
                code_atom(native, atom.address, &data)
                    && atoms.insert(atom.address, data).is_none(),
                "Invalid or duplicate stock literal at {:#x}",
                atom.address
            );
        }
        for table in &catalog.stock_scoped_constants {
            ensure!(
                table.stock_symbol.contains('.')
                    && payload(native, table.address, table.size).is_some(),
                "Invalid stock constant table at {:#x}",
                table.address
            );
            tables.push(table.clone());
        }
        for array in &catalog.stock_managed_string_arrays {
            ensure!(
                array.routine <= array.site
                    && string_array(native, array.address, array.count).is_some()
                    && managed_arrays
                        .insert((array.routine, array.site), array.clone())
                        .is_none(),
                "Invalid stock managed string array"
            );
        }
        Ok(Self {
            atoms,
            tables,
            managed_arrays,
        })
    }

    pub(super) fn bind_tables(&self, symbols: &mut Symbols, map: &MapFile) {
        let [native, reference] = symbols.images;
        let mut candidates = BTreeMap::<u32, BTreeSet<usize>>::new();
        for table in &self.tables {
            let Some(bytes) = payload(native, table.address, table.size) else {
                continue;
            };
            let unit = table.stock_symbol.split_once('.').unwrap().0;
            for symbol in map
                .symbols
                .iter()
                .filter(|s| s.section != 1 && s.name.eq_ignore_ascii_case(&table.stock_symbol))
            {
                let Some(end) = symbol.address.checked_add(table.size as u32) else {
                    continue;
                };
                let next = map.symbols.partition_point(|s| s.address <= symbol.address);
                if map.symbols.get(next).is_some_and(|s| s.address < end)
                    || !map.storage.iter().any(|s| {
                        s.class == "DATA"
                            && s.unit.eq_ignore_ascii_case(unit)
                            && s.address <= symbol.address
                            && end <= s.end
                    })
                    || payload(reference, symbol.address, table.size) != Some(bytes)
                {
                    continue;
                }
                let width = symbols.states[0]
                    .constants
                    .entry(table.address)
                    .or_insert(table.size);
                if *width == table.size {
                    candidates
                        .entry(symbol.address)
                        .or_default()
                        .insert(table.size);
                }
            }
        }
        for (address, sizes) in candidates {
            let width = if sizes.len() == 1 {
                *sizes.first().unwrap()
            } else {
                let next = map.symbols.partition_point(|s| s.address <= address);
                let Some(next) = map.symbols.get(next) else {
                    continue;
                };
                // A smaller atom can match the beginning of a longer one.
                // When both fit, require the next actual MAP symbol in the
                // same data contribution to name the complete boundary.
                let width = (next.address - address) as usize;
                if next.section == 1
                    || !sizes.contains(&width)
                    || !map
                        .storage
                        .iter()
                        .any(|s| s.class == "DATA" && s.address <= address && next.address < s.end)
                {
                    continue;
                }
                width
            };
            symbols.states[1].constants.entry(address).or_insert(width);
        }
    }

    pub(super) fn prove(
        &self,
        symbols: &mut Symbols,
        decoder: &Decoder,
        (start, end): (u32, u32),
        (linked, limit): (u32, u32),
        bridges: &[u32],
    ) -> Option<usize> {
        let [native, reference] = symbols.images;
        let arrays = self.managed_arrays.range((start, start)..(start, end));
        let has_arrays = arrays.clone().next().is_some();
        if (!has_arrays && self.atoms.is_empty())
            || linked
                .checked_add(end - start)
                .is_none_or(|end| end > limit)
        {
            return None;
        }
        let has_atom = native.relocations
            [native.relocations.partition_point(|&site| site < start)..]
            .iter()
            .take_while(|&&site| site < end)
            .any(|&site| {
                native
                    .u32(site)
                    .is_some_and(|target| self.atoms.contains_key(&target))
            });
        if !has_atom && !has_arrays {
            return None;
        }
        let original = function(0, start, &[(start, end)], symbols, decoder, false).ok()?;
        let mut managed = BTreeMap::new();
        for (_, array) in arrays {
            if array.site.checked_add(21)? > end
                || !original
                    .instructions
                    .iter()
                    .any(|ins| ins.address == array.site)
            {
                return None;
            }
            let other = linked + (array.site - start);
            let left = finalized_array(symbols, 0, array.site, array.count)?;
            let right = finalized_array(symbols, 1, other, array.count)?;
            if left != array.address
                || string_array(native, left, array.count)?
                    != string_array(reference, right, array.count)?
                || symbols
                    .linked
                    .get(&right)
                    .is_some_and(|&known| known != left)
                || managed
                    .iter()
                    .any(|(&donor, &original)| original == left && donor != right)
                || managed
                    .insert(right, left)
                    .is_some_and(|known| known != left)
            {
                return None;
            }
        }
        let mut sizes = [BTreeMap::new(), BTreeMap::new()];
        for ins in original.instructions {
            for operand in ins
                .refs
                .iter()
                .filter(|r| r.literal && !r.relative && r.size == 4)
            {
                let site = ins.address + operand.offset as u32;
                let donor_site = linked + (site - start);
                if !native.relocated(site) || !reference.relocated(donor_site) {
                    continue;
                }
                let Some((target, data)) = native
                    .u32(site)
                    .and_then(|target| self.atoms.get(&target).map(|data| (target, data)))
                else {
                    continue;
                };
                let other = reference.u32(donor_site)?;
                if operand.width > data.len() || !code_atom(reference, other, data) {
                    continue;
                }
                for (sizes, address) in sizes.iter_mut().zip([target, other]) {
                    if sizes
                        .insert(address, data.len())
                        .is_some_and(|size| size != data.len())
                    {
                        return None;
                    }
                }
            }
        }
        if sizes[0].is_empty() && managed.is_empty() {
            return None;
        }
        let previous = std::array::from_fn::<_, 2, _>(|index| {
            sizes[index]
                .iter()
                .map(|(&address, &size)| {
                    (
                        address,
                        symbols.states[index].constants.insert(address, size),
                    )
                })
                .collect::<Vec<_>>()
        });
        let mut new_names = BTreeSet::new();
        let mut new_links = Vec::new();
        for (right, left) in managed {
            if let std::collections::btree_map::Entry::Vacant(entry) =
                symbols.evidence.names.entry(left)
            {
                entry.insert(format!("stock-managed-array:{left:#x}"));
                new_names.insert(left);
            }
            if let std::collections::btree_map::Entry::Vacant(entry) = symbols.linked.entry(right) {
                entry.insert(left);
                new_links.push(right);
            }
        }
        let exact = full_body(symbols, decoder, (start, end), (linked, limit), bridges);
        for address in new_names {
            symbols.evidence.names.remove(&address);
        }
        for address in new_links {
            symbols.linked.remove(&address);
        }
        for (state, previous) in symbols.states.iter_mut().zip(previous) {
            for (address, size) in previous {
                if let Some(width) = size {
                    state.constants.insert(address, width);
                } else {
                    state.constants.remove(&address);
                }
            }
        }
        exact
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::{
        dccmap::{Contribution, Symbol},
        image::Section,
    };
    use serde_json::json;

    #[test]
    fn stock_atom_requires_full_bytes_and_an_actual_paired_relocation() -> Result<()> {
        let image = |base: u32, atom: &[u8], relocated: bool| {
            let mut raw = vec![0xb8];
            raw.extend_from_slice(&(base + 8).to_le_bytes());
            raw.extend_from_slice(&[0xc3, 0x90, 0x90]);
            raw.extend_from_slice(atom);
            Image::fixture(base, raw, if relocated { vec![base + 1] } else { vec![] })
        };
        let native = image(0x1000, b"abc\0", true);
        let reference = image(0x2000, b"abc\0", true);
        let partial = image(0x2000, b"abc", true);
        let wrong = image(0x2000, b"abd\0", true);
        let unrelocated = image(0x2000, b"abc\0", false);
        let mut symbols = Symbols::fixture(&native, &reference);
        let catalog = json!({
            "stock_literals": [{"address": "0x1008", "bytes": "61626300"}]
        });
        let literals = Literals::read(&serde_json::from_value(catalog)?, &native)?;
        let decoder = Decoder::new()?;
        let prove = |symbols: &mut Symbols| {
            literals.prove(symbols, &decoder, (0x1000, 0x1006), (0x2000, 0x2008), &[])
        };
        assert_eq!(prove(&mut symbols), Some(6));
        assert!(symbols.states.iter().all(|s| s.constants.is_empty()));
        for donor in [&partial, &wrong, &unrelocated] {
            symbols.images[1] = donor;
            assert_eq!(prove(&mut symbols), None);
        }
        Ok(())
    }

    #[test]
    fn scoped_table_requires_its_complete_data_contribution_and_payload() -> Result<()> {
        let native = Image::fixture(0x1000, vec![1, 2, 3, 4, 1, 2], vec![]);
        let reference = Image::fixture(0x2000, vec![1, 2, 3, 4, 1, 2, 3, 5, 1, 2, 3, 4], vec![]);
        let mut symbols = Symbols::fixture(&native, &reference);
        let mut map = MapFile {
            symbols: [0x2000, 0x2004, 0x2008]
                .into_iter()
                .map(|address| Symbol {
                    address,
                    name: "Probe.Table".into(),
                    section: 2,
                })
                .collect(),
            contributions: Vec::new(),
            storage: vec![Contribution {
                address: 0x2000,
                end: 0x200a,
                unit: "Probe".into(),
                class: "DATA".into(),
                section: ".data".into(),
            }],
        };
        let mut catalog = json!({
            "stock_scoped_constants": [{
                "address":"0x1000", "size":4, "stock_symbol":"Probe.Table"
            }]
        });
        Literals::read(&serde_json::from_value(catalog.clone())?, &native)?
            .bind_tables(&mut symbols, &map);
        assert_eq!(symbols.states[0].constants, BTreeMap::from([(0x1000, 4)]));
        assert_eq!(symbols.states[1].constants, BTreeMap::from([(0x2000, 4)]));

        catalog["stock_scoped_constants"]
            .as_array_mut()
            .unwrap()
            .push(json!({"address":"0x1004", "size":2, "stock_symbol":"Probe.Table"}));
        let literals = Literals::read(&serde_json::from_value(catalog.clone())?, &native)?;
        symbols.states[1].constants.clear();
        literals.bind_tables(&mut symbols, &map);
        assert_eq!(
            symbols.states[1].constants,
            BTreeMap::from([(0x2000, 4), (0x2004, 2), (0x2008, 2)])
        );

        map.symbols[1].address = 0x2006;
        symbols.states[1].constants.clear();
        literals.bind_tables(&mut symbols, &map);
        assert!(!symbols.states[1].constants.contains_key(&0x2000));
        Ok(())
    }

    #[test]
    fn managed_array_requires_typed_finalize_call_and_every_string() -> Result<()> {
        let image = |base: u32, second_string, count, second_relocated, kind, call| {
            let mut code = vec![0u8; 0x68];
            code[..22].copy_from_slice(&[
                0xb8, 0, 0, 0, 0, 0xb9, count, 0, 0, 0, 0x8b, 0x15, 0, 0, 0, 0, 0xe8, call, 0, 0,
                0, 0xc3,
            ]);
            code[0x28] = 0xc3;
            code[0x34..0x3c].copy_from_slice(&[kind, 6, b'S', b't', b'r', b'i', b'n', b'g']);
            code[0x40..0x4b].copy_from_slice(&[255, 255, 255, 255, 2, 0, 0, 0, b'a', b'b', 0]);
            code[0x50..0x5b].copy_from_slice(&[
                255,
                255,
                255,
                255,
                2,
                0,
                0,
                0,
                b'c',
                second_string,
                0,
            ]);
            let pointers = [
                (1, 0x60),
                (12, 0x30),
                (0x30, 0x34),
                (0x60, 0x48),
                (0x64, 0x58),
            ];
            for (site, value) in pointers {
                code[site..site + 4].copy_from_slice(&(base + value).to_le_bytes());
            }
            let relocations = pointers
                .into_iter()
                .filter(|&(site, _)| site != 0x64 || second_relocated)
                .map(|(site, _)| base + site as u32)
                .collect();
            let mut image = Image::fixture(base, code, relocations);
            image.sections[0].virtual_size = 0x60;
            image.sections[0].raw_size = 0x60;
            image.sections.push(Section {
                address: base + 0x60,
                virtual_size: 8,
                offset: 0x60,
                raw_size: 8,
                flags: 0xc0000000,
            });
            image
        };
        let native = image(0x1000, b'd', 2, true, 10, 0x13);
        let stock = image(0x2000, b'd', 2, true, 10, 0x13);
        let mut symbols = Symbols {
            linked: [(0x2028, 0x1028)].into(),
            ..Symbols::fixture(&native, &stock)
        };
        symbols
            .evidence
            .names
            .insert(0x1028, "System.@FinalizeArray".into());
        let catalog = json!({
            "stock_managed_string_arrays": [{
                "routine": "0x1000", "site": "0x1000", "address": "0x1060", "count": 2
            }]
        });
        let decoder = Decoder::new()?;
        let literals = Literals::read(&serde_json::from_value(catalog)?, &native)?;
        let prove = |symbols: &mut Symbols| {
            literals.prove(symbols, &decoder, (0x1000, 0x1016), (0x2000, 0x2016), &[])
        };
        assert_eq!(prove(&mut symbols), Some(22));
        assert!(!symbols.evidence.names.contains_key(&0x1060));
        assert!(!symbols.linked.contains_key(&0x2060));
        for donor in [
            image(0x2000, b'x', 2, true, 10, 0x13),
            image(0x2000, b'd', 1, true, 10, 0x13),
            image(0x2000, b'd', 2, false, 10, 0x13),
            image(0x2000, b'd', 2, true, 12, 0x13),
            image(0x2000, b'd', 2, true, 10, 0x14),
        ]
        .iter()
        {
            symbols.images[1] = donor;
            assert_eq!(prove(&mut symbols), None);
        }
        Ok(())
    }
}
