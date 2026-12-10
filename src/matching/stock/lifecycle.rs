//! Bind Delphi's private unit reference counts from linked startup records.

use super::{address_value, array, string};
use crate::{
    matching::{symbols::Symbols, unit_entries},
    native::{
        dccmap::{MapFile, Symbol},
        image::Image,
        x86::{Decoder, Instruction},
    },
};
use anyhow::Result;
use serde_json::Value;
use std::collections::BTreeMap;

type EntryPair = (u32, u32);

pub(super) fn counter_operand(image: &Image, ins: &Instruction) -> Option<(bool, u32)> {
    let increment = match ins.bytes.as_slice() {
        [0xff, 0x05, _, _, _, _] | [0x83, 0x05, _, _, _, _, 1] => true,
        [0xff, 0x0d, _, _, _, _] | [0x83, 0x2d, _, _, _, _, 1] => false,
        _ => return None,
    };
    let operand = ins.address.checked_add(2)?;
    if !image.relocated(operand) {
        return None;
    }
    Some((increment, image.u32(operand)?))
}

pub(super) fn uninitialized(image: &Image, address: u32, end: u32) -> bool {
    image.section(address).is_some_and(|section| {
        section.flags & 0xa0000000 == 0x80000000
            && address - section.address >= section.raw_size
            && end - section.address <= section.virtual_size
            && image.read(address, (end - address) as usize).is_empty()
    })
}

fn writable_counter(
    image: &Image,
    decoder: &Decoder,
    address: u32,
    initialization: bool,
) -> Option<u32> {
    let instructions = decoder
        .decode_prefix(address, image.read(address, 64))
        .ok()?;
    let (index, instruction) = instructions
        .iter()
        .enumerate()
        .take_while(|(_, ins)| !ins.call && !ins.jump && !ins.ret)
        .find(|(_, ins)| counter_operand(image, ins).is_some())?;
    let (increment, counter) = counter_operand(image, instruction)?;
    if increment == initialization || !uninitialized(image, counter, counter.checked_add(4)?) {
        return None;
    }
    let next = instructions.get(index + 1)?;
    if matches!(next.mnemonic.as_str(), "jne" | "je")
        || initialization && (next.ret || next.mnemonic == "jae")
    {
        return Some(counter);
    }
    // DCC32 can retain a frame around an otherwise empty initializer.
    if initialization
        && index == 2
        && instructions[0].bytes == [0x55]
        && instructions[1].bytes == [0x8b, 0xec]
        && next.bytes == [0x5d]
        && instructions
            .get(index + 2)
            .is_some_and(|ins| ins.bytes == [0xc3])
    {
        return Some(counter);
    }
    // An empty protected entry can restore the exception frame immediately.
    let restores_frame = instructions.get(index + 1..index + 6).is_some_and(|tail| {
        tail.iter().map(|ins| ins.bytes.as_slice()).eq([
            &[0x33, 0xc0][..],
            &[0x5a],
            &[0x59],
            &[0x59],
            &[0x64, 0x89, 0x10],
        ])
    });
    if !restores_frame {
        return None;
    }
    let [zero, frame, handler, read, write] = instructions.get(index.checked_sub(5)?..index)?
    else {
        return None;
    };
    let handler_operand = handler.address.checked_add(1)?;
    let handler_address = image.u32(handler_operand)?;
    let probe_end = address.checked_add(64)?;
    if zero.bytes != [0x33, 0xc0]
        || frame.bytes != [0x55]
        || !matches!(handler.bytes.as_slice(), [0x68, _, _, _, _])
        || !image.relocated(handler_operand)
        || !(next.address..probe_end).contains(&handler_address)
        || read.bytes != [0x64, 0xff, 0x30]
        || write.bytes != [0x64, 0x89, 0x20]
    {
        return None;
    }
    Some(counter)
}

fn table(image: &Image, descriptor: u32) -> Option<Vec<EntryPair>> {
    let pointer = descriptor.checked_add(4)?;
    if !image.relocated(pointer) {
        return None;
    }
    let count = image.u32(descriptor)?;
    let start = image.u32(pointer)?;
    if !(1..=4096).contains(&count) {
        return None;
    }
    image.read_exact(start, (count * 8) as usize).ok()?;
    let entry = |site| {
        let address = image.u32(site)?;
        if address == 0 {
            return (!image.relocated(site)).then_some(0);
        }
        (image.relocated(site)
            && image
                .section(address)
                .is_some_and(|s| s.flags & 0x20000000 != 0))
        .then_some(address)
    };
    (0..count)
        .map(|index| {
            let site = start.checked_add(index * 8)?;
            Some((entry(site)?, entry(site.checked_add(4)?)?))
        })
        .collect()
}

pub(super) fn native_units(
    image: &Image,
    decoder: &Decoder,
    catalog: &crate::project::library::Library,
    startup: &Value,
) -> BTreeMap<String, EntryPair> {
    let helpers = catalog
        .routines(true)
        .filter(|row| row.symbol.eq_ignore_ascii_case("SysInit.@InitExe"))
        .map(|row| Symbol {
            address: row.address,
            name: row.symbol.clone(),
            section: 1,
        })
        .collect::<Vec<_>>();
    let Some(pairs) = unit_entries::startup_table(image, &helpers, decoder)
        .ok()
        .filter(|table| Some(table.address) == address_value(startup, "address").ok())
        .and_then(|entry| table(image, entry.address))
    else {
        return BTreeMap::new();
    };
    if startup["count"].as_u64() != Some(pairs.len() as u64) {
        return BTreeMap::new();
    }
    array(startup, "entries")
        .iter()
        .filter_map(|row| {
            let pair = (
                address_value(row, "init").ok()?,
                address_value(row, "fini").ok()?,
            );
            let index = usize::try_from(row["index"].as_u64()?).ok()?;
            (pair.0 != 0 && pair.1 != 0 && pairs.get(index) == Some(&pair))
                .then(|| (string(row, "unit").to_ascii_lowercase(), pair))
        })
        .collect()
}

fn linked_table(image: &Image, map: &MapFile, decoder: &Decoder) -> Option<Vec<EntryPair>> {
    let descriptor = if image.dll {
        let mut getters = map
            .symbols
            .iter()
            .filter(|s| s.section == 1 && s.name.ends_with(".@GetPackageInfoTable"));
        let site = getters.next()?.address;
        if getters.next().is_some()
            || !matches!(image.read(site, 6), [0xb8, _, _, _, _, 0xc3])
            || !image.relocated(site.checked_add(1)?)
        {
            return None;
        }
        image.u32(site + 1)?
    } else {
        unit_entries::startup_table(image, &map.symbols, decoder)
            .ok()?
            .address
    };
    table(image, descriptor)
}

pub(super) fn bind(
    symbols: &mut Symbols,
    map: &MapFile,
    decoder: &Decoder,
    native_units: &BTreeMap<String, EntryPair>,
    initializer_descriptors: bool,
) -> Result<()> {
    if native_units.is_empty() {
        return Ok(());
    }
    let [native, rebuilt] = symbols.images;
    let Some(pairs) = linked_table(rebuilt, map, decoder) else {
        return Ok(());
    };
    for (init, fini) in pairs {
        let Some(unit) = map.unit_at(fini).filter(|u| map.unit_at(init) == Some(*u)) else {
            continue;
        };
        let Some(&(native_init, native_fini)) = native_units.get(&unit.to_ascii_lowercase()) else {
            continue;
        };
        if !map.symbols.iter().any(|s| {
            s.section == 1
                && s.address == fini
                && s.name.eq_ignore_ascii_case(&format!("{unit}.Finalization"))
        }) || symbols
            .linked
            .get(&fini)
            .is_some_and(|&ea| ea != native_fini)
            || symbols
                .linked
                .get(&init)
                .is_some_and(|&ea| ea != native_init)
        {
            continue;
        }
        if initializer_descriptors && symbols.linked.get(&init) == Some(&native_init) {
            let entry = unit_entries::Entry {
                address: native_init,
                unit: unit.to_owned(),
                section: "initialization".into(),
                source: Default::default(),
                linked_unit: None,
            };
            unit_entries::bind_initializers(&entry, init, symbols, decoder)?;
        }
        let counter = |image, init, fini| {
            let initialization = writable_counter(image, decoder, init, true)?;
            let finalization = writable_counter(image, decoder, fini, false)?;
            (initialization == finalization).then_some(initialization)
        };
        let (Some(left), Some(right)) = (
            counter(native, native_init, native_fini),
            counter(rebuilt, init, fini),
        ) else {
            continue;
        };
        if symbols.evidence.names.contains_key(&left)
            || symbols.linked.contains_key(&right)
            || !map.storage.iter().any(|s| {
                s.class == "BSS"
                    && s.unit.eq_ignore_ascii_case(unit)
                    && s.address <= right
                    && right.checked_add(4).is_some_and(|end| end <= s.end)
            })
        {
            continue;
        }
        symbols
            .evidence
            .names
            .insert(left, format!("{unit}.UnitReferenceCount"));
        symbols.linked.insert(right, left);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::image::Section;

    #[test]
    fn framed_empty_initializer_requires_the_matching_epilogue() -> Result<()> {
        let base = 0x1000;
        let counter = 0x2000;
        let decoder = Decoder::new()?;
        for (pop, expected) in [(0x5d, Some(counter)), (0x5b, None)] {
            let bytes = vec![0x55, 0x8b, 0xec, 0x83, 0x2d, 0, 0x20, 0, 0, 1, pop, 0xc3];
            let mut image = Image::fixture(base, bytes, vec![base + 5]);
            image.sections.push(Section {
                address: counter,
                virtual_size: 4,
                offset: 0,
                raw_size: 0,
                flags: 0xc0000000,
            });
            assert_eq!(writable_counter(&image, &decoder, base, true), expected);
        }
        Ok(())
    }

    #[test]
    fn empty_protected_unit_entries_require_the_exception_frame() -> Result<()> {
        let base = 0x1000;
        let counter = 0x2000;
        let initializer = vec![
            0x55, 0x8b, 0xec, 0x33, 0xc0, 0x55, 0x68, 0x22, 0x10, 0, 0, 0x64, 0xff, 0x30, 0x64,
            0x89, 0x20, 0x83, 0x2d, 0, 0x20, 0, 0, 1, 0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89,
            0x10, 0xeb, 0x01, 0xc3,
        ];
        let mut finalizer = initializer.clone();
        finalizer[18] = 0x05; // add [counter], 1
        let decoder = Decoder::new()?;
        for (bytes, init) in [(initializer, true), (finalizer, false)] {
            let mut image = Image::fixture(base, bytes, vec![base + 7, base + 19]);
            image.sections.push(Section {
                address: counter,
                virtual_size: 4,
                offset: 0,
                raw_size: 0,
                flags: 0xc0000000,
            });
            assert_eq!(
                writable_counter(&image, &decoder, base, init),
                Some(counter)
            );
            image.relocations.remove(0);
            assert_eq!(writable_counter(&image, &decoder, base, init), None);
        }
        Ok(())
    }

    #[test]
    fn unit_counter_requires_relocation_and_writable_uninitialized_storage() -> anyhow::Result<()> {
        let base = 0x1000;
        let counter = 0x2000u32;
        let mut bytes = vec![0x83, 0x2d];
        bytes.extend_from_slice(&counter.to_le_bytes());
        bytes.extend_from_slice(&[1, 0xc3, 0xff, 0x05]);
        bytes.extend_from_slice(&counter.to_le_bytes());
        bytes.extend_from_slice(&[0x75, 0, 0xc3]);
        let mut image = Image::fixture(base, bytes, vec![base + 2, base + 10]);
        image.sections.push(Section {
            address: counter,
            virtual_size: 4,
            offset: 0,
            raw_size: 0,
            flags: 0xc0000000,
        });
        let decoder = Decoder::new()?;
        assert_eq!(
            writable_counter(&image, &decoder, base, true),
            Some(counter)
        );
        assert_eq!(
            writable_counter(&image, &decoder, base + 8, false),
            Some(counter)
        );
        assert_eq!(writable_counter(&image, &decoder, base, false), None);
        image.relocations.remove(0);
        assert_eq!(writable_counter(&image, &decoder, base, true), None);
        image.sections[1].flags = 0x40000000;
        assert_eq!(writable_counter(&image, &decoder, base + 8, false), None);
        Ok(())
    }
}
