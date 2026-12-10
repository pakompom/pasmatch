//! Physical evidence that a source declaration or a virtual slot raises instead.
use super::symbols::{Symbols, key};
use crate::native::{dccmap::MapFile, image::Image, x86::Decoder};
use crate::util::{array, string};
use anyhow::Result;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

/// Require the emitted declaration, its diagnostic address and a linked transfer
/// to the helper. The same native address can also have a genuine RTL overload.
pub(super) fn raising_stubs(
    image: &Image,
    map: &MapFile,
    declarations: &BTreeMap<u32, String>,
    decoder: &Decoder,
) -> Result<BTreeMap<u32, u32>> {
    let mut stubs = BTreeMap::new();
    if declarations.is_empty() {
        return Ok(stubs);
    }
    let code: Vec<_> = map.symbols.iter().filter(|s| s.section == 1).collect();
    let helpers = code
        .iter()
        .filter(|s| {
            s.name
                .rsplit('.')
                .next()
                .is_some_and(|n| n.eq_ignore_ascii_case("MissingImplementation"))
        })
        .map(|s| s.address)
        .collect::<BTreeSet<_>>();
    if helpers.is_empty() {
        return Ok(stubs);
    }
    let mut by_name = BTreeMap::<String, BTreeSet<u32>>::new();
    for (native, name) in declarations {
        by_name.entry(key(name)).or_default().insert(*native);
    }
    for symbol in &code {
        let Some((_, name)) = symbol.name.split_once('.') else {
            continue;
        };
        let Some(addresses) = by_name.get(&key(name)) else {
            continue;
        };
        let next = code.partition_point(|s| s.address <= symbol.address);
        let end = code
            .get(next)
            .map_or(image.section_end(symbol.address)?, |s| s.address);
        let mut argument = None;
        for ins in decoder.decode_prefix(
            symbol.address,
            image.read(symbol.address, (end - symbol.address) as usize),
        )? {
            if let [0xb8, a, b, c, d] = ins.bytes.as_slice() {
                argument = Some(u32::from_le_bytes([*a, *b, *c, *d]));
            }
            if let [0xe8 | 0xe9, a, b, c, d] = ins.bytes.as_slice() {
                let target = ins
                    .end()
                    .wrapping_add_signed(i32::from_le_bytes([*a, *b, *c, *d]));
                if helpers.contains(&target)
                    && let Some(native) = argument.filter(|a| addresses.contains(a))
                {
                    stubs.insert(symbol.address, native);
                }
                argument = None;
            }
            if ins.ret {
                break;
            }
        }
    }
    Ok(stubs)
}

#[derive(Debug, Serialize, Deserialize)]
pub(super) struct AbstractSlot {
    pub class: String,
    pub offset: i32,
    pub native_method: u32,
    pub linked_slot: u32,
}

fn abstract_method(image: &Image, address: u32, handler: u32) -> bool {
    if address == handler {
        return true;
    }
    // DCC can give an abstract method its own jump to the common handler.
    match image.read(address, 5) {
        [0xe9, a, b, c, d] => {
            address
                .wrapping_add(5)
                .wrapping_add_signed(i32::from_le_bytes([*a, *b, *c, *d]))
                == handler
        }
        [0xeb, offset, ..] => {
            address
                .wrapping_add(2)
                .wrapping_add_signed(i32::from(*offset as i8))
                == handler
        }
        _ => false,
    }
}

pub(super) fn abstract_slots(
    symbols: &Symbols<'_>,
    map: &MapFile,
    snapshot: &Value,
) -> Vec<AbstractSlot> {
    let [native, rebuilt] = symbols.images;
    let handlers = map
        .symbols
        .iter()
        .filter(|s| s.section == 1 && s.name.eq_ignore_ascii_case("System.@AbstractError"))
        .collect::<Vec<_>>();
    let [handler] = handlers.as_slice() else {
        return Vec::new();
    };
    let Some(&original_handler) = symbols.linked.get(&handler.address) else {
        return Vec::new();
    };
    let mut slots = Vec::new();
    let classes: BTreeMap<_, _> = array(snapshot, "classes")
        .iter()
        .filter_map(|c| Some((u32::try_from(c["vmt"].as_u64()?).ok()?, c)))
        .collect();
    for class in rebuilt.classes().into_values() {
        let Some(original) = symbols.linked.get(&class.vmt).and_then(|a| classes.get(a)) else {
            continue;
        };
        if !class.name.eq_ignore_ascii_case(string(original, "name")) {
            continue;
        }
        // The first class metadata record following the VMT bounds the slots.
        let end = [72, 68, 64, 60, 56, 52, 48, 44]
            .into_iter()
            .filter_map(|offset| rebuilt.u32(class.vmt.checked_sub(offset)?))
            .filter(|target| *target >= class.vmt)
            .min()
            .unwrap_or(class.vmt);
        for entry in array(original, "runtime_methods")
            .iter()
            .chain(array(original, "virtual_methods"))
        {
            let (Some(offset), Some(target), Some(vmt)) = (
                entry["offset"].as_i64().and_then(|i| i32::try_from(i).ok()),
                entry["address"]
                    .as_u64()
                    .and_then(|i| u32::try_from(i).ok()),
                original["vmt"].as_u64().and_then(|i| u32::try_from(i).ok()),
            ) else {
                continue;
            };
            let (Some(cell), Some(native_cell)) = (
                class.vmt.checked_add_signed(offset),
                vmt.checked_add_signed(offset),
            ) else {
                continue;
            };
            if cell >= end
                || !rebuilt.absolute_pointer(cell)
                || native.u32(native_cell) != Some(target)
                || !native.absolute_pointer(native_cell)
                || rebuilt.u32(cell) != Some(handler.address)
                || abstract_method(native, target, original_handler)
            {
                continue;
            }
            slots.push(AbstractSlot {
                class: class.name.clone(),
                offset,
                native_method: target,
                linked_slot: cell,
            });
        }
    }
    slots
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{matching, native::dccmap::Symbol};
    use serde_json::json;

    fn map(entries: &[(u32, &str)]) -> MapFile {
        MapFile {
            symbols: entries
                .iter()
                .map(|&(address, name)| Symbol {
                    section: 1,
                    address,
                    name: name.into(),
                })
                .collect(),
            contributions: vec![],
            storage: vec![],
        }
    }

    fn symbols<'a>(
        native: &'a Image,
        rebuilt: &'a Image,
        linked: BTreeMap<u32, u32>,
    ) -> Symbols<'a> {
        Symbols {
            linked,
            ..Symbols::fixture(native, rebuilt)
        }
    }

    #[test]
    fn caller_credit_follows_the_physical_callee_with_a_real_and_a_raising_copy() -> Result<()> {
        let decoder = Decoder::new()?;
        let mut target = vec![0xc3; 64];
        target[..5].copy_from_slice(&[0xe8, 11, 0, 0, 0]);
        let original = Image::fixture(0x1000, target.clone(), vec![]);
        let map = map(&[
            (0x2000, "Game.Caller"),
            (0x2010, "RTL.Convert"),
            (0x2020, "Bindings.Convert"),
            (0x2030, "RangersSupport.MissingImplementation"),
        ]);
        target[32..43].copy_from_slice(&[0xb8, 0x10, 0x10, 0, 0, 0xe8, 6, 0, 0, 0, 0xc3]);
        for (callee_offset, matches) in [(16, true), (32, false)] {
            target[1] = callee_offset - 5;
            let rebuilt = Image::fixture(0x2000, target.clone(), vec![]);
            let stubs = raising_stubs(
                &rebuilt,
                &map,
                &[(0x1010, "Convert".into())].into(),
                &decoder,
            )?;
            assert_eq!(stubs, [(0x2020, 0x1010)].into());
            let mut symbols = symbols(
                &original,
                &rebuilt,
                [(0x2010, 0x1010), (0x2020, 0x1010)].into(),
            );
            symbols.states[1].raising_stubs = stubs;
            symbols.evidence.names.insert(0x1010, "RTL.Convert".into());
            let left =
                matching::function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, false)?;
            let right =
                matching::function(1, 0x2000, &[(0x2000, 0x2006)], &symbols, &decoder, false)?;
            assert_eq!(matching::compare("Caller", &left, &right).exact, matches);
            let exact = matching::ExactBody::from_function(&left).unwrap();
            assert_eq!(
                exact
                    .compare("Caller", 0x1000, 0x2000, 0x2006, &symbols)
                    .is_some(),
                matches
            );
        }
        Ok(())
    }

    #[test]
    fn concrete_and_originally_abstract_slots_are_distinguished_in_the_paired_class() {
        let image = |base: u32, native: bool| {
            let mut data = vec![0; 0x250];
            for (offset, value) in [
                (0xb4, base + 0x100),
                (0xd4, base + 0x108),
                (0xd8, 12),
                (0x100, base + if native { 0x210 } else { 0x200 }),
                (0x104, base + if native { 0x220 } else { 0x200 }),
            ] {
                data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
            }
            data[0x108..0x10f].copy_from_slice(b"\x06TShape");
            data[0x210] = 0xc3;
            data[0x220..0x225].copy_from_slice(&[0xe9, 0xdb, 0xff, 0xff, 0xff]);
            Image::fixture(
                base,
                data,
                vec![base + 0xb4, base + 0xd4, base + 0x100, base + 0x104],
            )
        };
        let native = image(0x1000, true);
        let rebuilt = image(0x2000, false);
        let symbols = symbols(
            &native,
            &rebuilt,
            [(0x2100, 0x1100), (0x2200, 0x1200)].into(),
        );
        let map = map(&[(0x2200, "System.@AbstractError")]);
        let snapshot = json!({"classes":[{"vmt":0x1100, "name":"TShape", "virtual_methods":[
            {"offset":0,"address":0x1210},{"offset":4,"address":0x1220}, {"offset":8,"address":0x1210}]}]});
        let slots = abstract_slots(&symbols, &map, &snapshot);
        assert_eq!(slots.len(), 1);
        assert_eq!(
            (slots[0].linked_slot, slots[0].native_method),
            (0x2100, 0x1210)
        );
    }
}
