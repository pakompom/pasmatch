//! Match private Delphi interface thunks by validated class and COM slots.
use crate::pascal::model::DeclKind;

use super::{Candidate, Symbols, VerifiedBody, chunks, full_body, n, reference_limit, string};
use crate::native::{
    dccmap::{MapFile, Symbol},
    image::Image,
    intervals,
    x86::Decoder,
};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use uuid::Uuid;

pub(super) struct Interface {
    pub unit: String,
    class: String,
    vmt: u32,
    name: String,
    guid: [u8; 16],
    methods: Vec<String>,
}

struct Table {
    dispatch: u32,
    offset: u32,
    methods: Vec<u32>,
}

pub(super) struct VirtualMethod {
    routine: u32,
    vmt: u32,
    slot: u32,
}

fn pointer(image: &Image, address: u32) -> Option<u32> {
    image
        .relocated(address)
        .then(|| image.u32(address))
        .flatten()
}

fn paired_vmt(
    symbols: &Symbols,
    map: &MapFile,
    native: u32,
    unit: &str,
    class: &str,
) -> Option<u32> {
    if !symbols
        .evidence
        .names
        .get(&native)?
        .eq_ignore_ascii_case(&format!("vmt:{class}"))
    {
        return None;
    }
    let mut bindings = symbols.linked.iter().filter_map(|(&linked, &vmt)| {
        (vmt == native
            && linked
                .checked_sub(76)
                .and_then(|header| map.unit_at(header))
                .is_some_and(|owner| owner.eq_ignore_ascii_case(unit)))
        .then_some(linked)
    });
    let linked = bindings.next()?;
    let [left, right] = symbols.images;
    (bindings.next().is_none()
        && left.u32(native.checked_sub(40)?) == right.u32(linked.checked_sub(40)?))
    .then_some(linked)
}

impl VirtualMethod {
    pub(super) fn catalog(catalog: &crate::project::library::Library) -> Result<Vec<Self>> {
        let mut seen = BTreeSet::new();
        catalog
            .stock_vmt_methods
            .iter()
            .map(|row| {
                let routine = row.routine;
                let slot = row.slot;
                ensure!(
                    seen.insert(routine) && slot <= 4092 && slot % 4 == 0,
                    "Invalid stock VMT method at {routine:#x}"
                );
                Ok(Self {
                    routine,
                    vmt: row.vmt,
                    slot,
                })
            })
            .collect()
    }

    pub(super) fn verify(
        &self,
        symbols: &Symbols,
        map: &MapFile,
        code: &[&Symbol],
        decoder: &Decoder,
        candidates: &BTreeMap<u32, Candidate>,
    ) -> Option<(String, VerifiedBody)> {
        let candidate = candidates.get(&self.routine)?;
        let (_, name) = candidate.name.split_once('.')?;
        let (class, _) = name.split_once('.')?;
        let linked_vmt = paired_vmt(symbols, map, self.vmt, &candidate.unit, class)?;
        let [native, reference] = symbols.images;
        if pointer(native, self.vmt.checked_sub(76)?)? != self.vmt
            || pointer(reference, linked_vmt.checked_sub(76)?)? != linked_vmt
            || pointer(native, self.vmt.checked_add(self.slot)?)? != self.routine
        {
            return None;
        }
        let linked = pointer(reference, linked_vmt.checked_add(self.slot)?)?;
        let at = code.partition_point(|s| s.address < linked);
        if !code[at..]
            .iter()
            .take_while(|s| s.address == linked)
            .any(|s| s.name.eq_ignore_ascii_case(&candidate.name))
        {
            return None;
        }
        let limit = reference_limit(code, map, linked, &candidate.unit)?;
        let end = candidate.extent.end;
        full_body(
            symbols,
            decoder,
            (self.routine, end),
            (linked, limit),
            &candidate.extent.handler_bridges,
        )?;
        Some((
            candidate.unit.clone(),
            VerifiedBody {
                address: self.routine,
                end,
                bytes: candidate.extent.bytes,
                name: candidate.name.clone(),
                reference: linked,
                third_party: candidate.third_party,
            },
        ))
    }
}

fn table(image: &Image, vmt: u32, guid: &[u8; 16], count: usize) -> Option<Table> {
    if pointer(image, vmt.checked_sub(76)?)? != vmt {
        return None;
    }
    let size = image.u32(vmt.checked_sub(40)?)?;
    let entries = pointer(image, vmt.checked_sub(72)?)?;
    let length = image.u32(entries)?;
    if !(1..=128).contains(&length) {
        return None;
    }
    let start = entries.checked_add(4)?;
    let mut found = BTreeSet::new();
    for (index, row) in image
        .read_exact(start, (length * 28) as usize)
        .ok()?
        .as_chunks::<28>()
        .0
        .iter()
        .enumerate()
    {
        if row.get(..16) != Some(guid) {
            continue;
        }
        let entry = start.checked_add(index as u32 * 28)?;
        let dispatch = pointer(image, entry.checked_add(16)?)?;
        let offset = image.u32(entry.checked_add(20)?)?;
        let getter = image.u32(entry.checked_add(24)?)?;
        // An interface delegated through a property getter has a different ABI.
        if getter != 0
            || offset < 4
            || offset.checked_add(4)? > size
            || image.has_relocation(entry, 16)
            || image.has_relocation(entry + 20, 8)
        {
            return None;
        }
        found.insert((dispatch, offset));
    }
    // Delphi can publish the same exact slot table under inherited IID aliases.
    let mut entries = found.into_iter();
    let (dispatch, offset) = entries.next()?;
    if entries.next().is_some() {
        return None;
    }
    let methods = (0..count)
        .map(|i| {
            let target = pointer(image, dispatch.checked_add(i as u32 * 4)?)?;
            image
                .section(target)
                .filter(|s| s.flags & 0x20000000 != 0)?;
            Some(target)
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Table {
        dispatch,
        offset,
        methods,
    })
}

fn stack_adjustment(raw: &[u8]) -> Option<(i32, &[u8])> {
    match raw {
        [0x83, 0x44, 0x24, 0x04, delta, tail @ ..] => Some((i32::from(*delta as i8), tail)),
        [0x81, 0x44, 0x24, 0x04, a, b, c, d, tail @ ..] => {
            Some((i32::from_le_bytes([*a, *b, *c, *d]), tail))
        }
        _ => None,
    }
}

fn thunk_adjustment(raw: &[u8]) -> Option<i32> {
    match raw {
        [0x83, 0xc0, delta, ..] => Some(i32::from(*delta as i8)),
        [0x05, a, b, c, d, ..] => Some(i32::from_le_bytes([*a, *b, *c, *d])),
        _ => stack_adjustment(raw).map(|(adjustment, _)| adjustment),
    }
}

fn virtual_tail(
    symbols: &Symbols,
    (native, linked): (u32, u32),
    vmts: [u32; 2],
    raw: &[u8],
) -> Option<u32> {
    // DCC32's stdcall adapter realigns the interface Self parameter on the
    // stack, loads the object's VMT, and tail-transfers through its method slot.
    let (_, tail) = stack_adjustment(raw)?;
    let jump = tail.strip_prefix(&[0x8b, 0x44, 0x24, 0x04, 0x8b, 0x00])?;
    let displacement = match jump {
        [0xff, 0x20] => 0,
        [0xff, 0x60, slot] => i32::from(*slot as i8),
        [0xff, 0xa0, a, b, c, d] => i32::from_le_bytes([*a, *b, *c, *d]),
        _ => return None,
    };
    let [original, rebuilt] = symbols.images;
    if displacement % 4 != 0
        || rebuilt.read(linked, raw.len()) != raw
        || original.has_relocation(native, raw.len())
        || rebuilt.has_relocation(linked, raw.len())
    {
        return None;
    }
    let target = |image: &Image, vmt: u32| {
        let method = pointer(image, vmt.checked_add_signed(displacement)?)?;
        image
            .section(method)
            .filter(|s| s.flags & 0x20000000 != 0)?;
        Some(method)
    };
    let left = target(original, vmts[0])?;
    let right = target(rebuilt, vmts[1])?;
    (symbols.evidence.canonical(left) == symbols.evidence.canonical(*symbols.linked.get(&right)?))
        .then_some(jump.len() as u32)
}

impl Interface {
    pub(super) fn catalog(catalog: &crate::project::library::Library) -> Result<Vec<Self>> {
        catalog
            .stock_interfaces
            .iter()
            .map(|row| {
                let guid = Uuid::parse_str(&row.guid)?.to_bytes_le();
                let methods = row.methods.clone();
                ensure!(
                    (3..=256).contains(&methods.len()) && methods.iter().all(|m| !m.is_empty()),
                    "Invalid stock interface slot list"
                );
                Ok(Self {
                    unit: row.unit.clone(),
                    class: row.class.clone(),
                    vmt: row.vmt,
                    name: row.interface.clone(),
                    guid,
                    methods,
                })
            })
            .collect()
    }

    pub(super) fn verify(
        &self,
        symbols: &Symbols,
        map: &MapFile,
        code: &[&Symbol],
        decoder: &Decoder,
        functions: &BTreeMap<u32, &Value>,
    ) -> Option<Vec<VerifiedBody>> {
        let [native, reference] = symbols.images;
        let linked_vmt = paired_vmt(symbols, map, self.vmt, &self.unit, &self.class)?;
        let left = table(native, self.vmt, &self.guid, self.methods.len())?;
        let right = table(reference, linked_vmt, &self.guid, self.methods.len())?;
        if left.offset != right.offset {
            return None;
        }

        Some(
            left.methods
                .iter()
                .zip(&right.methods)
                .zip(&self.methods)
                .filter_map(|((&address, &linked), name)| {
                    let indexed = functions.get(&address)?;
                    let category = string(indexed, "category");
                    if !matches!(category, "stdlib" | "third_party")
                        || !string(indexed, "unit").eq_ignore_ascii_case(&self.unit)
                    {
                        return None;
                    }
                    let ranges = intervals::merge(chunks(indexed).collect()).ok()?;
                    let &[(start, end)] = ranges.as_slice() else {
                        return None;
                    };
                    let length = end
                        .checked_sub(start)
                        .filter(|&size| size == n(indexed, "size"))?;
                    let bound = linked.checked_add(length)?;
                    if address != start
                        || bound > reference_limit(code, map, linked, &self.unit)?
                        || right
                            .methods
                            .iter()
                            .any(|&other| linked < other && other < bound)
                    {
                        return None;
                    }
                    let raw = native.read_exact(address, length as usize).ok()?;
                    let adjustment = i32::try_from(left.offset).ok()?.checked_neg()?;
                    if thunk_adjustment(raw) != Some(adjustment) {
                        return None;
                    }
                    let last = decoder.decode(address, raw).ok()?.pop()?;
                    let exact = if last.ret
                        || last
                            .bytes
                            .first()
                            .is_some_and(|op| matches!(op, 0xe9 | 0xeb))
                    {
                        full_body(symbols, decoder, (address, end), (linked, bound), &[]).is_some()
                    } else {
                        virtual_tail(symbols, (address, linked), [self.vmt, linked_vmt], raw)
                            .is_some()
                    };
                    exact.then(|| VerifiedBody {
                        address,
                        end,
                        name: format!("{}.{}.{}.{}", self.unit, self.class, self.name, name),
                        bytes: length as usize,
                        reference: linked,
                        third_party: category == "third_party",
                    })
                })
                .collect(),
        )
    }
}

/// An application adapter belongs to a declared class/interface pair. Its
/// private code address comes from that pair's dispatch table in each image.
#[derive(Clone)]
pub(in crate::matching) struct SourceSlot {
    class: String,
    vmt: u32,
    guid: [u8; 16],
    index: usize,
    count: usize,
    offset: u32,
}

fn method_names(project: &crate::project::Project, interface: &str) -> Option<Vec<String>> {
    let mut current = interface;
    let mut names = Vec::new();
    let mut seen = BTreeSet::new();
    loop {
        let key = current.to_ascii_lowercase();
        if !seen.insert(key.clone()) {
            return None;
        }
        let declaration = project.compiler.types.get(&key)?;
        if declaration.kind != DeclKind::Interface || declaration.data.opaque {
            return None;
        }
        for method in declaration.data.methods.iter().rev() {
            names.push(method.pascal_method_name()?.to_owned());
        }
        match declaration.data.parent.as_deref() {
            Some(parent) => current = parent,
            None if key == "iinterface" || key == "iunknown" => break,
            None => current = "IInterface",
        }
    }
    names.reverse();
    Some(names)
}

pub(in crate::matching) fn source_selections(
    project: &crate::project::Project,
) -> Result<Vec<crate::matching::session::Selection>> {
    let classes: Vec<_> = project
        .compiler
        .types
        .values()
        .filter(|d| d.kind == DeclKind::Class && !d.data.interfaces.as_slice().is_empty())
        .collect();
    if classes.is_empty() {
        return Ok(Vec::new());
    }
    let image = Image::open(&project.path("binary")?)?;
    let vmts = image.classes();
    let inventory =
        crate::native::index::NativeIndex::read(&project.root, &project.path("cache")?)?;
    let mut selections = BTreeMap::new();
    for class in classes {
        let mut found = vmts.values().filter(|v| {
            v.name.eq_ignore_ascii_case(&class.name)
                && class.meta.size.and_then(|value| u64::try_from(value).ok())
                    == Some(u64::from(v.size))
        });
        let Some(vmt) = found.next().filter(|_| found.next().is_none()) else {
            continue;
        };
        let unit = crate::matching::symbols::unit(&class.source);
        let source = project
            .root
            .join(class.source.rsplit_once(':').context("class source")?.0);
        for name in &class.data.interfaces {
            let Some(interface) = project.compiler.types.get(&name.to_lowercase()) else {
                continue;
            };
            let Some(methods) = method_names(project, name) else {
                continue;
            };
            let guid = match interface.data.guid_value.as_deref() {
                Some(id) => Uuid::parse_str(id)?.to_bytes_le(),
                None => [0; 16],
            };
            let Some(table) = table(&image, vmt.vmt, &guid, methods.len()) else {
                continue;
            };
            for (index, (&address, method)) in table.methods.iter().zip(&methods).enumerate() {
                if !inventory.ranges.contains_key(&address)
                    || thunk_adjustment(image.read(address, 8))
                        != i32::try_from(table.offset).ok().and_then(i32::checked_neg)
                {
                    continue;
                }
                let name = format!("{unit}.{}.{}.{method}", class.name, interface.name);
                selections
                    .entry(address)
                    .or_insert_with(|| crate::matching::session::Selection {
                        address,
                        linked_name: name.clone(),
                        name,
                        unit: unit.clone(),
                        source: source.clone(),
                        program: false,
                        entry: None,
                        interface: Some(SourceSlot {
                            class: class.name.clone(),
                            vmt: vmt.vmt,
                            guid,
                            index,
                            count: methods.len(),
                            offset: table.offset,
                        }),
                    });
            }
        }
    }
    Ok(selections.into_values().collect())
}

impl SourceSlot {
    pub(in crate::matching) fn linked(
        &self,
        symbols: &Symbols,
        map: &MapFile,
        unit: &str,
    ) -> Option<(u32, u32, u32)> {
        let linked_vmt = paired_vmt(symbols, map, self.vmt, unit, &self.class)?;
        let table = table(symbols.images[1], linked_vmt, &self.guid, self.count)?;
        let address = *table.methods.get(self.index)?;
        if self.offset != table.offset || !map.unit_at(address)?.eq_ignore_ascii_case(unit) {
            return None;
        }
        let end = table
            .methods
            .iter()
            .copied()
            .chain([table.dispatch])
            .filter(|&other| other > address)
            .min()
            .unwrap_or(symbols.images[1].section_end(address).ok()?);
        Some((address, end, linked_vmt))
    }

    pub(in crate::matching) fn bind_virtual_exit(
        &self,
        symbols: &mut Symbols,
        left: u32,
        right: u32,
        end: u32,
        linked_vmt: u32,
    ) {
        let Some(length) = end.checked_sub(left) else {
            return;
        };
        let Ok(raw) = symbols.images[0].read_exact(left, length as usize) else {
            return;
        };
        if thunk_adjustment(raw) != i32::try_from(self.offset).ok().and_then(i32::checked_neg) {
            return;
        }
        if let Some(jump_size) = virtual_tail(symbols, (left, right), [self.vmt, linked_vmt], raw) {
            for (set, start) in symbols
                .evidence
                .interface_exits
                .iter_mut()
                .zip([left, right])
            {
                set.insert((start, start + length - jump_size));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interface_adjustments_decode_signed_register_and_stack_immediates() {
        assert_eq!(thunk_adjustment(&[0x83, 0xc0, 0xfc]), Some(-4));
        assert_eq!(
            thunk_adjustment(&[0x05, 0x74, 0xfe, 0xff, 0xff]),
            Some(-396)
        );
        assert_eq!(
            stack_adjustment(&[0x83, 0x44, 0x24, 0x04, 0xfc, 0xe9]),
            Some((-4, &[0xe9][..]))
        );
        let long = [0x81, 0x44, 0x24, 0x04, 0x74, 0xfe, 0xff, 0xff, 0x8b];
        assert_eq!(stack_adjustment(&long), Some((-396, &[0x8b][..])));
        assert_eq!(thunk_adjustment(&long), Some(-396));
        assert_eq!(thunk_adjustment(&long[..7]), None);
        assert_eq!(
            thunk_adjustment(&[0x81, 0x44, 0x24, 0x08, 0x74, 0xfe, 0xff, 0xff]),
            None
        );
    }

    #[test]
    fn source_virtual_exit_requires_the_adjustment_and_same_dispatch_target() {
        let make = |base: u32, jump: &[u8], slot: usize| {
            let mut data = vec![0; 0x100];
            data[..11].copy_from_slice(&[
                0x83, 0x44, 0x24, 0x04, 0xdc, 0x8b, 0x44, 0x24, 0x04, 0x8b, 0x00,
            ]);
            data[11..11 + jump.len()].copy_from_slice(jump);
            data[slot..slot + 4].copy_from_slice(&(base + 0xc0).to_le_bytes());
            Image::fixture(base, data, vec![base + slot as u32])
        };
        for (jump, pointer) in [
            (&[0xff, 0x20][..], 0x80),
            (&[0xff, 0x60, 0x28][..], 0xa8),
            (&[0xff, 0xa0, 0xfc, 0xff, 0xff, 0xff][..], 0x7c),
        ] {
            let left = make(0x1000, jump, pointer);
            let right = make(0x2000, jump, pointer);
            let mut symbols = Symbols::fixture(&left, &right);
            let mut slot = SourceSlot {
                class: "TForm".into(),
                vmt: 0x1080,
                guid: [0; 16],
                index: 0,
                count: 3,
                offset: 0x24,
            };
            let check = |slot: &SourceSlot, symbols: &mut Symbols| {
                slot.bind_virtual_exit(symbols, 0x1000, 0x2000, 0x100b + jump.len() as u32, 0x2080);
                symbols.evidence.interface_exits[0].contains(&(0x1000, 0x100b))
            };
            symbols.linked.insert(0x20c0, 0x10d0);
            assert!(!check(&slot, &mut symbols));
            symbols.linked.insert(0x20c0, 0x10c0);
            slot.offset = 0x28;
            assert!(!check(&slot, &mut symbols));
            slot.offset = 0x24;
            assert!(check(&slot, &mut symbols));
            assert_eq!(
                symbols.evidence.interface_exits[1],
                BTreeSet::from([(0x2000, 0x200b)])
            );
        }
    }

    #[test]
    fn interface_table_requires_its_guid_and_relocated_entries() {
        let guid: [u8; 16] = [0x42; 16];
        let mut bytes = vec![0; 0xe0];
        for (offset, word) in [
            (0x34, 0x1080u32),
            (0x38, 0x1090),
            (0x58, 0x40),
            (0x90, 1),
            (0xa4, 0x10c0),
            (0xa8, 0x24),
            (0xc0, 0x10d0),
            (0xc4, 0x10d1),
            (0xc8, 0x10d2),
        ] {
            bytes[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
        }
        bytes[0x94..0xa4].copy_from_slice(&guid);
        let relocations = vec![0x1034, 0x1038, 0x10a4, 0x10c0, 0x10c4, 0x10c8];
        let mut image = Image::fixture(0x1000, bytes, relocations);
        let slots = table(&image, 0x1080, &guid, 3).unwrap();
        assert_eq!(slots.offset, 0x24);
        assert_eq!(slots.methods, [0x10d0, 0x10d1, 0x10d2]);
        assert!(table(&image, 0x1080, &[0x43; 16], 3).is_none());
        image.relocations.pop();
        assert!(table(&image, 0x1080, &guid, 3).is_none());
    }
}
