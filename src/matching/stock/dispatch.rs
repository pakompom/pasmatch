//! Ordinal dispatch stubs select a row containing a back-pointer, result slot and export name.
use super::{Candidate, full_body, reference_limit};
use crate::project::library::DispatchSpec;
use crate::{
    matching::symbols::Symbols,
    native::{
        dccmap::{MapFile, Symbol},
        image::Image,
        x86::Decoder,
    },
};
use std::collections::BTreeMap;

pub(super) struct Dispatch<'a> {
    spec: &'a DispatchSpec,
    tables: [u32; 2],
    resolvers: [u32; 2],
    table_size: u32,
}
impl<'a> Dispatch<'a> {
    pub(super) fn bind(
        spec: &'a DispatchSpec,
        symbols: &Symbols,
        map: &MapFile,
        code: &[&Symbol],
        candidates: &BTreeMap<u32, Candidate>,
        decoder: &Decoder,
    ) -> Option<Self> {
        let mapped = &map.symbols;
        let binding = |name: &str, code: bool| {
            let mut matches = mapped
                .iter()
                .filter(|s| (s.section == 1) == code && s.name.eq_ignore_ascii_case(name));
            let rebuilt = matches.next()?.address;
            if matches.next().is_some() {
                return None;
            }
            let &native = symbols.linked.get(&rebuilt)?;
            symbols
                .evidence
                .names
                .get(&native)?
                .eq_ignore_ascii_case(name)
                .then_some([native, rebuilt])
        };
        let tables = binding(&spec.table, false)?;
        let resolvers = binding(&spec.resolver, true)?;
        let candidate = candidates.get(&resolvers[0])?;
        let limit = reference_limit(code, map, resolvers[1], &candidate.unit)?;
        full_body(
            symbols,
            decoder,
            (resolvers[0], candidate.extent.end),
            (resolvers[1], limit),
            &candidate.extent.handler_bridges,
        )?;
        let table_size = u32::try_from(*symbols.evidence.sizes.get(&tables[0])?).ok()?;
        Some(Self {
            spec,
            tables,
            resolvers,
            table_size,
        })
    }

    pub(super) fn matches(&self, symbols: &Symbols, native: u32, rebuilt: u32, name: &str) -> bool {
        self.match_export(symbols, [native, rebuilt], name)
            .is_some()
    }

    fn match_export(&self, symbols: &Symbols, sites: [u32; 2], name: &str) -> Option<()> {
        let slot = name.get(self.spec.prefix.len()..)?;
        if !name
            .get(..self.spec.prefix.len())?
            .eq_ignore_ascii_case(&self.spec.prefix)
            || slot.is_empty()
        {
            return None;
        }
        let [native_ordinal, rebuilt_ordinal] = [
            read_ordinal(symbols.images[0], sites[0], self.resolvers[0])?,
            read_ordinal(symbols.images[1], sites[1], self.resolvers[1])?,
        ];
        let offset = native_ordinal.checked_mul(12)?;
        if native_ordinal != rebuilt_ordinal || offset.checked_add(12)? > self.table_size {
            return None;
        }
        let [native_slot, native_name] = table_row(
            symbols.images[0],
            self.tables[0].checked_add(offset)?,
            sites[0],
        )?;
        let [rebuilt_slot, rebuilt_name] = table_row(
            symbols.images[1],
            self.tables[1].checked_add(offset)?,
            sites[1],
        )?;
        if symbols.linked.get(&rebuilt_slot) != Some(&native_slot)
            || !symbols
                .evidence
                .names
                .get(&native_slot)?
                .eq_ignore_ascii_case(&format!("{}{slot}", self.spec.slot_prefix))
        {
            return None;
        }
        let native_export = symbols.images[0].read(native_name, 256);
        let end = native_export.iter().position(|&byte| byte == 0)?;
        (end != 0 && symbols.images[1].read(rebuilt_name, end + 1) == &native_export[..=end])
            .then_some(())
    }
}

fn read_ordinal(image: &Image, start: u32, resolver: u32) -> Option<u32> {
    let [0xb8, ordinal @ .., 0xe8, a, b, c, d, 0xff, 0xe0, 0xc3] = image.read(start, 13) else {
        return None;
    };
    let target = start
        .checked_add(10)?
        .wrapping_add(u32::from_le_bytes([*a, *b, *c, *d]));
    if target != resolver || image.has_relocation(start, 13) {
        return None;
    }
    Some(u32::from_le_bytes(ordinal.try_into().ok()?))
}

fn table_row(image: &Image, row: u32, stub: u32) -> Option<[u32; 2]> {
    let slot = row.checked_add(4)?;
    let name = row.checked_add(8)?;
    if [row, slot, name]
        .into_iter()
        .all(|field| image.relocated(field))
        && image.u32(row) == Some(stub)
    {
        Some([image.u32(slot)?, image.u32(name)?])
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn stock_stub_needs_matching_resolver_slot_and_export() {
        let image = |base: u32, export: &[u8], resolver: u32| {
            let mut data = vec![0xb8, 0, 0, 0, 0, 0xe8];
            data.extend_from_slice(&resolver.wrapping_sub(base + 10).to_le_bytes());
            data.extend_from_slice(&[0xff, 0xe0, 0xc3]);
            data.resize(0x20, 0);
            for pointer in [base, base + 0x40, base + 0x80] {
                data.extend_from_slice(&pointer.to_le_bytes());
            }
            data.resize(0x80, 0);
            data.extend_from_slice(export);
            Image::fixture(base, data, vec![base + 0x20, base + 0x24, base + 0x28])
        };
        let native = image(0x1000, b"accept\0", 0x1050);
        let good = image(0x2000, b"accept\0", 0x2050);
        let wrong_export = image(0x2000, b"send\0", 0x2050);
        let wrong_resolver = image(0x2000, b"accept\0", 0x2060);
        let mut wrong_tail = good.read(0x2000, 0x87).to_vec();
        wrong_tail[12] = 0x90;
        let wrong_tail = Image::fixture(0x2000, wrong_tail, good.relocations.clone());
        let spec = DispatchSpec {
            prefix: "Probe.Stub_".into(),
            resolver: "Probe.Resolve".into(),
            table: "Probe.Exports".into(),
            slot_prefix: "Probe.".into(),
        };
        let dispatch = Dispatch {
            spec: &spec,
            tables: [0x1020, 0x2020],
            resolvers: [0x1050, 0x2050],
            table_size: 12,
        };
        let mut symbols = Symbols {
            linked: BTreeMap::from([(0x2040, 0x1040)]),
            ..Symbols::fixture(&native, &good)
        };
        symbols.evidence.names.insert(0x1040, "Probe.accept".into());
        let name = "Probe.Stub_accept";
        assert!(dispatch.matches(&symbols, 0x1000, 0x2000, name));
        assert!(!dispatch.matches(&symbols, 0x1000, 0x2000, "Other.WS2Stub_accept"));
        assert!(!dispatch.matches(&symbols, 0x1000, 0x2000, "Probe.Stub_send"));
        for wrong in [&wrong_export, &wrong_resolver, &wrong_tail] {
            symbols.images[1] = wrong;
            assert!(!dispatch.matches(&symbols, 0x1000, 0x2000, name));
        }
    }
}
