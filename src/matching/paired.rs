//! Compare complete instruction/data partitions when a single CFG cannot describe
//! assembler, an indirect tail transfer or dormant code emitted by the compiler.
use super::{
    Function, decoded_function,
    symbols::{FlowSymbols, Symbols},
};
use crate::native::{
    flow::{self, Table},
    image::Image,
    x86::Decoder,
};
use std::collections::BTreeMap;

/// Account for every byte between an indexed body and the next donor MAP symbol.
fn trailing_literals(
    image: &Image,
    start: u32,
    end: u32,
    limit: u32,
) -> Option<Vec<(u32, Vec<u8>)>> {
    let n = limit.checked_sub(end)?;
    if n == 0
        || n < 4
            && limit.is_multiple_of(4)
            && !image.has_relocation(end.saturating_sub(3), n as usize + 3)
            && matches!(
                image.read_exact(end, n as usize).ok()?,
                [0x90] | [0x90, 0x90] | [0x8b, 0xc0] | [0x90, 0x90, 0x90] | [0x8d, 0x40, 0]
            )
    {
        return Some(Vec::new());
    }
    // A Delphi MAP can put a routine's private AnsiString pool before the next
    // symbol. Each record must fill its aligned span and have a pointer from
    // this body; the caller also checks the actual decoded operand below.
    if n > 65536
        || !limit.is_multiple_of(4)
        || image.has_relocation(end.saturating_sub(3), n as usize + 3)
    {
        return None;
    }
    let mut cursor = end;
    let mut strings = Vec::new();
    while cursor < limit {
        let header = cursor.checked_next_multiple_of(4)?;
        if image
            .read_exact(cursor, (header - cursor) as usize)
            .ok()?
            .iter()
            .any(|&b| b != 0)
        {
            return None;
        }
        if header == limit {
            break;
        }
        let address = header.checked_add(8)?;
        let len = image.u32(address - 4)?;
        if image.u32(header) != Some(u32::MAX)
            || len == 0
            || len > 65535
            || address.checked_add(len + 1)? > limit
        {
            return None;
        }
        let value = image.read_exact(address, len as usize + 1).ok()?;
        let lo = image.relocations.partition_point(|&r| r < start);
        if value.last() != Some(&0)
            || !image.relocations[lo..]
                .iter()
                .take_while(|&&r| r < end)
                .any(|&site| image.u32(site) == Some(address))
        {
            return None;
        }
        strings.push((address, value.to_vec()));
        cursor = address + len + 1;
    }
    (!strings.is_empty()).then_some(strings)
}

fn partition(
    symbols: &Symbols,
    decoder: &Decoder,
    side: usize,
    start: u32,
    end: u32,
    inline: &[(u32, u32)],
    diagnostics: bool,
) -> Option<(Function, BTreeMap<u32, u32>)> {
    let image = symbols.images[side];
    let ranges = [(start, end)];
    let mut walk = flow::walk(
        image,
        decoder,
        start,
        &ranges,
        &FlowSymbols {
            symbols,
            image: side,
        },
    )
    .ok()?;
    if !walk.issues.is_empty() {
        return None;
    }
    let mut occupied = walk.occupied().collect::<Vec<_>>();
    for &(lo, hi) in inline {
        let lo = start.checked_add(lo)?;
        let hi = start.checked_add(hi)?;
        if lo >= hi || hi > end {
            return None;
        }
        occupied.push((lo, hi));
        let bytes = image.read_exact(lo, (hi - lo) as usize).ok()?.to_vec();
        walk.cases.insert(
            lo,
            Table {
                kind: "asm_data".into(),
                bytes,
            },
        );
    }
    occupied.sort_unstable();
    let mut cursor = start;
    for (lo, hi) in occupied.into_iter().chain([(end, end)]) {
        if lo < cursor || hi > end {
            return None;
        }
        if cursor < lo {
            let bytes = image.read_exact(cursor, (lo - cursor) as usize).ok()?;
            let gap = decoder.decode(cursor, bytes).ok()?;
            // A trailing run of alignment bytes does not establish routine ownership.
            if lo == end && !gap.last().is_some_and(|i| i.ret || i.jump) {
                return None;
            }
            walk.candidates.extend(gap);
        }
        cursor = hi;
    }
    let exits = std::mem::take(&mut walk.conditional_exits);
    // Both images must form complete partitions; the comparison below checks
    // every operand, including equal encodings with different external targets.
    let body = decoded_function(
        side,
        start,
        &ranges,
        symbols,
        decoder,
        diagnostics,
        walk,
        true,
    )
    .ok()?;
    Some((body, exits))
}

pub(super) fn functions(
    symbols: &Symbols,
    decoder: &Decoder,
    (start, end): (u32, u32),
    (linked, limit): (u32, u32),
    diagnostics: bool,
) -> Option<(Function, Function)> {
    with_exits(
        symbols,
        decoder,
        (start, end),
        (linked, limit),
        diagnostics,
        |_, _| false,
    )
}

pub(super) fn with_exits(
    symbols: &Symbols,
    decoder: &Decoder,
    (start, end): (u32, u32),
    (linked, limit): (u32, u32),
    diagnostics: bool,
    mut verify: impl FnMut(u32, u32) -> bool,
) -> Option<(Function, Function)> {
    let linked_end = linked.checked_add(end.checked_sub(start)?)?;
    let pool = trailing_literals(symbols.images[1], linked, linked_end, limit)?;
    if symbols.images.iter().any(|i| i.is_memory_dump()) {
        return None;
    }
    for (image, base) in symbols.images.iter().zip([start, linked]) {
        if image.has_relocation(base.saturating_sub(3), 3) {
            return None;
        }
    }
    let inline = symbols
        .evidence
        .inline_data
        .get(&start)
        .map_or(&[][..], Vec::as_slice);
    let (native, left_exits) = partition(symbols, decoder, 0, start, end, inline, diagnostics)?;
    let (donor, right_exits) =
        partition(symbols, decoder, 1, linked, linked_end, inline, diagnostics)?;
    if pool.iter().any(|(address, bytes)| {
        !donor.instructions.iter().any(|i| {
            i.refs.iter().any(|r| {
                !r.relative
                    && r.size == 4
                    && matches!(&r.identity, super::Identity::Literal(super::LiteralKind::AnsiString,payload) if payload==bytes)
                    && symbols.images[1].u32(i.address + r.offset as u32) == Some(*address)
            })
        })
    }) {
        return None;
    }
    if left_exits.len() != right_exits.len()
        || !left_exits.iter().all(|(&site, &target)| {
            right_exits
                .get(&(linked + (site - start)))
                .is_some_and(|&other| verify(target, other))
        })
    {
        return None;
    }
    (native.relocations == donor.relocations).then_some((native, donor))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trailing_string_pool_requires_every_record_and_a_decoded_user() {
        let make = |base: u32, text: u8, reference: bool| {
            let mut bytes = vec![0x68];
            bytes.extend((base + 16).to_le_bytes());
            bytes.extend([0xff, 0xe0, 0]);
            bytes.extend(u32::MAX.to_le_bytes());
            bytes.extend(1u32.to_le_bytes());
            bytes.extend([text, 0, 0, 0]);
            Image::fixture(base, bytes, if reference { vec![base + 1] } else { vec![] })
        };
        let native = make(0x1000, b'A', true);
        let decoder = Decoder::new().unwrap();
        for (text, reference, matched) in [
            (b'A', true, true),
            (b'B', true, false),
            (b'A', false, false),
        ] {
            let donor = make(0x2000, text, reference);
            let symbols = Symbols::fixture(&native, &donor);
            let result = functions(
                &symbols,
                &decoder,
                (0x1000, 0x1007),
                (0x2000, 0x2014),
                false,
            );
            assert_eq!(
                result.is_some_and(|(left, right)| super::super::comparison::exact(&left, &right)),
                matched
            );
        }
    }

    #[test]
    fn reviewed_data_and_unreached_references_cover_both_owned_ranges() {
        // MOV EAX, entry; JMP EAX; four data bytes; dormant CALL; RET.
        let image = |base: u32, dest: u32, byte: u8, slots: Vec<u32>, suffix: u8| {
            let mut raw = vec![0xb8];
            raw.extend(base.to_le_bytes());
            raw.extend([0xff, 0xe0, 0x11, 0x22, byte, 0x44, 0xe8]);
            raw.extend((dest - (base + 16)).to_le_bytes());
            raw.extend([0xc3, 0x90, 0x90, suffix]);
            Image::fixture(base, raw, slots)
        };
        let native = image(0x1000, 0x1030, 0x33, vec![0x1001], 0x90);
        let decoder = Decoder::new().unwrap();
        for (destination, byte, slots, suffix, expected) in [
            (0x2030, 0x33, vec![0x2001], 0x90, true),
            (0x2031, 0x33, vec![0x2001], 0x90, false),
            (0x2030, 0x99, vec![0x2001], 0x90, false),
            (0x2030, 0x33, vec![], 0x90, false),
            (0x2030, 0x33, vec![0x2001], 0xcc, false),
        ] {
            let donor = image(0x2000, destination, byte, slots, suffix);
            let mut symbols = Symbols::fixture(&native, &donor);
            symbols.evidence.inline_data.insert(0x1000, vec![(7, 11)]);
            symbols.evidence.names.insert(0x1030, "Probe.Target".into());
            symbols.linked.insert(0x2030, 0x1030);
            let actual = functions(&symbols, &decoder, (0x1000, 0x1011), (0x2000, 0x2014), true)
                .is_some_and(|(l, r)| super::super::comparison::exact(&l, &r));
            assert_eq!(actual, expected);
        }
    }
}
