//! Disambiguate repeated private MAP names through independently linked callers.

use super::{Candidate, Symbols, TailDestinations, full_body, function, reference_limit};
use crate::native::{
    dccmap::{MapFile, Symbol},
    x86::Decoder,
};
use std::collections::{BTreeMap, BTreeSet};

type Bindings = BTreeMap<u32, u32>;

#[derive(Clone, Copy)]
struct Body<'a> {
    address: u32,
    reference: u32,
    limit: u32,
    candidate: &'a Candidate,
}

impl Body<'_> {
    fn exact(&self, symbols: &mut Symbols, decoder: &Decoder) -> bool {
        full_body(
            symbols,
            decoder,
            (self.address, self.candidate.extent.end),
            (self.reference, self.limit),
            &self.candidate.extent.handler_bridges,
        )
        .is_some()
    }
}

fn near_call(site: u32, bytes: &[u8]) -> Option<u32> {
    let [0xe8, a, b, c, d] = bytes else {
        return None;
    };
    Some((site + 5).wrapping_add(u32::from_le_bytes([*a, *b, *c, *d])))
}

fn code_dependencies(
    symbols: &Symbols,
    decoder: &Decoder,
    body: Body<'_>,
    pending: &BTreeMap<u32, BTreeMap<u32, Body<'_>>>,
) -> Option<Vec<(u32, u32)>> {
    let [native, reference] = symbols.images;
    let length = body.candidate.extent.end - body.address;
    if body.reference.checked_add(length)? > body.limit {
        return None;
    }
    let raw = native.read_exact(body.address, length as usize).ok()?;
    let linked = reference.read_exact(body.reference, length as usize).ok()?;
    let mut possible = BTreeMap::new();
    for (offset, (left, right)) in raw.windows(5).zip(linked.windows(5)).enumerate() {
        let offset = offset as u32;
        if let Some(callee) = near_call(body.reference + offset, right)
            && let Some(choices) = pending.get(&callee)
            && let Some(target) = near_call(body.address + offset, left)
            && choices.contains_key(&target)
        {
            possible.insert(body.address + offset, (callee, target));
        }
    }
    let first = native
        .relocations
        .partition_point(|&site| site < body.address);
    let mut pointers = BTreeMap::new();
    for &site in native.relocations[first..].iter().take_while(|&&site| {
        site.checked_add(4)
            .is_some_and(|end| end <= body.candidate.extent.end)
    }) {
        let offset = site - body.address;
        let linked_site = body.reference + offset;
        if !reference.relocated(linked_site) {
            continue;
        }
        let callee = reference.u32(linked_site)?;
        let target = native.u32(site)?;
        if pending
            .get(&callee)
            .is_some_and(|choices| choices.contains_key(&target))
        {
            pointers.insert(site, (callee, target));
        }
    }
    if possible.is_empty() && pointers.is_empty() {
        return Some(Vec::new());
    }

    // A raw byte hit only nominates a reference. The native walk must
    // recognize the actual instruction or metadata fixup before the complete
    // native and donor bodies can establish the proposed pairing.
    let original = function(
        0,
        body.address,
        &[(body.address, body.candidate.extent.end)],
        symbols,
        decoder,
        false,
    )
    .ok()?;
    let mut dependencies = Vec::new();
    for ins in &original.instructions {
        if ins.raw.len() == 5 && ins.raw[0] == 0xe8 {
            dependencies.extend(possible.get(&ins.address).copied());
        }
        for fixup in &ins.refs {
            if !fixup.relative && fixup.size == 4 {
                let site = ins.address.checked_add(u32::try_from(fixup.offset).ok()?)?;
                dependencies.extend(pointers.get(&site).copied());
            }
        }
    }
    Some(dependencies)
}

fn proof(
    symbols: &mut Symbols,
    decoder: &Decoder,
    root: Body<'_>,
    pending: &BTreeMap<u32, BTreeMap<u32, Body<'_>>>,
    established: &BTreeSet<u32>,
) -> Option<Bindings> {
    let mut bodies = vec![root];
    let mut proposed = Bindings::new();
    let mut native = BTreeSet::new();
    let mut checked = 0;
    while let Some(&body) = bodies.get(checked) {
        for (callee, target) in code_dependencies(symbols, decoder, body, pending)? {
            if proposed.get(&callee) == Some(&target) {
                continue;
            }
            if established.contains(&target)
                || !native.insert(target)
                || proposed.insert(callee, target).is_some()
            {
                return None;
            }
            bodies.push(pending[&callee][&target]);
        }
        checked += 1;
    }
    if proposed.is_empty() {
        return None;
    }

    // The bindings exist only while testing the entire graph. Every node has
    // to pass the ordinary strict byte, control-flow, and target proof.
    symbols
        .linked
        .extend(proposed.iter().map(|(&a, &b)| (a, b)));
    let exact = bodies.iter().all(|body| body.exact(symbols, decoder));
    for callee in proposed.keys() {
        symbols.linked.remove(callee);
    }
    exact.then_some(proposed)
}

pub(super) fn bind(
    symbols: &mut Symbols,
    map: &MapFile,
    decoder: &Decoder,
    candidates: &BTreeMap<u32, Candidate>,
    eligible: impl Fn(&Candidate) -> bool,
) -> bool {
    if symbols.pending.is_empty() {
        return false;
    }
    let code = map
        .symbols
        .iter()
        .filter(|s| s.section == 1)
        .collect::<Vec<_>>();
    let candidate_body = |symbol: &Symbol, address: u32| {
        let candidate = candidates.get(&address)?;
        if !eligible(candidate) || !symbol.name.eq_ignore_ascii_case(&candidate.name) {
            return None;
        }
        let limit = reference_limit(&code, map, symbol.address, &candidate.unit)?;
        Some(Body {
            address,
            reference: symbol.address,
            limit,
            candidate,
        })
    };

    let mut pending = BTreeMap::new();
    for (symbol, choices) in &symbols.pending {
        if symbol.section != 1 || symbols.linked.contains_key(&symbol.address) {
            continue;
        }
        let choices = choices
            .iter()
            .filter_map(|&address| Some((address, candidate_body(symbol, address)?)))
            .collect::<BTreeMap<_, _>>();
        if !choices.is_empty() {
            pending.insert(symbol.address, choices);
        }
    }
    if pending.is_empty() {
        return false;
    }

    let established: BTreeSet<_> = symbols.linked.values().copied().collect();
    let mut proofs = Vec::new();
    for symbol in &code {
        let Some(&address) = symbols.linked.get(&symbol.address) else {
            continue;
        };
        if let Some(body) = candidate_body(symbol, address)
            && let Some(mapping) = proof(symbols, decoder, body, &pending, &established)
        {
            proofs.push(mapping);
        }
    }
    // A complete known caller can distinguish two byte-identical overloads.
    // A naked body can contribute only if both ends have a unique match.
    let tails = TailDestinations {
        map,
        code: &code,
        candidates,
    };
    let mut by_reference = BTreeMap::<u32, Vec<u32>>::new();
    let mut by_native = BTreeMap::<u32, usize>::new();
    for (&reference, choices) in &pending {
        for (&native, body) in choices {
            if established.contains(&native) {
                continue;
            }
            symbols.linked.insert(reference, native);
            let exact = body.exact(symbols, decoder)
                || body.candidate.extent.handler_bridges.is_empty()
                    && tails
                        .prove(
                            symbols,
                            decoder,
                            (native, body.candidate.extent.end),
                            (reference, body.limit),
                            &eligible,
                        )
                        .is_some();
            symbols.linked.remove(&reference);
            if exact {
                by_reference.entry(reference).or_default().push(native);
                *by_native.entry(native).or_default() += 1;
            }
        }
    }
    proofs.extend(by_reference.into_iter().filter_map(|(reference, natives)| {
        match natives.as_slice() {
            [native] if by_native[native] == 1 => Some(BTreeMap::from([(reference, *native)])),
            _ => None,
        }
    }));
    let mut left = BTreeMap::<u32, BTreeSet<u32>>::new();
    let mut right = BTreeMap::<u32, BTreeSet<u32>>::new();
    for (&reference, &native) in proofs.iter().flat_map(|proof| proof.iter()) {
        left.entry(native).or_default().insert(reference);
        right.entry(reference).or_default().insert(native);
    }
    let before = symbols.linked.len();
    for mapping in proofs {
        if mapping
            .iter()
            .all(|(r, n)| left[n].len() == 1 && right[r].len() == 1)
        {
            symbols.linked.extend(mapping);
        }
    }
    symbols
        .pending
        .retain(|(s, _)| !symbols.linked.contains_key(&s.address));
    before != symbols.linked.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        matching::{stock::Extent, symbols::Evidence},
        native::image::Image,
    };

    #[test]
    fn repeated_private_names_require_consistent_complete_callers() -> anyhow::Result<()> {
        let fixture = |base: u32, targets: [u32; 2], pointer: bool| {
            let mut relocations = Vec::new();
            let mut bytes = vec![0xc3; 0x20];
            for (site, target) in [0u32, 8].into_iter().zip(targets) {
                let (opcode, value) = if pointer {
                    relocations.push(base + site + 1);
                    (0xb8, base + target)
                } else {
                    (0xe8, target - (site + 5))
                };
                bytes[site as usize] = opcode;
                bytes[site as usize + 1..site as usize + 5].copy_from_slice(&value.to_le_bytes());
            }
            Image::fixture(base, bytes, relocations)
        };
        let names = [
            "Probe.First",
            "Probe.Second",
            "Probe.Nested",
            "Probe.Nested",
        ];
        let addresses = [0x1000, 0x1008, 0x1010, 0x1014];
        let linked = [0x2000, 0x2008, 0x2010, 0x2014];
        let candidates = addresses
            .into_iter()
            .zip(names)
            .zip([6u32, 6, 1, 1])
            .map(|((address, name), size)| {
                (
                    address,
                    Candidate {
                        unit: "probe".into(),
                        third_party: false,
                        name: name.into(),
                        extent: Extent {
                            end: address + size,
                            bytes: size as usize,
                            handler_bridges: vec![],
                        },
                    },
                )
            })
            .collect();
        let map = MapFile {
            symbols: linked
                .into_iter()
                .zip(names)
                .map(|(address, name)| Symbol {
                    address,
                    name: name.into(),
                    section: 1,
                })
                .collect(),
            contributions: vec![(0x2000, 0x2020, "Probe".into())],
            storage: Vec::new(),
        };
        let cases = [false, true].map(|pointer| {
            (
                fixture(0x1000, [0x10, 0x14], pointer),
                fixture(0x2000, [0x14, 0x10], pointer),
                fixture(0x2000, [0x14, 0x14], pointer),
            )
        });
        let compare = |native, image| Symbols {
            evidence: Evidence {
                names: addresses.into_iter().zip(names.map(String::from)).collect(),
                ..Evidence::default()
            },
            linked: BTreeMap::from([(0x2000, 0x1000), (0x2008, 0x1008)]),
            pending: map.symbols[2..]
                .iter()
                .map(|symbol| (symbol.clone(), BTreeSet::from([0x1010, 0x1014])))
                .collect(),
            ..Symbols::fixture(native, image)
        };
        let decoder = Decoder::new()?;
        for (native, reference, conflicts) in &cases {
            let mut symbols = compare(native, reference);
            assert!(bind(&mut symbols, &map, &decoder, &candidates, |_| true));
            assert_eq!(symbols.linked[&0x2014], 0x1010);
            assert_eq!(symbols.linked[&0x2010], 0x1014);
            let mut symbols = compare(native, conflicts);
            assert!(!bind(&mut symbols, &map, &decoder, &candidates, |_| true));
            assert_eq!(symbols.linked.len(), 2);
        }
        Ok(())
    }
}
