//! Operand correspondences suggested by identical library encodings.
//! These are investigation leads, never bindings fed back into the matcher.
use super::*;
use capstone::arch::x86::X86OperandType;

#[derive(Clone, Serialize)]
pub(super) struct Witness {
    pub routine: u32,
    pub native_site: u32,
    pub rebuilt_site: u32,
    pub kind: &'static str,
}
#[derive(Serialize)]
pub(super) struct ReferencePair {
    pub native: u32,
    pub rebuilt: u32,
    pub native_name: Option<String>,
    pub rebuilt_names: Vec<String>,
    pub native_section: Option<String>,
    pub rebuilt_section: Option<String>,
    pub established: bool,
    pub identity: Option<String>,
    pub native_pointee: Option<u32>,
    pub rebuilt_pointee: Option<u32>,
    pub conflicting: bool,
    pub witnesses: Vec<Witness>,
}
pub(super) type Suggestions = BTreeMap<(u32, u32), Vec<Witness>>;

/// Check the indexed primary span, including every byte. Only actual HIGHLOW
/// relocations and decoded direct branch displacements may differ. This does
/// not establish target identity, ownership of trailing bytes or literal data.
pub(super) fn encoding(
    native: u32,
    rebuilt: u32,
    end: u32,
    following: u32,
    symbols: &Symbols,
    decoder: &Decoder,
    suggestions: &mut Suggestions,
) -> Result<bool> {
    let size = (end - native) as usize;
    if rebuilt + size as u32 > following {
        return Ok(false);
    }
    let [a, b] = symbols.images;
    let left = a.read_exact(native, size)?;
    let right = b.read_exact(rebuilt, size)?;
    let relocation_offsets = |image: &Image, start: u32| {
        image
            .relocations
            .iter()
            .copied()
            .skip_while(|p| *p < start)
            .take_while(|p| *p < start + size as u32)
            .map(|p| p - start)
            .collect::<Vec<_>>()
    };
    let offsets = relocation_offsets(a, native);
    if offsets != relocation_offsets(b, rebuilt) {
        return Ok(false);
    }
    let mut lhs = left.to_vec();
    let mut rhs = right.to_vec();
    let mut pending = Vec::new();
    for offset in offsets {
        let range = offset as usize..offset as usize + 4;
        let (Some(x), Some(y)) = (lhs.get_mut(range.clone()), rhs.get_mut(range)) else {
            return Ok(false);
        };
        let targets = (
            u32::from_le_bytes(x.try_into().unwrap()),
            u32::from_le_bytes(y.try_into().unwrap()),
        );
        pending.push((
            targets,
            Witness {
                routine: native,
                native_site: native + offset,
                rebuilt_site: rebuilt + offset,
                kind: "HIGHLOW",
            },
        ));
        x.fill(0);
        y.fill(0);
    }
    let lcode = pasmatch::native::flow::decode(
        a,
        decoder,
        native,
        &[(native, end)],
        &pasmatch::matching::symbols::FlowSymbols { symbols, image: 0 },
    )?
    .instructions;
    let rcode = pasmatch::native::flow::decode(
        b,
        decoder,
        rebuilt,
        &[(rebuilt, rebuilt + size as u32)],
        &pasmatch::matching::symbols::FlowSymbols { symbols, image: 1 },
    )?
    .instructions;
    let right_instructions: BTreeMap<_, _> =
        rcode.iter().map(|i| (i.address - rebuilt, i)).collect();
    for l in &lcode {
        let Some(r) = right_instructions.get(&(l.address - native)) else {
            continue;
        };
        if l.address - native != r.address - rebuilt || l.bytes.len() != r.bytes.len() {
            break;
        }
        if !(l.call || l.jump) || l.id != r.id || l.imm_size != r.imm_size {
            continue;
        }
        let (Some(lop), Some(rop)) = (l.operands.first(), r.operands.first()) else {
            continue;
        };
        let (X86OperandType::Imm(lt), X86OperandType::Imm(rt)) = (&lop.op_type, &rop.op_type)
        else {
            continue;
        };
        let (lt, rt) = (*lt as u32, *rt as u32);
        if native <= lt && lt < end {
            if rt.wrapping_sub(rebuilt) != lt - native {
                return Ok(false);
            }
        } else {
            pending.push((
                (lt, rt),
                Witness {
                    routine: native,
                    native_site: l.address,
                    rebuilt_site: r.address,
                    kind: "direct-branch",
                },
            ));
        }
        let offset = (l.address - native) as usize + usize::from(l.imm_offset);
        let size = usize::from(l.imm_size);
        lhs[offset..offset + size].fill(0);
        rhs[offset..offset + size].fill(0);
    }
    if lhs != rhs {
        return Ok(false);
    }
    for (pair, witness) in pending {
        suggestions.entry(pair).or_default().push(witness);
    }
    Ok(true)
}
pub(super) fn summarize(
    suggestions: Suggestions,
    symbols: &Symbols,
    map: &MapFile,
    native_file: &[u8],
    rebuilt_file: &[u8],
) -> Result<Vec<ReferencePair>> {
    let mut native_targets = BTreeMap::<u32, BTreeSet<u32>>::new();
    let mut rebuilt_targets = BTreeMap::<u32, BTreeSet<u32>>::new();
    for &(a, b) in suggestions.keys() {
        native_targets.entry(a).or_default().insert(b);
        rebuilt_targets.entry(b).or_default().insert(a);
    }
    let pes = [PE::parse(native_file)?, PE::parse(rebuilt_file)?];
    let section = |i: usize, address: u32| {
        pes[i]
            .sections
            .iter()
            .find(|s| {
                let start = symbols.images[i].base + s.virtual_address;
                start <= address && address < start + s.virtual_size
            })
            .and_then(|s| s.name().ok())
            .map(str::to_owned)
    };
    Ok(suggestions
        .into_iter()
        .map(|((native, rebuilt), witnesses)| {
            let identity = symbols
                .identity(0, native, 4, true, 0)
                .filter(|a| symbols.identity(1, rebuilt, 4, true, 0).as_ref() == Some(a))
                .map(|id| id.to_string());
            ReferencePair {
                native,
                rebuilt,
                native_name: symbols.evidence.names.get(&native).cloned(),
                rebuilt_names: map
                    .symbols
                    .iter()
                    .filter(|s| s.address == rebuilt)
                    .map(|s| s.name.clone())
                    .collect(),
                native_section: section(0, native),
                rebuilt_section: section(1, rebuilt),
                established: identity.is_some()
                    || symbols.linked.get(&rebuilt) == Some(&native)
                    || symbols.images[0]
                        .imports
                        .get(&native)
                        .is_some_and(|i| symbols.images[1].imports.get(&rebuilt) == Some(i)),
                conflicting: native_targets[&native].len() > 1
                    || rebuilt_targets[&rebuilt].len() > 1,
                identity,
                native_pointee: symbols.images[0]
                    .relocated(native)
                    .then(|| symbols.images[0].u32(native))
                    .flatten(),
                rebuilt_pointee: symbols.images[1]
                    .relocated(rebuilt)
                    .then(|| symbols.images[1].u32(rebuilt))
                    .flatten(),
                witnesses,
            }
        })
        .collect())
}
