//! Recover different routine names from complete ET_REL bodies within an FPC namespace.
mod calls;
use super::*;
pub(super) use calls::CallerSuggestion;

type RebuiltLocation = (usize, Location);
pub(super) type NamedPairs = BTreeMap<Location, BTreeSet<RebuiltLocation>>;

#[derive(Serialize)]
pub(super) struct Suggestion<'a> {
    #[serde(flatten)]
    pub(super) rebuilt: Rebuilt<'a>,
    #[serde(flatten)]
    evidence: Outcome,
}

fn family(name: &str) -> Option<(&str, &str)> {
    // FPC encodes the unit and any enclosing class or routine before the last
    // delimiter. Preserve that scope and the complete parameter/result suffix.
    let (scope, leaf) = name.rsplit_once("_$$_")?;
    let (method, suffix) = leaf.find('$').map_or((leaf, ""), |i| leaf.split_at(i));
    if scope.is_empty()
        || scope.starts_with("WRPR_$")
        || matches!(method, "" | "init" | "finalize")
        || !method
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return None;
    }
    Some((scope, suffix))
}

fn names(image: &Image, loc: Location) -> BTreeMap<&str, (&str, &str)> {
    image
        .aliases(loc)
        .filter(|s| matches!(s.kind, sym::STT_FUNC | sym::STT_NOTYPE))
        .map(|s| s.name.as_str())
        .filter_map(|name| family(name).map(|family| (name, family)))
        .collect()
}

// A unique empty method or constant return can occur when the two platforms
// implement different hooks. Those bodies supply no operation to identify.
fn return_only(bytes: &[u8], decoder: &Decoder) -> Result<bool> {
    use X86OperandType::{Imm, Reg};
    let code = decoder.decode_prefix(0, bytes)?;
    if !code
        .last()
        .is_some_and(|i| i.ret && i.end() as usize == bytes.len())
    {
        return Ok(false);
    }
    Ok(code.iter().all(|i| {
        if i.ret
            || matches!(
                i.text.as_str(),
                "nop" | "push ebp" | "mov ebp, esp" | "pop ebp" | "leave" | "fldz" | "fld1"
            )
        {
            return true;
        }
        let [lhs, rhs] = &i.operands[..] else {
            return false;
        };
        match (i.mnemonic.as_str(), &lhs.op_type, &rhs.op_type) {
            ("mov", Reg(_), Imm(_)) => true,
            ("xor" | "sub", Reg(left), Reg(right)) => left == right,
            _ => false,
        }
    }))
}

pub(super) struct Discoveries<'a> {
    pub(super) bodies: BTreeMap<Location, Suggestion<'a>>,
    pub(super) calls: BTreeMap<Location, CallerSuggestion<'a>>,
}

pub(super) fn discover<'a>(
    native: &'a Image,
    built: &'a [Image],
    files: &[&'a Path],
    named: &NamedPairs,
    bindings: &Bindings,
    decoder: &Decoder,
) -> Result<Discoveries<'a>> {
    let mut families = BTreeMap::<_, Vec<Location>>::new();
    for (&loc, &i) in &native.functions {
        for family in names(native, loc).into_values() {
            families
                .entry((family, native.symbols[i].size))
                .or_default()
                .push(loc);
        }
    }

    let named_built: BTreeSet<_> = named.values().flatten().copied().collect();
    let mut suggestions = BTreeMap::new();
    let mut possible_sources = BTreeMap::<Location, usize>::new();
    let mut symbol_counts = BTreeMap::<&str, usize>::new();
    for (i, image) in built.iter().enumerate() {
        for (&loc, &primary) in &image.functions {
            let b = &image.symbols[primary];
            let symbols = names(image, loc);
            let mut candidates = BTreeSet::new();
            for (&name, &family) in &symbols {
                *symbol_counts.entry(name).or_default() += 1;
                if let Some(locs) = families.get(&(family, b.size)) {
                    candidates.extend(locs.iter().copied());
                }
            }
            let already_named = named_built.contains(&(i, loc));
            let mut possible_targets = 0;
            let mut verified = None;
            for target in candidates {
                if already_named && named.contains_key(&target) {
                    continue;
                }
                let n = &native.symbols[native.functions[&target]];
                let evidence = Pair {
                    built: image,
                    b,
                    native,
                    n,
                    bindings,
                }
                .compare(decoder)?;
                // An unresolved reference still leaves a possible collision. A
                // named twin consumes a possibility on either side as well.
                if evidence.status == Status::Different {
                    continue;
                }
                possible_targets += 1;
                *possible_sources.entry(target).or_default() += 1;
                if matches!(evidence.status, Status::Raw | Status::Relocated)
                    && !already_named
                    && !named.contains_key(&target)
                    && symbols.len() == 1
                    && symbols.contains_key(b.name.as_str())
                    && names(native, target).keys().copied().eq([n.name.as_str()])
                    && native.names.get(&n.name) == Some(&Some(target))
                    && !native.names.contains_key(&b.name)
                    && !bindings.aliases.contains_key(&b.name.to_ascii_uppercase())
                {
                    verified = Some((target, evidence));
                }
            }
            if possible_targets == 1
                && let Some((target, evidence)) = verified
                && (evidence.status == Status::Relocated
                    || !return_only(image.read(loc, b.size).unwrap(), decoder)?)
            {
                suggestions.insert(
                    target,
                    Suggestion {
                        rebuilt: Rebuilt {
                            file: files[i],
                            symbol: &b.name,
                            bytes: b.size,
                        },
                        evidence,
                    },
                );
            }
        }
    }
    suggestions
        .retain(|target, s| possible_sources[target] == 1 && symbol_counts[s.rebuilt.symbol] == 1);
    let calls = calls::discover(
        native,
        built,
        files,
        named,
        bindings,
        decoder,
        &mut suggestions,
    )?;
    Ok(Discoveries {
        bodies: suggestions,
        calls,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn image(base: u32, funcs: &[(&str, &[u8])]) -> Image {
        let code: Vec<_> = funcs
            .iter()
            .flat_map(|(_, code)| code.iter().copied())
            .collect();
        let mut image = Image::fixture(&code, &[], base);
        let mut offset = 0;
        for &(name, bytes) in funcs {
            let location = (1, offset);
            let index = image.symbols.len();
            image.symbols.push(Symbol {
                name: name.into(),
                kind: sym::STT_FUNC,
                undefined: false,
                location: Some(location),
                size: bytes.len() as u32,
            });
            image.at.insert(location, vec![index]);
            image.names.insert(name.into(), Some(location));
            image.functions.insert(location, index);
            offset += bytes.len() as u32;
        }
        image
    }

    fn run(native: &Image, built: &Image, named: &NamedPairs) -> Result<Vec<(String, Status)>> {
        let bindings = Bindings::new(native, BTreeMap::new(), &[], None)?;
        let found = discover(
            native,
            std::slice::from_ref(built),
            &[Path::new("unit.o")],
            named,
            &bindings,
            &Decoder::new()?,
        )?;
        Ok(found
            .bodies
            .values()
            .map(|s| (s.rebuilt.symbol.to_string(), s.evidence.status))
            .collect())
    }

    #[test]
    fn discovery_respects_class_and_encoded_parameters_and_result() -> Result<()> {
        let code = [0x40, 0xc3];
        let built = image(0, &[("U$_$C_$__$$_OLD$LONGINT$$WORD", &code)]);
        let native = image(
            0x1000,
            &[
                ("U$_$C_$__$$_NEW$LONGINT$$WORD", &code),
                ("V$_$C_$__$$_NEW$LONGINT$$WORD", &code),
                ("U$_$D_$__$$_NEW$LONGINT$$WORD", &code),
                ("U$_$C_$__$$_NEW$WORD$$WORD", &code),
                ("U$_$C_$__$$_NEW$LONGINT$$LONGINT", &code),
            ],
        );
        assert_eq!(
            run(&native, &built, &NamedPairs::new())?,
            [("U$_$C_$__$$_OLD$LONGINT$$WORD".into(), Status::Raw)]
        );
        Ok(())
    }

    #[test]
    fn identical_named_or_unnamed_neighbors_block_a_rename_on_either_side() -> Result<()> {
        let code = [0x40, 0xc3];
        let distinct = [0x48, 0xc3];
        let named = NamedPairs::from([((1, 2), BTreeSet::from([(0, (1, 2))]))]);
        for (second_built, second_native) in
            [(&code, &distinct), (&distinct, &code), (&code, &code)]
        {
            let built = image(0, &[("U_$$_OLD", &code), ("U_$$_KNOWN", second_built)]);
            let native = image(
                0x1000,
                &[("U_$$_NEW", &code), ("U_$$_KNOWN", second_native)],
            );
            for names in [&named, &NamedPairs::new()] {
                assert!(run(&native, &built, names)?.is_empty());
            }
        }
        Ok(())
    }

    #[test]
    fn empty_or_constant_returns_supply_no_independent_identity() -> Result<()> {
        for code in [
            &[0xc3][..],
            &[0xc2, 4, 0],
            &[0xb0, 1, 0xc3],
            &[0x31, 0xc0, 0xc3],
        ] {
            let built = image(0, &[("U_$$_OLD", code)]);
            let native = image(0x1000, &[("U_$$_NEW", code)]);
            assert!(run(&native, &built, &NamedPairs::new())?.is_empty());
        }
        Ok(())
    }

    #[test]
    fn relocation_targets_must_be_verified_and_unresolved_twins_remain_possible() -> Result<()> {
        let call = [0xe8, 0xfc, 0xff, 0xff, 0xff, 0xc3];
        let mut built = image(0, &[("U_$$_OLD", &call)]);
        built.symbols.push(Symbol {
            name: "TARGET".into(),
            kind: sym::STT_NOTYPE,
            undefined: true,
            location: None,
            size: 0,
        });
        let relocation = Reloc {
            r_offset: 1,
            r_sym: 1,
            r_type: R_386_PC32,
            r_addend: None,
        };
        built.relocations.insert((1, 1), relocation);
        let mut native = image(0x1000, &[("U_$$_NEW", &[0xe8, 11, 0, 0, 0, 0xc3])]);
        let named = NamedPairs::new();
        assert!(run(&native, &built, &named)?.is_empty());
        native.names.insert("TARGET".into(), Some((1, 17)));
        assert!(run(&native, &built, &named)?.is_empty());
        native.names.insert("TARGET".into(), Some((1, 16)));
        assert_eq!(
            run(&native, &built, &named)?,
            [("U_$$_OLD".into(), Status::Relocated)]
        );

        let mut twin = image(0, &[("U_$$_OLD", &call), ("U_$$_SECOND", &call)]);
        for name in ["TARGET", "UNKNOWN"] {
            twin.symbols.push(Symbol {
                name: name.into(),
                kind: sym::STT_NOTYPE,
                undefined: true,
                location: None,
                size: 0,
            });
        }
        twin.relocations.insert(
            (1, 1),
            Reloc {
                r_sym: 2,
                ..relocation
            },
        );
        twin.relocations.insert(
            (1, 7),
            Reloc {
                r_offset: 7,
                r_sym: 3,
                ..relocation
            },
        );
        assert!(run(&native, &twin, &named)?.is_empty());
        Ok(())
    }
    fn caller_fixture(case: &str) -> Result<Vec<(String, Status, usize)>> {
        let call = [0xe8, 0xfc, 0xff, 0xff, 0xff];
        let prefix = if case == "operand" {
            vec![0xb8]
        } else {
            vec![]
        };
        let repeat = case == "repeated";
        let mut rebuilt_code = prefix.clone();
        rebuilt_code.extend(call);
        if repeat {
            rebuilt_code.extend(call);
        }
        rebuilt_code.push(0xc3);
        let size = rebuilt_code.len();
        let callee = 3 * size;
        let call_at = |caller: usize, offset: usize, target: usize| {
            (target as i32 - (caller * size + offset + 5) as i32).to_le_bytes()
        };
        let mut native_code = vec![rebuilt_code.clone(); 3];
        for (idx, code) in native_code.iter_mut().enumerate() {
            let p = prefix.len() + 1;
            let target = if case == "conflict" && idx == 2 {
                callee + 2
            } else {
                callee
            };
            code[p..p + 4].copy_from_slice(&call_at(idx, prefix.len(), target));
            if repeat {
                code[p + 5..p + 9].copy_from_slice(&call_at(idx, prefix.len() + 5, target));
            }
            if case == "changed caller" && idx != 0 {
                code[size - 1] = 0x90;
            }
        }
        let names = ["U_$$_FIRST", "U_$$_SECOND", "U_$$_THIRD"];
        let mut rebuilt_funcs: Vec<_> = names
            .iter()
            .map(|&n| (n, rebuilt_code.as_slice()))
            .collect();
        rebuilt_funcs.push(("U$_$C_$__$$_SOURCE$LONGINT", &[0x40, 0xc3]));
        let mut built = image(0, &rebuilt_funcs);
        let mut native_funcs: Vec<_> = names
            .iter()
            .zip(&native_code)
            .map(|(&n, c)| (n, c.as_slice()))
            .collect();
        native_funcs.push(("U$_$C_$__$$_SHIPPED$LONGINT", &[0x48, 0xc3]));
        native_funcs.push(("U$_$C_$__$$_SHIPPED$WORD", &[0xc3]));
        let native = image(0x1000, &native_funcs);
        let mut named = NamedPairs::new();
        for i in 0..3 {
            let base = i * size;
            if !repeat || i == 0 {
                named.insert((1, base as u32), BTreeSet::from([(0, (1, base as u32))]));
            }
            let p = (base + prefix.len() + 1) as u32;
            for offset in if repeat { vec![p, p + 5] } else { vec![p] } {
                built.relocations.insert(
                    (1, offset),
                    Reloc {
                        r_offset: offset as u64,
                        r_type: R_386_PC32,
                        r_sym: 3,
                        r_addend: None,
                    },
                );
            }
        }
        let bindings = Bindings::new(&native, BTreeMap::new(), &[], None)?;
        let found = discover(
            &native,
            std::slice::from_ref(&built),
            &[Path::new("unit.o")],
            &named,
            &bindings,
            &Decoder::new()?,
        )?;
        Ok(found
            .calls
            .values()
            .map(|r| {
                (
                    r.rebuilt.symbol.to_string(),
                    r.callee_comparison.status,
                    r.named_witness_count,
                )
            })
            .collect())
    }

    #[test]
    fn changed_callee_can_be_identified_by_independent_direct_callers() -> Result<()> {
        assert_eq!(
            caller_fixture("distinct")?,
            [("U$_$C_$__$$_SOURCE$LONGINT".into(), Status::Different, 3)]
        );
        Ok(())
    }

    #[test]
    fn conflicting_overloads_and_repeated_sites_are_not_independent_evidence() -> Result<()> {
        for case in ["conflict", "repeated", "changed caller", "operand"] {
            assert!(caller_fixture(case)?.is_empty(), "{case}");
        }
        Ok(())
    }
}
