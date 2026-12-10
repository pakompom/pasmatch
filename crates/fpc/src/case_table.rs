//! FPC emits a smartlink data section for a routine's indexed case dispatch.
use super::*;

pub(super) fn matches(
    pair: &Pair,
    r: &Reloc,
    addend: u32,
    target: u32,
    jump: (&Instruction, u32),
    code: &[Instruction],
) -> bool {
    let (ins, field) = jump;
    if r.r_type != R_386_32
        || addend != 0
        || pair.b.name != pair.n.name
        || ins.mnemonic != "jmp"
        || u32::from(ins.disp_offset) != field
        || !matches!(ins.operands.as_slice(), [op] if op.size == 4 && matches!(op.op_type, X86OperandType::Mem(m) if m.base().0 == 0 && m.index().0 != 0 && m.scale()==4 && m.segment().0==0))
    {
        return false;
    }
    let symbol = &pair.built.symbols[r.r_sym];
    let Some(b) = symbol.location else {
        return false;
    };
    // Several case statements in one function can share a smartlink input.
    // The jump selects one label, but all tables must retain their order and
    // every entry must still name its original instruction.
    let Some(n) = target
        .checked_sub(b.1)
        .and_then(|base| pair.native.location(base))
    else {
        return false;
    };
    let (section, size) = pair.built.section(b);
    if b.1 >= size
        || !b.1.is_multiple_of(4)
        || !numbered_literal(&symbol.name)
        || symbol.kind != sym::STT_OBJECT
        || section.strip_prefix(".data.n_") != Some(pair.b.name.as_str())
        || size < 8
        || !size.is_multiple_of(4)
        || !target.is_multiple_of(4)
        || !pair.built.writable_storage(b, false)
        || !pair.native.writable_storage(n, false)
        || pair.native.section(n).0 != ".data"
        || pair.native.has_fixup(n, size)
        || pair
            .built
            .aliases(b)
            .filter(|s| s.kind == sym::STT_OBJECT)
            .count()
            != 1
    {
        return false;
    }
    let start = (b.0, 0);
    let Some(src) = pair.built.read(start, size) else {
        return false;
    };
    let Some(dst) = pair.native.read(n, size) else {
        return false;
    };
    let function = pair.b.location.unwrap();
    let original = pair.native.address(pair.n.location.unwrap());
    let mut entries = pair.built.relocations.range(start..(b.0, size));
    for offset in (0..size).step_by(4) {
        let Some((&(_, pos), rel)) = entries.next() else {
            return false;
        };
        if pos != offset || rel.r_type != R_386_32 {
            return false;
        }
        let s = &pair.built.symbols[rel.r_sym];
        let Some((section, base)) = s.location else {
            return false;
        };
        if section != function.0 {
            return false;
        }
        let i = offset as usize;
        let addend = rel.r_addend.map_or_else(|| word(&src[i..]), |a| a as u32);
        let Some(arm) = base
            .checked_add(addend)
            .and_then(|v| v.checked_sub(function.1))
        else {
            return false;
        };
        if code.binary_search_by_key(&arm, |i| i.address).is_err()
            || original.checked_add(arm) != Some(word(&dst[i..]))
        {
            return false;
        }
    }
    entries.next().is_none()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_case_requires_every_entry_to_reach_its_corresponding_instruction() -> Result<()> {
        let code = [0xff, 0x24, 0x85, 0, 0, 0, 0, 0xc3, 0xc3];
        let mut object = Image::fixture(&code, &[7, 0, 0, 0, 8, 0, 0, 0], 0);
        object.fixture_storage(".data.n_U_$$_SELECT", false);
        let table = object.fixture_symbol("_$U$_Ld2", sym::STT_OBJECT, (2, 0), 0);
        let next = object.fixture_symbol("_$U$_Ld3", sym::STT_OBJECT, (2, 4), 0);
        let f = object.fixture_symbol("U_$$_SELECT", sym::STT_FUNC, (1, 0), 9);
        for off in [0, 4] {
            object.relocations.insert(
                (2, off),
                Reloc {
                    r_sym: f,
                    r_type: R_386_32,
                    r_offset: off.into(),
                    r_addend: None,
                },
            );
        }
        let decoder = Decoder::new()?;
        let decoded = decoder.decode_prefix(0, &code)?;
        let compare = |label: usize, address, first: u32, second: u32| -> Result<bool> {
            let data = [first.to_le_bytes(), second.to_le_bytes()].concat();
            let mut native = Image::fixture(&code, &data, 0x1000);
            native.fixture_storage(".data", false);
            let n = native.fixture_symbol("U_$$_SELECT", sym::STT_FUNC, (1, 0), 9);
            let bindings = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            let pair = Pair {
                built: &object,
                b: &object.symbols[f],
                native: &native,
                n: &native.symbols[n],
                bindings: &bindings,
            };
            Ok(matches(
                &pair,
                &Reloc {
                    r_sym: label,
                    r_type: R_386_32,
                    ..Default::default()
                },
                0,
                address,
                (&decoded[0], 3),
                &decoded,
            ))
        };
        assert!(compare(table, 0x2000, 0x1007, 0x1008)?);
        assert!(!compare(table, 0x2000, 0x1007, 0x1007)?);
        assert!(!compare(table, 0x2000, 0x1007, 0x1001)?);
        assert!(compare(next, 0x2004, 0x1007, 0x1008)?);
        assert!(!compare(next, 0x2000, 0x1007, 0x1008)?);
        assert!(!compare(next, 0x2004, 0x1008, 0x1008)?);
        Ok(())
    }
}
