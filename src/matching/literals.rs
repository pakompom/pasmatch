//! Infer literal bounds only from proved instruction patterns and ABI contracts.
use super::register_family as family;
use crate::{
    matching::symbols::Symbols,
    native::image::{Image, Import, ImportName},
    native::x86::{Decoder, Instruction},
};
use capstone::arch::x86::{X86Insn::X86_INS_JMP, X86OperandType::*, X86Reg::*};
use std::collections::{BTreeMap, BTreeSet};
/// Reviewed data immediately following the final instruction of a source routine.
pub(super) fn trailing_literals(
    root: &std::path::Path,
    native: &Image,
    ranges: &crate::native::index::NativeRanges,
) -> anyhow::Result<BTreeMap<u32, (u32, Vec<u8>)>> {
    use anyhow::{Context, ensure};
    let mut literals = BTreeMap::new();
    let path = root.join("reference/native_code_evidence.json");
    if !path.try_exists()? {
        return Ok(literals);
    }
    let evidence: serde_json::Value = serde_json::from_slice(&std::fs::read(path)?)?;
    let address = |v: &serde_json::Value| -> anyhow::Result<u32> {
        Ok(u32::from_str_radix(
            v.as_str()
                .context("Expected hexadecimal address")?
                .trim_start_matches("0x"),
            16,
        )?)
    };
    for row in crate::util::array(&evidence, "not_code") {
        let Some(after) = row.get("after_routine") else {
            continue;
        };
        let start = address(after)?;
        let low = address(&row["low"])?;
        let high = address(&row["high"])?;
        let bytes = crate::util::unhex(
            row["bytes"]
                .as_str()
                .context("Missing trailing literal bytes")?,
        )?;
        let chunks = &ranges
            .get(&start)
            .context("Unknown trailing literal owner")?
            .chunks;
        ensure!(
            start < low
                && matches!(chunks.as_slice(), [chunk] if chunk.start == start && chunk.end == low)
                && high > low
                && (high - low) as usize == bytes.len()
                && ranges.contains_key(&high)
                && literal_at(native, low, &bytes)
                && literals.insert(start, (low - start, bytes)).is_none(),
            "Invalid trailing literal at {low:#x}"
        );
    }
    if !literals.is_empty() {
        ensure!(
            evidence["input_sha256"].as_str() == Some(native.file_sha256().as_str()),
            "Trailing literal evidence belongs to a different image"
        );
    }
    Ok(literals)
}

fn literal_at(image: &Image, address: u32, bytes: &[u8]) -> bool {
    image.section(address).is_some_and(|s| {
        s.flags & 0xa0000000 == 0x20000000
            && u64::from(address) + bytes.len() as u64
                <= u64::from(s.address) + u64::from(s.raw_size)
    }) && !image.has_relocation(address.saturating_sub(3), bytes.len() + 3)
        && image.read_exact(address, bytes.len()).ok() == Some(bytes)
}

pub(super) fn trailing_identity(
    symbols: &Symbols,
    image: usize,
    start: u32,
    end: u32,
    limit: u32,
) -> Option<super::Identity> {
    let owner = symbols.native_address(image, start)?;
    let (offset, bytes) = symbols.evidence.trailing_literals.get(&owner)?;
    if start.checked_add(*offset)? != end || !literal_at(symbols.images[image], end, bytes) {
        return None;
    }
    // The native index stops at the end of the instructions. The rebuilt MAP
    // extends to the next symbol and must leave exactly the reviewed data span.
    if (image == 0 && end != limit)
        || (image == 1 && end.checked_add(u32::try_from(bytes.len()).ok()?)? != limit)
    {
        return None;
    }
    Some(super::Identity::TrailingLiteral {
        owner,
        offset: *offset,
    })
}

pub fn bitsets(decoded: &[Instruction], decoder: &Decoder) -> BTreeMap<u32, usize> {
    let targets = targets(decoded);
    let mut widths = BTreeMap::new();
    for seq in decoded.windows(4) {
        let (bound, guard, mask, ins) = (&seq[0], &seq[1], &seq[2], &seq[3]);
        if ins.mnemonic != "bt" || ins.operands.len() != 2 {
            continue;
        }
        let (Mem(memory), Reg(bit)) = (
            ins.operands[0].op_type.clone(),
            ins.operands[1].op_type.clone(),
        ) else {
            continue;
        };
        if memory.base().0 != 0
            || memory.index().0 != 0
            || memory.segment().0 != 0
            || ins.operands[1].size != 4
        {
            continue;
        }
        if bound.mnemonic != "cmp"
            || guard.mnemonic != "ja"
            || mask.mnemonic != "and"
            || seq.windows(2).any(|p| p[0].end() != p[1].address)
            || targets.range(guard.address..ins.end()).next().is_some()
        {
            continue;
        }
        if bound.operands.len() != 2 || mask.operands.len() != 2 {
            continue;
        }
        let (Reg(low), Imm(maximum), Reg(dest), Imm(index_mask)) = (
            bound.operands[0].op_type.clone(),
            bound.operands[1].op_type.clone(),
            mask.operands[0].op_type.clone(),
            mask.operands[1].op_type.clone(),
        ) else {
            continue;
        };
        if dest != bit
            || mask.operands[0].size != 4
            || !matches!(guard.operands[0].op_type.clone(),Imm(a) if a==ins.end() as i64)
        {
            continue;
        }
        let name = decoder.reg_name(bit);
        if !["eax", "ebx", "ecx", "edx"].contains(&name.as_str()) {
            continue;
        }
        let lowname = decoder.reg_name(low);
        if lowname != name && lowname != format!("{}l", name.chars().nth(1).unwrap()) {
            continue;
        }
        if 0 <= maximum
            && maximum <= index_mask
            && index_mask <= 255
            && index_mask & (index_mask + 1) == 0
        {
            widths.insert(ins.address, ((maximum + 8) / 8) as usize);
        }
    }
    widths
}
fn targets(decoded: &[Instruction]) -> BTreeSet<u32> {
    decoded
        .iter()
        .filter(|i| i.jump)
        .flat_map(|i| {
            i.operands.iter().filter_map(|o| {
                if let Imm(a) = o.op_type.clone() {
                    Some(a as u32)
                } else {
                    None
                }
            })
        })
        .collect()
}
fn mentions_register(ins: &Instruction, register: capstone::RegId) -> bool {
    let matches = |r| crate::native::x86::family(r) == crate::native::x86::family(register);
    ins.read.iter().chain(&ins.written).copied().any(matches)
        || ins.operands.iter().any(|op| match op.op_type {
            Reg(r) => matches(r),
            Mem(m) => matches(m.base()) || matches(m.index()),
            _ => false,
        })
}

pub(super) fn leaf_ignores_register(
    call: &Instruction,
    symbols: &Symbols,
    image_id: usize,
    decoder: &Decoder,
    register: capstone::RegId,
) -> bool {
    let Some(Imm(target)) = call.operands.first().map(|o| o.op_type.clone()) else {
        return false;
    };
    let target = target as u32;
    let native = symbols.native_address(image_id, target);
    let Some((native, end)) =
        native.and_then(|n| symbols.evidence.library_ends.get(&n).map(|&end| (n, end)))
    else {
        return false;
    };
    let image = symbols.images[image_id];
    let Ok(bytes) = image.read_exact(target, (end - native) as usize) else {
        return false;
    };
    let Ok(body) = decoder.decode(target, bytes) else {
        return false;
    };
    body.last().is_some_and(|i| i.ret)
        && body.iter().all(|i| {
            !i.call
                && !mentions_register(i, register)
                && (!i.jump
                    || matches!(i.operands.first().map(|o| o.op_type.clone()), Some(Imm(a))
                        if body.binary_search_by_key(&(a as u32), |i| i.address).is_ok()))
        })
}

fn local_instruction(decoded: &[Instruction], address: u32) -> Option<&Instruction> {
    decoded
        .binary_search_by_key(&address, |ins| ins.address)
        .ok()
        .map(|index| &decoded[index])
}

fn physical_call(ins: &Instruction, symbols: &Symbols, image_id: usize) -> Option<u32> {
    let Imm(address) = ins.operands.first()?.op_type else {
        return None;
    };
    if !ins.call {
        return None;
    }
    symbols.native_address(image_id, address as u32)
}

fn string_finally_resume(
    decoded: &[Instruction],
    push: &Instruction,
    symbols: &Symbols,
    image_id: usize,
) -> Option<u32> {
    // Delphi pushes the local continuation after restoring the exception chain.
    // In this leaf cleanup the only call clears an AnsiString through EAX.
    let previous = local_instruction(decoded, push.address.checked_sub(3)?)?;
    if previous.bytes != [0x64, 0x89, 0x10]
        || push.imm_size != 4
        || !symbols.images[image_id].absolute_pointer(push.address + push.imm_offset as u32)
    {
        return None;
    }
    let Imm(resume) = push.operands.first()?.op_type else {
        return None;
    };
    let slot = local_instruction(decoded, push.end())?;
    let call = local_instruction(decoded, slot.end())?;
    let ret = local_instruction(decoded, call.end())?;
    let target = physical_call(call, symbols, image_id)?;
    (slot.mnemonic == "lea"
        && matches!(slot.operands.as_slice(), [dest, source]
            if matches!(dest.op_type, Reg(r) if r.0 as u32 == X86_REG_EAX)
                && matches!(source.op_type, Mem(m) if m.base().0 as u32 == X86_REG_EBP
                    && m.index().0 == 0 && m.segment().0 == 0 && m.disp() < 0))
        && ret.bytes == [0xc3]
        && symbols.evidence.library_ends.contains_key(&target)
        && symbols
            .evidence
            .names
            .get(&target)
            .is_some_and(|name| name.eq_ignore_ascii_case("System.@LStrClr")))
    .then_some(resume as u32)
}

fn copy_source_dead(
    decoded: &[Instruction],
    first: u32,
    symbols: &Symbols,
    image_id: usize,
    decoder: &Decoder,
) -> bool {
    let mut pending = vec![first];
    let mut seen = BTreeSet::new();
    while let Some(address) = pending.pop() {
        if !seen.insert(address) {
            continue;
        }
        let Some(ins) = local_instruction(decoded, address) else {
            return false;
        };
        if ins.bytes == [0x5e]
            || ins.mnemonic == "mov"
                && matches!(ins.operands.as_slice(), [dest, source]
                if dest.size == 4 && matches!(dest.op_type, Reg(r) if r.0 as u32 == X86_REG_ESI)
                    && match source.op_type {
                        Reg(r) => !matches!(r.0 as u32, X86_REG_ESI | X86_REG_SI),
                        Mem(m) => ![m.base(), m.index()].iter().any(|r| matches!(r.0 as u32, X86_REG_ESI | X86_REG_SI)),
                        Imm(_) => true,
                        _ => false,
                    })
        {
            continue;
        }
        if mentions_register(ins, capstone::RegId(X86_REG_ESI as u16))
            || ins.ret
            || ins.call
                && !leaf_ignores_register(
                    ins,
                    symbols,
                    image_id,
                    decoder,
                    capstone::RegId(X86_REG_ESI as u16),
                )
        {
            return false;
        }
        if ins.jump {
            let Some(Imm(target)) = ins.operands.first().map(|op| &op.op_type) else {
                return false;
            };
            pending.push(*target as u32);
            if ins.is(X86_INS_JMP) {
                continue;
            }
        } else if ins.mnemonic == "push"
            && let Some(target) = string_finally_resume(decoded, ins, symbols, image_id)
        {
            pending.push(target);
            continue;
        }
        pending.push(ins.end());
    }
    true
}

fn repeat_width(count: &Instruction, repeat: &Instruction) -> Option<usize> {
    let [0xb9, a, b, c, d] = count.bytes.as_slice() else {
        return None;
    };
    let element = match repeat.bytes.as_slice() {
        [0xf3, 0xa4] => 1,
        [0xf3, 0x66, 0xa5] | [0x66, 0xf3, 0xa5] => 2,
        [0xf3, 0xa5] => 4,
        _ => return None,
    };
    usize::try_from(u32::from_le_bytes([*a, *b, *c, *d]))
        .ok()?
        .checked_mul(element)
        .filter(|width| (1..=65536).contains(width))
}

/// Bound Delphi's forward stack copies by their explicit MOVS instructions.
/// ESI must be restored before another use; intervening calls are accepted only
/// when the complete, independently nominated leaf body never mentions ESI.
/// A REP copy additionally requires an immediate, contiguous ECX byte/word/dword count.
pub fn copies(
    decoded: &[Instruction],
    symbols: &Symbols,
    image_id: usize,
    decoder: &Decoder,
) -> BTreeMap<u32, usize> {
    let image = symbols.images[image_id];
    let mut widths = BTreeMap::new();
    // The Win32 Delphi ABI enters with DF clear. Do not apply that invariant to
    // a routine which changes direction itself, even on a different CFG path.
    if decoded.iter().any(|i| i.mnemonic == "std") {
        return widths;
    }
    let targets = targets(decoded);
    for start in 0..decoded.len() {
        let [load, destination, rest @ ..] = &decoded[start..] else {
            continue;
        };
        if load.bytes.first() != Some(&0xbe)
            || load.operands.len() != 2
            || !image.absolute_pointer(load.address + load.imm_offset as u32)
        {
            continue;
        }
        let Imm(literal) = load.operands[1].op_type else {
            continue;
        };
        let repeat = match rest {
            [count, repeat, ..] => repeat_width(count, repeat).map(|width| (repeat, width)),
            _ => None,
        };
        let stack_destination = destination.bytes == [0x8b, 0xfc]
            || destination.bytes == [0x89, 0xe7]
            || destination.mnemonic == "lea"
                && destination.operands.len() == 2
                && matches!(destination.operands[0].op_type, Reg(r) if r.0 as u32 == X86_REG_EDI)
                && matches!(destination.operands[1].op_type, Mem(m)
                    if m.index().0 == 0 && m.segment().0 == 0 &&
                        (m.base().0 as u32 == X86_REG_ESP && m.disp() >= 0
                            || repeat.is_some() && m.base().0 as u32 == X86_REG_EBP && m.disp() < 0));
        if !stack_destination {
            continue;
        }
        if let Some((repeat, width)) = repeat {
            let literal = literal as u32;
            let enters_copy = |target| (load.address + 1..repeat.end()).contains(&target);
            if decoded[start..start + 4]
                .windows(2)
                .all(|p| p[0].end() == p[1].address)
                && !decoded.iter().any(|ins| {
                    (ins.jump || ins.call)
                        && match ins.operands.first().map(|op| &op.op_type) {
                            Some(Imm(target)) => enters_copy(*target as u32),
                            _ => ins.jump,
                        }
                })
                && image.constant_storage(literal, false)
                && image.read_exact(literal, width).is_ok()
                && !image.has_relocation(literal, width)
                && copy_source_dead(decoded, repeat.end(), symbols, image_id, decoder)
            {
                widths.insert(load.address, width);
            }
            continue;
        }
        let mut width = 0;
        for (offset, ins) in rest.iter().enumerate() {
            match ins.bytes.as_slice() {
                [0xa4] => width += 1,
                [0x66, 0xa5] => width += 2,
                [0xa5] => width += 4,
                _ => {
                    let sequence = &decoded[start..start + offset + 2];
                    let literal = literal as u32;
                    if width > 0
                        && sequence.windows(2).all(|p| p[0].end() == p[1].address)
                        && targets.range(load.address..ins.address).next().is_none()
                        && copy_source_dead(
                            decoded,
                            sequence.last().unwrap().end(),
                            symbols,
                            image_id,
                            decoder,
                        )
                        && image.constant_storage(literal, false)
                        && image.read_exact(literal, width).is_ok()
                        && !image.has_relocation(literal, width)
                    {
                        widths.insert(load.address, width);
                    }
                    break;
                }
            }
        }
    }
    widths
}

fn import_contract(import: Option<&Import>) -> (Vec<(usize, usize)>, Option<usize>) {
    let Some(Import {
        dll,
        name: ImportName::Name(name),
    }) = import
    else {
        return (Vec::new(), None);
    };
    let (indices, count): (&[usize], usize) = match (dll.as_str(), name.as_str()) {
        (
            "kernel32.dll",
            "LoadLibraryA" | "LoadLibraryW" | "GetModuleHandleA" | "GetModuleHandleW",
        ) => (&[0], 1),
        ("kernel32.dll", "OpenEventA") => (&[2], 3),
        ("kernel32.dll", "CreateEventA") => (&[3], 4),
        ("kernel32.dll", "CreateMutexA" | "CreateMutexW") => (&[2], 3),
        ("version.dll", "VerQueryValueA" | "VerQueryValueW") => (&[1], 4),
        ("winmm.dll", "mmioStringToFOURCCA" | "mmioStringToFOURCCW") => (&[0], 2),
        ("user32.dll", "FindWindowA" | "FindWindowW") => (&[0, 1], 2),
        ("user32.dll", "MessageBoxA") => (&[1, 2], 4),
        ("kernel32.dll", "GetProcAddress") => (&[1], 2),
        ("kernel32.dll", "SetEnvironmentVariableA" | "SetEnvironmentVariableW") => (&[0, 1], 2),
        ("kernel32.dll", "GetEnvironmentVariableA" | "GetEnvironmentVariableW") => (&[0], 3),
        ("kernel32.dll", "CopyFileA" | "CopyFileW" | "MoveFileExA" | "MoveFileExW") => (&[0, 1], 3),
        ("kernel32.dll", "FindFirstFileA" | "FindFirstFileW") => (&[0], 2),
        ("kernel32.dll", "GetVolumeInformationA" | "GetVolumeInformationW") => (&[0], 8),
        ("user32.dll", "SetWindowTextA" | "SetWindowTextW") => (&[1], 2),
        ("user32.dll", "CreateWindowExA" | "CreateWindowExW") => (&[1, 2], 12),
        ("user32.dll", "RegisterWindowMessageA" | "RegisterWindowMessageW") => (&[0], 1),
        // Delphi 7 Windows.pas: RegisterClipboardFormatA(PAnsiChar) and
        // RegisterClipboardFormatW(PWideChar), returning UINT with stdcall.
        ("user32.dll", "RegisterClipboardFormatA" | "RegisterClipboardFormatW") => (&[0], 1),
        ("user32.dll", "LoadIconA" | "LoadIconW") => (&[1], 2),
        ("shell32.dll", "ShellExecuteA" | "ShellExecuteW") => (&[1, 2, 3, 4], 6),
        _ => return (Vec::new(), None),
    };
    let width = if name.ends_with('W') { 2 } else { 1 };
    (indices.iter().map(|i| (*i, width)).collect(), Some(count))
}

fn writes_register(ins: &Instruction, register: u32) -> bool {
    let matches_register = |r| crate::native::x86::family(r) == register as usize;
    ins.written.iter().copied().any(matches_register)
        || ins.operands.iter().any(|op| {
            matches!(op.op_type, Reg(r) if matches_register(r))
                && op.access.is_some_and(|access| access.is_writable())
        })
}

fn message_box_forwarding(
    image: &Image,
    address: u32,
    size: usize,
    decoder: &Decoder,
) -> Option<usize> {
    let code = decoder
        .decode(address, image.read_exact(address, size).ok()?)
        .ok()?;
    if code.last()?.bytes != [0xc2, 4, 0] {
        return None;
    }
    let is_move = |ins: &Instruction, a, b| {
        ins.mnemonic == "mov"
            && matches!(ins.operands.as_slice(), [dest, source]
            if matches!(dest.op_type, Reg(r) if r.0 as u32 == a)
                && matches!(source.op_type, Reg(r) if r.0 as u32 == b))
    };
    let saved = code.windows(2).position(|pair| {
        is_move(&pair[0], X86_REG_EDI, X86_REG_ECX) && is_move(&pair[1], X86_REG_ESI, X86_REG_EDX)
    })?;
    if code[..saved].iter().any(|ins| {
        ins.call
            || ins.jump
            || ins.ret
            || writes_register(ins, X86_REG_ECX)
            || writes_register(ins, X86_REG_EDX)
    }) {
        return None;
    }
    let mut forwarding = code.iter().enumerate().filter_map(|(i, ins)| {
        if !ins.call {
            return None;
        }
        let import = match ins.operands.first()?.op_type {
            Imm(a) => image.imported_target(a as u32),
            Mem(m) if m.base().0 == 0 && m.index().0 == 0 && m.segment().0 == 0 => {
                image.imports.get(&(m.disp() as u32))
            }
            _ => None,
        }?;
        match (&*import.dll, &import.name) {
            ("user32.dll", ImportName::Name(name)) if name == "MessageBoxA" => Some((i, 1)),
            ("user32.dll", ImportName::Name(name)) if name == "MessageBoxW" => Some((i, 2)),
            _ => None,
        }
    });
    let (api, width) = forwarding.next()?;
    if forwarding.next().is_some() {
        return None;
    }
    let flags = api.checked_sub(6)?;
    let caption = &code[flags + 1];
    let text = &code[flags + 2];
    let hwnd = &code[flags + 5];
    // Flags, saved Caption and Text, two loads for HWND, then HWND itself.
    // The full method establishes the qualified register calling convention.
    (saved + 2 <= flags
        && code[flags].mnemonic == "push"
        && caption.bytes == [0x57]
        && text.bytes == [0x56]
        && code[flags + 3..flags + 5]
            .iter()
            .all(|i| i.mnemonic == "mov" && writes_register(i, X86_REG_EAX))
        && hwnd.bytes == [0x50]
        && code[saved + 2..api]
            .iter()
            .all(|i| !writes_register(i, X86_REG_ESI) && !writes_register(i, X86_REG_EDI))
        && targets(&code)
            .range(caption.address..code[api].end())
            .next()
            .is_none())
    .then_some(width)
}

fn message_box_contract(symbols: &Symbols, target: u32, decoder: &Decoder) -> Option<usize> {
    const METHOD: &str = "Forms.TApplication.MessageBox";
    if !symbols
        .evidence
        .names
        .get(&target)?
        .eq_ignore_ascii_case(METHOD)
    {
        return None;
    }
    let end = symbols.evidence.library_ends.get(&target)?;
    let size = usize::try_from(end.checked_sub(target)?).ok()?;
    let mut references = symbols
        .linked
        .iter()
        .filter_map(|(&reference, &native)| (native == target).then_some(reference));
    let reference = references.next()?;
    let limit = reference.checked_add(size as u32)?;
    if references.next().is_some()
        || !symbols
            .link_names
            .get(&reference)
            .is_some_and(|n| n.eq_ignore_ascii_case(METHOD))
        || symbols
            .link_names
            .range(reference + 1..limit)
            .next()
            .is_some()
    {
        return None;
    }
    let [native, rebuilt] = symbols.images;
    let width = message_box_forwarding(native, target, size, decoder)?;
    (message_box_forwarding(rebuilt, reference, size, decoder) == Some(width)).then_some(width)
}
fn string_width(
    widths: &mut BTreeMap<u32, usize>,
    producers: &BTreeMap<u32, &Instruction>,
    image: &Image,
    producer: Option<u32>,
    character_width: usize,
) {
    let Some(producer) = producer else { return };
    let ins = producers[&producer];
    let Some(Imm(literal)) = ins.operands.last().map(|o| o.op_type.clone()) else {
        return;
    };
    let literal = literal as u32;
    if !image.constant_storage(literal, true) {
        return;
    }
    let data = image.read(literal, 65536);
    for (index, chunk) in data.chunks_exact(character_width).enumerate() {
        if chunk.iter().all(|b| *b == 0) {
            let size = (index + 1) * character_width;
            if !image.has_relocation(literal, size) {
                widths.insert(producer, size);
            }
            return;
        }
    }
}

fn argument_producer(
    location: &str,
    pending: &BTreeMap<String, u32>,
    stack: &[Option<u32>],
) -> Option<u32> {
    if let Some(offset) = location.strip_prefix('^') {
        let offset = offset.parse::<usize>().ok()?;
        if offset % 4 != 0 {
            return None;
        }
        stack
            .get(stack.len().checked_sub(1 + offset / 4)?)
            .copied()
            .flatten()
    } else {
        pending.get(location).copied()
    }
}

enum DelphiComLiteral {
    DispatchDescriptor,
    InterfaceId,
}

fn delphi_com_literal(symbols: &Symbols, target: u32) -> Option<DelphiComLiteral> {
    if !symbols.evidence.library_ends.contains_key(&target)
        && !symbols.evidence.current_stock_routines.contains(&target)
    {
        return None;
    }
    let name = symbols.evidence.names.get(&target)?;
    if name.eq_ignore_ascii_case("Variants.@DispInvoke") {
        Some(DelphiComLiteral::DispatchDescriptor)
    } else if name.eq_ignore_ascii_case("System.@IntfCast") {
        Some(DelphiComLiteral::InterfaceId)
    } else {
        None
    }
}

fn dispatch_descriptor_width(image: &Image, literal: u32, cleanup: &Instruction) -> Option<usize> {
    // Delphi 7 Variants._DispInvoke receives three fixed stack slots followed by
    // the values described by TCallDesc. Recognize unnamed method/property
    // reads with one-dword Integer (3) and AnsiString ($48) arguments.
    let &[1, count, 0] = image.read(literal, 3) else {
        return None;
    };
    let count = usize::from(count);
    if cleanup.mnemonic != "add"
        || !matches!(cleanup.operands.as_slice(), [dest, size]
            if matches!(dest.op_type, Reg(r) if r.0 as u32 == X86_REG_ESP)
                && matches!(size.op_type, Imm(n) if n == ((3 + count) * 4) as i64))
    {
        return None;
    }
    let data = image.read(literal, 3 + count + 256);
    if !data
        .get(3..3 + count)?
        .iter()
        .all(|kind| matches!(kind, 3 | 0x48))
    {
        return None;
    }
    let name = data.get(3 + count..)?;
    let length = name.iter().position(|&b| b == 0)?;
    if !name
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        || !name[..length]
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return None;
    }
    Some(3 + count + length + 1)
}

// Delphi loads cross-unit procedure variables through a linker cell, then loads
// the current function pointer from the variable before the indirect call.
fn procedure_variable_call(
    decoded: &[Instruction],
    index: usize,
    symbols: &Symbols,
    image_id: usize,
    branches: &BTreeSet<u32>,
) -> Option<u32> {
    let call = &decoded[index];
    let image = symbols.images[image_id];
    let native_variable = |address| {
        let native = symbols.native_address(image_id, address)?;
        symbols
            .evidence
            .procedure_variables
            .contains(&native)
            .then_some(native)
    };
    let plain_memory =
        |memory: &capstone::arch::x86::X86OpMem| memory.segment().0 == 0 && memory.index().0 == 0;
    if let Mem(memory) = call.operands[0].op_type.clone() {
        if plain_memory(&memory)
            && memory.base().0 == 0
            && image.absolute_pointer(call.address + u32::from(call.disp_offset))
        {
            return native_variable(memory.disp() as u32);
        }
        return None;
    }
    let Reg(register) = call.operands[0].op_type else {
        return None;
    };
    let mut load = decoded.get(index.checked_sub(1)?)?;
    if branches.contains(&call.address) || load.end() != call.address {
        return None;
    }
    let source = |ins: &Instruction| {
        if ins.mnemonic != "mov" {
            return None;
        }
        match ins.operands.as_slice() {
            [dst, src] if matches!(dst.op_type, Reg(r) if r == register) => {
                match src.op_type.clone() {
                    Mem(memory) if plain_memory(&memory) => Some(memory),
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let slot = source(load)?;
    if slot.base().0 == 0 {
        return image
            .absolute_pointer(load.address + u32::from(load.disp_offset))
            .then(|| native_variable(slot.disp() as u32))
            .flatten();
    }
    if slot.base() != register || slot.disp() != 0 || branches.contains(&load.address) {
        return None;
    }
    let dereference = load;
    load = decoded.get(index.checked_sub(2)?)?;
    if load.end() != dereference.address {
        return None;
    }
    let cell = source(load)?;
    if cell.base().0 != 0 {
        return None;
    }
    let cell = cell.disp() as u32;
    if !image.absolute_pointer(load.address + u32::from(load.disp_offset))
        || !image.absolute_pointer(cell)
    {
        return None;
    }
    let (native, offset) = *symbols.states[image_id].globals.get(&cell)?;
    (offset == 0 && native_variable(image.u32(cell)?) == Some(native)).then_some(native)
}

pub fn arguments(
    decoded: &[Instruction],
    symbols: &Symbols,
    image_id: usize,
    decoder: &Decoder,
) -> (BTreeMap<u32, usize>, Vec<(u32, u32)>) {
    let image = symbols.images[image_id];
    let targets = targets(decoded);
    let mut calls = BTreeMap::new();
    for (index, ins) in decoded
        .iter()
        .enumerate()
        .filter(|(_, i)| i.call && !i.operands.is_empty())
    {
        let (address, import) = match ins.operands[0].op_type.clone() {
            Imm(a) => (Some(a as u32), image.imported_target(a as u32)),
            Mem(m) if m.base().0 == 0 && m.index().0 == 0 => {
                (None, image.imports.get(&(m.disp() as u32)))
            }
            _ => (None, None),
        };
        let target = address
            .and_then(|a| symbols.native_address(image_id, a))
            .or_else(|| procedure_variable_call(decoded, index, symbols, image_id, &targets));
        let (strings, mut stack_count) = import_contract(import);
        let message_box = target.and_then(|a| message_box_contract(symbols, a, decoder));
        let com_literal = target.and_then(|a| delphi_com_literal(symbols, a));
        if target.is_some_and(|a| {
            symbols.literal_calls.contains(&a) || symbols.evidence.is_short_string_pos(a)
        }) || !strings.is_empty()
            || message_box.is_some()
            || com_literal.is_some()
        {
            if stack_count.is_none()
                && target.is_some_and(|a| symbols.evidence.register_only.contains(&a))
            {
                stack_count = Some(0);
            }
            if message_box.is_some() {
                stack_count = Some(1);
            }
            calls.insert(
                ins.address,
                (target, strings, stack_count, message_box, com_literal),
            );
        }
    }
    let mut widths = BTreeMap::new();
    let mut com_widths = BTreeMap::new();
    if calls.is_empty() {
        return (widths, Vec::new());
    }
    let mut pending: BTreeMap<String, u32> = BTreeMap::new();
    let mut stack: Vec<Option<u32>> = Vec::new();
    let producers = decoded
        .iter()
        .map(|i| (i.address, i))
        .collect::<BTreeMap<_, _>>();
    let mut previous = None;
    let mut count = 0;
    for ins in decoded {
        if targets.contains(&ins.address) || previous != Some(ins.address) {
            pending.clear();
            stack.clear();
            count = 0;
        }
        previous = Some(ins.end());
        if ins.call {
            let mut stack_count = None;
            if let Some((target, strings, slots, message_box, com_literal)) =
                calls.get(&ins.address)
            {
                stack_count = *slots;
                for &(index, width) in strings {
                    string_width(
                        &mut widths,
                        &producers,
                        image,
                        stack.len().checked_sub(1 + index).and_then(|i| stack[i]),
                        width,
                    );
                }
                if let Some(width) = message_box {
                    for register in ["edx", "ecx"] {
                        string_width(
                            &mut widths,
                            &producers,
                            image,
                            pending.get(register).copied(),
                            *width,
                        );
                    }
                }
                if let Some(kind) = com_literal {
                    let location = match kind {
                        DelphiComLiteral::DispatchDescriptor => "^8",
                        DelphiComLiteral::InterfaceId => "ecx",
                    };
                    if let Some(producer) = argument_producer(location, &pending, &stack)
                        && let Some(Imm(literal)) = producers[&producer]
                            .operands
                            .last()
                            .map(|o| o.op_type.clone())
                    {
                        let literal = literal as u32;
                        let width = match kind {
                            DelphiComLiteral::DispatchDescriptor => {
                                local_instruction(decoded, ins.end()).and_then(|cleanup| {
                                    dispatch_descriptor_width(image, literal, cleanup)
                                })
                            }
                            DelphiComLiteral::InterfaceId => Some(16),
                        };
                        if let Some(width) = width
                            && image.constant_storage(literal, true)
                            && image.read_exact(literal, width).is_ok()
                            && !image.has_relocation(literal, width)
                        {
                            com_widths.insert(producer, width);
                        }
                    }
                }
                if let Some(target) = target {
                    if let Some(strings) = symbols.evidence.strings.get(target) {
                        for (reg, &width) in strings {
                            string_width(
                                &mut widths,
                                &producers,
                                image,
                                argument_producer(reg, &pending, &stack),
                                width,
                            );
                        }
                    }
                    if let Some(literals) = symbols.evidence.literals.get(target) {
                        for (reg, &width) in literals {
                            if let Some(producer) = argument_producer(reg, &pending, &stack) {
                                widths.insert(producer, width);
                            }
                        }
                    }
                    let short_arguments: &[&str] = if symbols.evidence.is_short_string_pos(*target)
                    {
                        &["eax", "edx"]
                    } else if symbols.short_copies.contains(target)
                        || symbols.short_comparisons.contains(target) && count == 3
                    {
                        &["edx"]
                    } else {
                        &[]
                    };
                    for &register in short_arguments {
                        let Some(&producer) = pending.get(register) else {
                            continue;
                        };
                        let Some(Imm(literal)) = producers[&producer]
                            .operands
                            .last()
                            .map(|op| op.op_type.clone())
                        else {
                            continue;
                        };
                        let literal = literal as u32;
                        if image.constant_storage(literal, true)
                            && let Some(&n) = image.read(literal, 1).first()
                        {
                            let size = usize::from(n) + 1;
                            if image.read_exact(literal, size).is_ok()
                                && !image.has_relocation(literal, size)
                            {
                                widths.insert(producer, size);
                            }
                        }
                    }
                }
            }
            pending.clear();
            if let Some(n) = stack_count.filter(|n| *n <= stack.len()) {
                stack.truncate(stack.len() - n);
            } else {
                stack.clear();
            }
            count = 0;
            continue;
        }
        if ins.jump || ins.ret {
            pending.clear();
            stack.clear();
            count = 0;
            continue;
        }
        let written = ins
            .written
            .iter()
            .copied()
            .chain(ins.operands.iter().filter_map(|o| {
                if o.access.is_some_and(|a| a.is_writable())
                    && let Reg(r) = o.op_type
                {
                    return Some(r);
                }
                None
            }))
            .map(|r| family(decoder, r))
            .collect::<BTreeSet<_>>();
        if ins.mnemonic == "push" && ins.operands[0].size == 4 {
            let producer = match ins.operands[0].op_type.clone() {
                Imm(_) if image.absolute_pointer(ins.address + ins.imm_offset as u32) => {
                    Some(ins.address)
                }
                Reg(r) => pending.get(&family(decoder, r)).copied(),
                _ => None,
            };
            stack.push(producer);
        } else if written.contains("esp") {
            stack.clear();
        }
        if ins.operands.iter().any(|o| {
            o.access.is_some_and(|a| a.is_writable())
                && matches!(o.op_type, Mem(m) if m.base().0 as u32 == X86_REG_ESP
                    || m.index().0 as u32 == X86_REG_ESP)
        }) {
            stack.clear();
        }
        let previous_count = count;
        if written.contains("eax") || written.contains("ecx") {
            count = 0;
        }
        if let Some(Reg(reg)) = ins.operands.first().map(|o| o.op_type.clone()) {
            let dest = decoder.reg_name(reg);
            let other = ins.operands.get(1);
            if ins.mnemonic=="xor"&&dest=="ecx"&&other.is_some_and(|o|o.op_type.clone()==Reg(reg)){count=1;}
            else if ["mov","movzx"].contains(&ins.mnemonic.as_str())&&ins.operands.len()==2&&other.is_some_and(|o|o.size==1&&matches!(o.op_type.clone(),Mem(m) if m.base().0 as u32==X86_REG_EAX&&m.index().0==0&&m.disp()==0&&m.segment().0==0))&& (ins.mnemonic=="movzx"&&dest=="ecx"||ins.mnemonic=="mov"&&dest=="cl"&&previous_count==1){count=2;}
            else if ins.mnemonic=="inc"&&dest=="ecx"&&previous_count==2{count=3;}
        }
        for reg in written {
            pending.remove(&reg);
        }
        if ins.mnemonic == "mov"
            && ins.operands.len() == 2
            && ins.operands[0].size == 4
            && image.absolute_pointer(ins.address + ins.imm_offset as u32)
            && let (Reg(reg), Imm(_)) = (
                ins.operands[0].op_type.clone(),
                ins.operands[1].op_type.clone(),
            )
        {
            pending.insert(family(decoder, reg), ins.address);
        }
    }
    let mut known: BTreeMap<u32, BTreeSet<usize>> = BTreeMap::new();
    let mut origins = BTreeMap::new();
    let mut aliases = Vec::new();
    for (&producer, &width) in &widths {
        if let Imm(literal) = producers[&producer]
            .operands
            .last()
            .unwrap()
            .op_type
            .clone()
        {
            known.entry(literal as u32).or_default().insert(width);
            origins.entry(literal as u32).or_insert(producer);
        }
    }
    for ins in decoded {
        if let Some(Imm(literal)) = ins.operands.last().map(|o| o.op_type.clone()) {
            let literal = literal as u32;
            if image.absolute_pointer(ins.address + ins.imm_offset as u32)
                && !widths.contains_key(&ins.address)
                && let Some(sizes) = known.get(&literal).filter(|v| v.len() == 1)
            {
                widths.insert(ins.address, *sizes.first().unwrap());
                let origin = producers[&origins[&literal]];
                aliases.push((
                    ins.address + ins.imm_offset as u32,
                    origin.address + origin.imm_offset as u32,
                ));
            }
        }
    }
    // The COM payload widths are established only at their typed call sites.
    widths.extend(com_widths);
    (widths, aliases)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::matching::{ExactBody, function};
    use anyhow::Result;

    struct WindowCall {
        image: Image,
        end: u32,
        class_load: u32,
        class_push: u32,
        title_push: u32,
        opaque_push: u32,
    }

    fn window_call(base: u32, wide: bool, opaque: bool, direct: bool) -> WindowCall {
        let mut data = vec![0xb8];
        data.extend((base + 0x80).to_le_bytes());
        let mut relocations = vec![base + 1];
        let opaque_push = base + data.len() as u32;
        for index in (3..12).rev() {
            if index == 11 && opaque {
                relocations.push(base + data.len() as u32 + 1);
                data.push(0x68);
                data.extend((base + 0xc0).to_le_bytes());
            } else {
                data.extend([0x6a, 0]);
            }
        }
        let title_push = base + data.len() as u32;
        relocations.push(title_push + 1);
        data.push(0x68);
        data.extend((base + 0xa0).to_le_bytes());
        let class_push = base + data.len() as u32;
        relocations.push(class_push + 1);
        data.push(0x68);
        data.extend((base + 0x80).to_le_bytes());
        data.extend([0x6a, 0]);
        if direct {
            data.push(0xe8);
            data.extend((0xe0 - data.len() as u32 - 4).to_le_bytes());
        } else {
            data.extend([0xff, 0x15]);
            relocations.push(base + data.len() as u32);
            data.extend((base + 0xf0).to_le_bytes());
        }
        data.push(0xc3);
        let end = base + data.len() as u32;
        for (offset, value) in [(0x80, "WindowClass"), (0xa0, "Example")] {
            data.resize(offset, 0);
            if wide {
                data.extend(value.encode_utf16().chain([0]).flat_map(u16::to_le_bytes));
            } else {
                data.extend(value.bytes().chain([0]));
            }
        }
        data.resize(0xc0, 0);
        data.extend(b"Opaque argument\0");
        if direct {
            data.resize(0xe0, 0);
            data.extend([0xff, 0x25]);
            relocations.push(base + 0xe2);
            data.extend((base + 0xf0).to_le_bytes());
        }
        data.resize(0xf4, 0);
        let mut image = Image::fixture(base, data, relocations);
        image.imports.insert(
            base + 0xf0,
            Import {
                dll: "user32.dll".into(),
                name: ImportName::Name(
                    if wide {
                        "CreateWindowExW"
                    } else {
                        "CreateWindowExA"
                    }
                    .into(),
                ),
            },
        );
        WindowCall {
            image,
            end,
            class_load: base,
            class_push,
            title_push,
            opaque_push,
        }
    }

    fn symbols<'a>(native: &'a Image, rebuilt: &'a Image) -> Symbols<'a> {
        Symbols::fixture(native, rebuilt)
    }

    #[test]
    fn indirect_string_contract_requires_the_declared_slot_and_uninterrupted_loads() -> Result<()> {
        let mut bytes = vec![
            0x68, 0x20, 0x10, 0, 0, 0xa1, 0x28, 0x10, 0, 0, 0x8b, 0x00, 0xff, 0xd0, 0x59, 0xc3,
        ];
        bytes.resize(0x20, 0);
        bytes.extend(b"Name\0");
        bytes.resize(0x28, 0);
        bytes.extend(0x1030u32.to_le_bytes());
        bytes.resize(0x34, 0);
        let image = Image::fixture(0x1000, bytes, vec![0x1001, 0x1006, 0x1028]);
        let mut symbols = symbols(&image, &image);
        let variable = 0x1030;
        symbols.evidence.procedure_variables.insert(variable);
        symbols
            .evidence
            .strings
            .insert(variable, [("^0".into(), 1)].into());
        symbols.literal_calls.insert(variable);
        symbols.states[0].globals.insert(0x1028, (variable, 0));
        let decoder = Decoder::new()?;
        let code = decoder.decode(0x1000, image.read_exact(0x1000, 16)?)?;
        assert_eq!(
            arguments(&code, &symbols, 0, &decoder).0.get(&0x1000),
            Some(&5)
        );
        assert_eq!(
            procedure_variable_call(&code, 3, &symbols, 0, &[0x100a].into()),
            None
        );
        symbols.states[0].globals.insert(0x1028, (variable, 4));
        assert!(arguments(&code, &symbols, 0, &decoder).0.is_empty());
        Ok(())
    }

    #[test]
    fn trailing_literal_requires_the_same_relocated_reference_bytes_and_position() -> Result<()> {
        let fixture = |base: u32, pointer: u32, tail: &[u8], relocated: bool| {
            let mut code = vec![0xb9];
            code.extend((base + pointer).to_le_bytes());
            code.push(0xc3);
            code.extend(tail);
            Image::fixture(base, code, if relocated { vec![base + 1] } else { vec![] })
        };
        let native = fixture(0x1000, 6, &[0; 2], true);
        let decoder = Decoder::new()?;
        let check = |other: Image, limit| -> Result<bool> {
            let mut symbols = symbols(&native, &other);
            symbols.linked.insert(0x2000, 0x1000);
            symbols
                .evidence
                .trailing_literals
                .insert(0x1000, (6, vec![0; 2]));
            let a = function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, true)?;
            let b = function(1, 0x2000, &[(0x2000, limit)], &symbols, &decoder, true)?;
            Ok(crate::matching::compare("trailing", &a, &b).exact)
        };
        assert!(check(fixture(0x2000, 6, &[0; 2], true), 0x2008)?);
        assert!(!check(fixture(0x2000, 6, &[0, 1], true), 0x2008)?);
        assert!(!check(fixture(0x2000, 7, &[0; 2], true), 0x2008)?);
        assert!(!check(fixture(0x2000, 6, &[0; 2], false), 0x2008)?);
        assert!(!check(fixture(0x2000, 6, &[0; 3], true), 0x2009)?);
        Ok(())
    }

    fn inline_copy(base: u32, tail: &[u8]) -> (Image, u32, u32) {
        let mut bytes = vec![0x83, 0xec, 0x08, 0x56, 0xbe]; // reserve stack, save ESI
        bytes.extend((base + 0x80).to_le_bytes());
        bytes.extend([0x8d, 0x7c, 0x24, 0x04]); // LEA EDI,[ESP+4]
        bytes.extend(tail);
        bytes.extend([0x5e, 0x83, 0xc4, 0x08, 0xc3]);
        let end = base + bytes.len() as u32;
        bytes.resize(0x80, 0);
        bytes.extend([1, 2, 3, 4, 5, 6, 7, 8]);
        (Image::fixture(base, bytes, vec![base + 5]), end, base + 4)
    }

    fn delphi_com_call(
        base: u32,
        descriptor: bool,
        correct_slot: bool,
        data: &[u8],
        cleanup: u8,
    ) -> (Image, u32, u32) {
        let target = base + 0x80;
        let literal = base + 0xa0;
        let mut bytes = Vec::new();
        if descriptor {
            bytes.extend([0x6a, 7]); // Method Integer argument.
            if !correct_slot {
                bytes.extend([0x6a, 0]);
            }
        }
        let producer = base + bytes.len() as u32;
        bytes.push(if descriptor {
            0x68 // PUSH descriptor.
        } else if correct_slot {
            0xb9 // MOV ECX, IID.
        } else {
            0xba // MOV EDX, IID.
        });
        bytes.extend(literal.to_le_bytes());
        if descriptor {
            if correct_slot {
                bytes.extend([0x8d, 0x45, 0xe8, 0x50]); // LEA EAX,[EBP-24]; PUSH EAX.
            }
            bytes.extend([0x8d, 0x45, 0xa4, 0x50]); // LEA EAX,[EBP-92]; PUSH EAX.
        }
        bytes.push(0xe8);
        bytes.extend((target - base - bytes.len() as u32 - 4).to_le_bytes());
        if descriptor {
            bytes.extend([0x83, 0xc4, cleanup]);
        }
        bytes.push(0xc3);
        let end = base + bytes.len() as u32;
        bytes.resize(0x80, 0);
        bytes.push(0xc3);
        bytes.resize(0xa0, 0);
        bytes.extend(data);
        (
            Image::fixture(base, bytes, vec![producer + 1]),
            end,
            producer,
        )
    }

    #[test]
    fn delphi_com_literal_requires_proved_callee_slot_and_payload_bounds() -> Result<()> {
        let decoder = Decoder::new()?;
        for (descriptor, name, data) in [
            (
                true,
                "Variants.@DispInvoke",
                &b"\x01\x01\x00\x03Update\0"[..],
            ),
            (false, "System.@IntfCast", &[0x35; 16][..]),
        ] {
            for fault in 0..7 {
                if fault == 5 && !descriptor {
                    continue;
                }
                let payload = if fault == 4 {
                    &data[..data.len() - 1]
                } else {
                    data
                };
                let (image, end, producer) = delphi_com_call(
                    0x1000,
                    descriptor,
                    fault != 1,
                    payload,
                    if fault == 5 { 12 } else { 16 },
                );
                let mut symbols = symbols(&image, &image);
                symbols.evidence.names.insert(
                    0x1080,
                    if fault == 2 { "System.@IntfCopy" } else { name }.into(),
                );
                if fault == 6 {
                    symbols.evidence.current_stock_routines.insert(0x1080);
                } else if fault != 3 {
                    symbols.evidence.library_ends.insert(0x1080, 0x1081);
                }
                let decoded =
                    decoder.decode(0x1000, image.read(0x1000, (end - 0x1000) as usize))?;
                let (widths, _) = arguments(&decoded, &symbols, 0, &decoder);
                assert_eq!(
                    widths.get(&producer).copied(),
                    (fault == 0 || fault == 6).then_some(data.len()),
                    "{name}, fault {fault}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn delphi_com_literal_exact_proof_compares_the_entire_payload() -> Result<()> {
        let decoder = Decoder::new()?;
        for (descriptor, name, data) in [
            (
                true,
                "Variants.@DispInvoke",
                &b"\x01\x01\x00\x03Update\0"[..],
            ),
            (false, "System.@IntfCast", &[0x35; 16][..]),
        ] {
            let (native, end, _) = delphi_com_call(0x1000, descriptor, true, data, 16);
            for changed in [false, true] {
                let mut payload = data.to_vec();
                if changed {
                    // Change an identifier character or the final GUID octet.
                    let index = payload.len() - if descriptor { 2 } else { 1 };
                    payload[index] ^= 1;
                }
                let (rebuilt, rebuilt_end, _) =
                    delphi_com_call(0x2000, descriptor, true, &payload, 16);
                let mut symbols = symbols(&native, &rebuilt);
                symbols.evidence.names.insert(0x1080, name.into());
                symbols.evidence.library_ends.insert(0x1080, 0x1081);
                symbols.linked.insert(0x2080, 0x1080);
                let body = function(0, 0x1000, &[(0x1000, end)], &symbols, &decoder, false)?;
                let proof = ExactBody::from_function(&body)
                    .expect("the verified Delphi call proves the literal width");
                assert_eq!(
                    proof
                        .compare(name, 0x1000, 0x2000, rebuilt_end, &symbols)
                        .is_some(),
                    !changed,
                    "{name}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn move_file_ex_identifies_both_filenames_and_the_flag_argument() {
        for (name, width) in [("MoveFileExA", 1), ("MoveFileExW", 2)] {
            let import = Import {
                dll: "kernel32.dll".into(),
                name: ImportName::Name(name.into()),
            };
            assert_eq!(
                import_contract(Some(&import)),
                (vec![(0, width), (1, width)], Some(3))
            );
        }
    }

    #[test]
    fn clipboard_registration_compares_the_complete_ansi_or_wide_name() -> Result<()> {
        let make = |base: u32, wide: bool, changed: bool, dump: bool| {
            let mut data = vec![0x68];
            data.extend((base + 0x80).to_le_bytes());
            data.extend([0xff, 0x15]);
            data.extend((base + 0x40).to_le_bytes());
            data.push(0xc3);
            data.resize(0x80, 0);
            let mut name = b"Delphi Components".to_vec();
            if changed {
                *name.last_mut().unwrap() = b'X';
            }
            name.push(0);
            for byte in name {
                data.push(byte);
                if wide {
                    data.push(0);
                }
            }
            let mut image = if dump {
                Image::fixture_memory_dump(base, data)
            } else {
                Image::fixture(base, data, vec![base + 1, base + 7])
            };
            image.imports.insert(
                base + 0x40,
                Import {
                    dll: "user32.dll".into(),
                    name: ImportName::Name(
                        if wide {
                            "RegisterClipboardFormatW"
                        } else {
                            "RegisterClipboardFormatA"
                        }
                        .into(),
                    ),
                },
            );
            image
        };
        let decoder = Decoder::new()?;
        for wide in [false, true] {
            let native = make(0x1000, wide, false, true);
            for changed in [false, true] {
                let rebuilt = make(0x2000, wide, changed, false);
                let symbols = symbols(&native, &rebuilt);
                let body = function(0, 0x1000, &[(0x1000, 0x100c)], &symbols, &decoder, false)?;
                let proof = ExactBody::from_function(&body)
                    .expect("documented API argument proves the complete NUL-terminated name");
                assert_eq!(
                    proof
                        .compare("RegisterClipboardFormat", 0x1000, 0x2000, 0x200c, &symbols)
                        .is_some(),
                    !changed,
                    "wide={wide}, changed={changed}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn fixed_inline_copy_proves_the_complete_read_width() -> Result<()> {
        let decoder = Decoder::new()?;
        for (tail, width) in [(vec![0xa5, 0xa4], 5), (vec![0xa5, 0x66, 0xa5, 0xa4], 7)] {
            let (image, end, load) = inline_copy(0x1000, &tail);
            let decoded = decoder.decode(0x1000, image.read(0x1000, (end - 0x1000) as usize))?;
            assert_eq!(
                copies(&decoded, &symbols(&image, &image), 0, &decoder),
                BTreeMap::from([(load, width)])
            );
        }
        Ok(())
    }

    #[test]
    fn fixed_inline_copy_exact_proof_checks_every_copied_byte() -> Result<()> {
        let decoder = Decoder::new()?;
        let (native, native_end, _) = inline_copy(0x1000, &[0xa5, 0xa4]);
        for changed_offset in [None, Some(0x80), Some(0x84), Some(0x85)] {
            let (rebuilt, rebuilt_end, _) = inline_copy(0x2000, &[0xa5, 0xa4]);
            let mut bytes = rebuilt.read(0x2000, 0x88).to_vec();
            if let Some(offset) = changed_offset {
                bytes[offset] ^= 0x80;
            }
            let rebuilt = Image::fixture(0x2000, bytes, rebuilt.relocations);
            let symbols = symbols(&native, &rebuilt);
            let body = function(
                0,
                0x1000,
                &[(0x1000, native_end)],
                &symbols,
                &decoder,
                false,
            )?;
            let proof = ExactBody::from_function(&body)
                .expect("fixed copy instructions prove the inline literal bounds");
            assert_eq!(
                proof
                    .compare("Copy", 0x1000, 0x2000, rebuilt_end, &symbols)
                    .is_some(),
                matches!(changed_offset, None | Some(0x85))
            );
        }
        Ok(())
    }

    #[test]
    fn fixed_inline_copy_rejects_unproved_sequences_and_storage() -> Result<()> {
        let decoder = Decoder::new()?;
        for fault in 0..8 {
            let tail: &[u8] = match fault {
                0 => &[0xf3, 0xa5],       // REP count is unknown
                1 => &[0xa5, 0x90, 0xa4], // interrupted sequence
                2 => &[0xfd, 0xa5, 0xa4], // reverse direction
                _ => &[0xa5, 0xa4],
            };
            let (mut image, end, _) = inline_copy(0x1000, tail);
            match fault {
                3 => image.relocations.clear(),
                4 => image.sections[0].flags = 0xc0000040,
                5 => image.relocations.push(0x1084),
                6 => {
                    image = Image::fixture(
                        0x1000,
                        image.read(0x1000, 0x84).to_vec(),
                        image.relocations.clone(),
                    );
                }
                7 => {
                    // An alternative path enters at MOVSB without the load.
                    let mut bytes = image.read(0x1000, 0x88).to_vec();
                    bytes[0x40..0x42].copy_from_slice(&[0xeb, 0xcc]);
                    image = Image::fixture(0x1000, bytes, image.relocations);
                }
                _ => {}
            }
            let mut decoded =
                decoder.decode(0x1000, image.read(0x1000, (end - 0x1000) as usize))?;
            if fault == 7 {
                decoded.extend(decoder.decode(0x1040, image.read(0x1040, 2))?);
            }
            assert!(
                copies(&decoded, &symbols(&image, &image), 0, &decoder).is_empty(),
                "fault {fault}"
            );
        }
        Ok(())
    }

    #[test]
    fn fixed_inline_copy_tail_requires_source_restoration_and_a_proved_leaf_call() -> Result<()> {
        let decoder = Decoder::new()?;
        for fault in 0..6 {
            // The final copy can leave ESI live until the common epilogue.
            let mut tail = vec![0xa5, 0xa4, 0xe8, 0x3c, 0, 0, 0];
            if fault == 3 {
                tail.extend([0x8b, 0xd6]); // MOV EDX,ESI escapes the source pointer.
            }
            if fault == 4 {
                tail.push(0xc3); // Return before restoring ESI.
            }
            let (image, end, load) = inline_copy(0x1000, &tail);
            let mut bytes = image.read(0x1000, 0x88).to_vec();
            let leaf: &[u8] = match fault {
                2 => &[0x8b, 0x06, 0xc3], // MOV EAX,[ESI]; RET
                5 => &[0xff, 0xd0, 0xc3], // Unbounded nested call.
                _ => &[0xc3],
            };
            bytes[0x50..0x50 + leaf.len()].copy_from_slice(leaf);
            let image = Image::fixture(0x1000, bytes, image.relocations);
            let mut symbols = symbols(&image, &image);
            if fault != 1 {
                symbols
                    .evidence
                    .library_ends
                    .insert(0x1050, 0x1050 + leaf.len() as u32);
            }
            let decoded = decoder.decode(0x1000, image.read(0x1000, (end - 0x1000) as usize))?;
            let widths = copies(&decoded, &symbols, 0, &decoder);
            assert_eq!(
                widths.get(&load),
                (fault == 0).then_some(&5),
                "fault {fault}"
            );
        }
        Ok(())
    }

    #[test]
    fn counted_stack_copy_requires_the_entire_payload_and_all_live_paths() -> Result<()> {
        let decoder = Decoder::new()?;
        let counted = [0xb9, 2, 0, 0, 0, 0xf3, 0xa5]; // ECX := 2; REP MOVSD
        let (native, end, load) = inline_copy(0x1000, &counted);
        let decoded = decoder.decode(0x1000, native.read(0x1000, (end - 0x1000) as usize))?;
        assert_eq!(
            copies(&decoded, &symbols(&native, &native), 0, &decoder),
            BTreeMap::from([(load, 8)])
        );
        let (rebuilt, rebuilt_end, _) = inline_copy(0x2000, &counted);
        let mut bytes = rebuilt.read(0x2000, 0x88).to_vec();
        bytes[0x87] ^= 0x80;
        let changed = Image::fixture(0x2000, bytes, rebuilt.relocations.clone());
        let context = symbols(&native, &changed);
        let body = function(0, 0x1000, &[(0x1000, end)], &context, &decoder, false)?;
        let proof = ExactBody::from_function(&body).expect("fixed REP count proves eight bytes");
        assert!(
            proof
                .compare("CountedCopy", 0x1000, 0x2000, rebuilt_end, &context)
                .is_none()
        );
        assert!(
            proof
                .compare(
                    "CountedCopy",
                    0x1000,
                    0x2000,
                    rebuilt_end,
                    &symbols(&native, &rebuilt)
                )
                .is_some()
        );

        for (tail, expected) in [
            (vec![0x75, 2, 0x90, 0x90], true),
            (vec![0x75, 2, 0x8b, 0xc6], false),
        ] {
            let (image, end, load) =
                inline_copy(0x1000, &[counted.as_slice(), tail.as_slice()].concat());
            let decoded = decoder.decode(0x1000, image.read(0x1000, (end - 0x1000) as usize))?;
            assert_eq!(
                copies(&decoded, &symbols(&image, &image), 0, &decoder).contains_key(&load),
                expected
            );
        }
        Ok(())
    }

    #[test]
    fn counted_copy_requires_proved_finally_continuation_and_runtime_contract() -> Result<()> {
        let decoder = Decoder::new()?;
        let mut tail = vec![0xb9, 2, 0, 0, 0, 0xf3, 0xa5, 0x64, 0x89, 0x10, 0x68];
        let continuation = 0x1025u32;
        tail.extend(continuation.to_le_bytes());
        tail.extend([0x8d, 0x45, 0xfc, 0xe8]); // LEA EAX,[EBP-4]; CALL System.@LStrClr
        tail.extend((0x1060u32 - 0x1024).to_le_bytes());
        tail.push(0xc3);
        let (image, end, load) = inline_copy(0x1000, &tail);
        let mut relocations = image.relocations.clone();
        relocations.push(0x1018);
        let image = Image::fixture(0x1000, image.read(0x1000, 0x88).to_vec(), relocations);
        let mut context = symbols(&image, &image);
        let decoded = decoder.decode(0x1000, image.read(0x1000, (end - 0x1000) as usize))?;
        assert!(!copies(&decoded, &context, 0, &decoder).contains_key(&load));
        context
            .evidence
            .names
            .insert(0x1060, "System.@LStrClr".into());
        context.evidence.library_ends.insert(0x1060, 0x1061);
        assert_eq!(copies(&decoded, &context, 0, &decoder).get(&load), Some(&8));
        Ok(())
    }

    fn message_box_fixture(base: u32, api: &str, changed: bool) -> (Image, u32, u32) {
        let mut code = vec![0x6a, 4, 0xb9]; // Push flags; mov ECX, Caption
        code.extend((base + 0xa0).to_le_bytes());
        code.push(0xe8);
        code.extend((0x40u32 - code.len() as u32 - 4).to_le_bytes());
        code.push(0xc3);
        let caller_end = base + code.len() as u32;
        code.resize(0x40, 0);
        code.extend([
            0x55, 0x8b, 0xec, 0x56, 0x57, 0x8b, 0xf9, 0x8b, 0xf2, // save Caption and Text
            0xff, 0x75, 0x08, 0x57, 0x56, 0x8b, 0x45, 0xfc, 0x8b, 0x40, 0x30, 0x50, 0xff, 0x15,
        ]);
        let iat_reference = base + code.len() as u32;
        code.extend((base + 0x90).to_le_bytes());
        code.extend([0x5f, 0x5e, 0x5d, 0xc2, 4, 0]);
        let method_end = base + code.len() as u32;
        code.resize(0xa0, 0);
        code.extend(if changed {
            b"Caption Z\0"
        } else {
            b"Caption A\0"
        });
        let mut image = Image::fixture(base, code, vec![base + 3, iat_reference]);
        image.imports.insert(
            base + 0x90,
            Import {
                dll: "user32.dll".into(),
                name: ImportName::Name(api.into()),
            },
        );
        (image, caller_end, method_end)
    }

    #[test]
    fn vcl_message_box_proves_typed_caption_through_the_actual_import() -> Result<()> {
        let decoder = Decoder::new()?;
        let (native, end, callee_end) = message_box_fixture(0x1000, "MessageBoxA", false);
        for (api, changed, owner, expected) in [
            ("MessageBoxA", false, "Forms", true),
            ("MessageBoxA", true, "Forms", false),
            ("MessageBoxW", false, "Forms", false),
            ("MessageBoxA", false, "Other", false),
        ] {
            let (rebuilt, rebuilt_end, _) = message_box_fixture(0x2000, api, changed);
            let mut context = symbols(&native, &rebuilt);
            let name = format!("{owner}.TApplication.MessageBox");
            context.evidence.names.insert(0x1040, name.clone());
            context.evidence.library_ends.insert(0x1040, callee_end);
            context.linked.insert(0x2040, 0x1040);
            context.link_names.insert(0x2040, name);
            let body = function(0, 0x1000, &[(0x1000, end)], &context, &decoder, false)?;
            let exact = ExactBody::from_function(&body)
                .and_then(|proof| {
                    proof.compare("MessageBox caller", 0x1000, 0x2000, rebuilt_end, &context)
                })
                .is_some();
            assert_eq!(
                exact, expected,
                "api={api}, changed={changed}, owner={owner}"
            );
        }
        Ok(())
    }

    fn stack_set_call(base: u32, overwrite: bool) -> (Image, u32, u32) {
        let mut bytes = vec![0x6a, 70, 0x68]; // Amount, then a by-value set pointer.
        bytes.extend((base + 0xc0).to_le_bytes());
        bytes.extend([0x6a, 0x1f, 0xe8]); // OwnerMask; call GetPlayer (RET 0).
        bytes.extend((0x80u32 - bytes.len() as u32 - 4).to_le_bytes());
        if overwrite {
            bytes.extend([0x89, 0x44, 0x24, 0x04]); // Overwrite the set-pointer slot.
        }
        bytes.extend([0xb1, 1, 0x33, 0xd2, 0xe8]);
        bytes.extend((0x90u32 - bytes.len() as u32 - 4).to_le_bytes());
        bytes.push(0xc3);
        let end = base + bytes.len() as u32;
        bytes.resize(0xc0, 0);
        bytes.extend([1, 2, 3, 4, 5]);
        (Image::fixture(base, bytes, vec![base + 3]), end, base + 2)
    }

    #[test]
    fn stack_set_literal_requires_typed_slot_and_known_intervening_stack_effect() -> Result<()> {
        let decoder = Decoder::new()?;
        for fault in 0..5 {
            let (image, end, push) = stack_set_call(0x1000, fault == 3);
            let mut symbols = symbols(&image, &image);
            symbols.literal_calls.insert(0x1090);
            if fault != 1 {
                symbols.literal_calls.insert(0x1080);
                symbols.evidence.register_only.insert(0x1080);
            }
            let location = match fault {
                2 => "^8", // Amount is an integer, not a literal address.
                4 => "^3", // A non-word-aligned pointer is not the proved ABI.
                _ => "^4",
            };
            symbols
                .evidence
                .literals
                .insert(0x1090, BTreeMap::from([(location.into(), 5)]));
            let decoded = decoder.decode(0x1000, image.read(0x1000, (end - 0x1000) as usize))?;
            let (widths, _) = arguments(&decoded, &symbols, 0, &decoder);
            assert_eq!(
                widths.get(&push),
                (fault == 0).then_some(&5),
                "fault {fault}"
            );
        }
        Ok(())
    }

    #[test]
    fn stack_set_literal_exact_proof_checks_the_full_abi_payload() -> Result<()> {
        let decoder = Decoder::new()?;
        let (native, native_end, _) = stack_set_call(0x1000, false);
        for changed in [false, true] {
            let (rebuilt, rebuilt_end, _) = stack_set_call(0x2000, false);
            let mut bytes = rebuilt.read(0x2000, 0xc5).to_vec();
            if changed {
                bytes[0xc4] ^= 0x80;
            }
            let rebuilt = Image::fixture(0x2000, bytes, rebuilt.relocations);
            let mut symbols = symbols(&native, &rebuilt);
            symbols.literal_calls.extend([0x1080, 0x1090]);
            symbols.evidence.register_only.insert(0x1080);
            symbols
                .evidence
                .literals
                .insert(0x1090, BTreeMap::from([("^4".into(), 5)]));
            symbols.evidence.names.extend([
                (0x1080, "GetPlayer".into()),
                (0x1090, "ChangeRelations".into()),
            ]);
            symbols.linked.extend([(0x2080, 0x1080), (0x2090, 0x1090)]);
            let body = function(
                0,
                0x1000,
                &[(0x1000, native_end)],
                &symbols,
                &decoder,
                false,
            )?;
            let proof = ExactBody::from_function(&body)
                .expect("the source set type and pointer slot prove five bytes");
            assert_eq!(
                proof
                    .compare("Set", 0x1000, 0x2000, rebuilt_end, &symbols)
                    .is_some(),
                !changed
            );
        }
        Ok(())
    }

    #[test]
    fn explicit_register_overwrite_invalidates_a_pending_literal() -> Result<()> {
        let decoder = Decoder::new()?;
        let image = Image::fixture(
            0x1000,
            vec![0xba, 0x40, 0x10, 0, 0, 0xb2, 0, 0xe8, 0x44, 0, 0, 0, 0xc3],
            vec![0x1001],
        );
        let mut symbols = symbols(&image, &image);
        symbols.literal_calls.insert(0x1050);
        symbols
            .evidence
            .literals
            .insert(0x1050, BTreeMap::from([("edx".into(), 5)]));
        let decoded = decoder.decode(0x1000, image.read(0x1000, 13))?;
        assert!(arguments(&decoded, &symbols, 0, &decoder).0.is_empty());
        Ok(())
    }

    #[test]
    fn create_window_contract_proves_only_class_and_title_strings() -> Result<()> {
        let decoder = Decoder::new()?;
        for (wide, direct) in [(false, false), (false, true), (true, false), (true, true)] {
            let call = window_call(0x1000, wide, true, direct);
            let decoded = decoder.decode(
                0x1000,
                call.image.read(0x1000, (call.end - 0x1000) as usize),
            )?;
            let symbols = symbols(&call.image, &call.image);
            let (widths, aliases) = arguments(&decoded, &symbols, 0, &decoder);
            let character_width = if wide { 2 } else { 1 };
            assert_eq!(
                widths,
                BTreeMap::from([
                    (call.class_load, 12 * character_width),
                    (call.class_push, 12 * character_width),
                    (call.title_push, 8 * character_width),
                ])
            );
            assert!(!widths.contains_key(&call.opaque_push));
            assert_eq!(aliases, vec![(call.class_load + 1, call.class_push + 1)]);
        }
        Ok(())
    }

    #[test]
    fn create_window_inline_strings_support_exact_proof_and_check_payload() -> Result<()> {
        let decoder = Decoder::new()?;
        for wide in [false, true] {
            let native = window_call(0x1000, wide, false, true);
            for changed in [false, true] {
                let rebuilt = window_call(0x2000, wide, false, true);
                let mut bytes = rebuilt.image.read(0x2000, 0xf4).to_vec();
                if changed {
                    bytes[0xa0] = b'X';
                }
                let mut image = Image::fixture(0x2000, bytes, rebuilt.image.relocations.clone());
                image.imports = rebuilt.image.imports.clone();
                let symbols = symbols(&native.image, &image);
                let body = function(
                    0,
                    0x1000,
                    &[(0x1000, native.end)],
                    &symbols,
                    &decoder,
                    false,
                )?;
                let proof = ExactBody::from_function(&body)
                    .expect("import-proved inline strings need no declared constant");
                assert_eq!(
                    proof
                        .compare("Window", 0x1000, 0x2000, rebuilt.end, &symbols)
                        .is_some(),
                    !changed
                );
            }
        }
        Ok(())
    }

    #[test]
    fn create_window_string_proof_rejects_untrusted_storage_and_imports() -> Result<()> {
        let decoder = Decoder::new()?;
        for fault in 0..4 {
            let mut call = window_call(0x1000, false, false, false);
            match fault {
                0 => call.image.sections[0].flags = 0xc0000040,
                1 => {
                    call.image.relocations.push(0x1081);
                    call.image.relocations.sort_unstable();
                }
                2 => {
                    let bytes = call.image.read(0x1000, 0x8b).to_vec();
                    let mut image = Image::fixture(0x1000, bytes, call.image.relocations.clone());
                    image.imports = call.image.imports.clone();
                    call.image = image;
                }
                3 => {
                    call.image.imports.get_mut(&0x10f0).unwrap().name =
                        ImportName::Name("OtherFunction".into())
                }
                _ => unreachable!(),
            }
            let decoded = decoder.decode(
                0x1000,
                call.image.read(0x1000, (call.end - 0x1000) as usize),
            )?;
            let symbols = symbols(&call.image, &call.image);
            let (widths, aliases) = arguments(&decoded, &symbols, 0, &decoder);
            assert!(!widths.contains_key(&call.class_load));
            assert!(!widths.contains_key(&call.class_push));
            assert!(aliases.is_empty());
        }
        Ok(())
    }
}
