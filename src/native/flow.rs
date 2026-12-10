//! Native control flow, Delphi EH tables and unvisited byte candidates.
//!
//! Reachable instructions and recognized metadata are distinct from candidate
//! disassembly. Only a paired matcher may use candidates to establish equality;
//! they never establish an indirect target or native reachability on their own.

use crate::{
    native::image::Image,
    native::x86::{Decoder, Instruction},
};
use anyhow::Result;
use capstone::{
    RegId,
    arch::x86::{X86Insn::*, X86Operand, X86OperandType::*, X86Reg::*},
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Deserialize)]
pub struct Symbols {
    pub names: BTreeMap<u32, String>,
    pub terminal_calls: BTreeSet<u32>,
    #[serde(default)]
    pub procedure_variables: BTreeSet<u32>,
}

pub trait Resolver {
    /// Independently identified instruction entries, from compiler lines or reviewed code spans.
    fn code_entries(&self, _start: u32) -> &[u32] {
        &[]
    }
    fn name(&self, address: u32) -> String;
    fn terminal(&self, address: u32) -> bool;
    fn procedure_variable(&self, _address: u32) -> bool {
        false
    }
    fn reviewed_case_layout(&self, _address: u32) -> Option<CaseLayout> {
        None
    }
    fn interface_exit(&self, _start: u32, _address: u32) -> bool {
        false
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CaseLayout {
    pub slots: usize,
    pub index_bytes: usize,
    pub table_offset: Option<i32>,
    pub table_bias: i32,
    pub dormant_return: bool,
    pub trailing_ret: bool,
}
impl Resolver for Symbols {
    fn procedure_variable(&self, address: u32) -> bool {
        self.procedure_variables.contains(&address)
    }
    fn terminal(&self, address: u32) -> bool {
        self.terminal_calls.contains(&address)
    }
    fn name(&self, address: u32) -> String {
        self.names
            .get(&address)
            .map(|n| n.to_lowercase())
            .unwrap_or_default()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Table {
    pub kind: String,
    pub bytes: Vec<u8>,
}

pub struct Flow {
    pub instructions: Vec<Instruction>,
    pub issues: Vec<String>,
    pub tables: BTreeMap<u32, Vec<u8>>,
    pub cases: BTreeMap<u32, Table>,
    pub biased_cases: BTreeMap<u32, (u32, u32)>,
    /// Control-flow questions which a complete paired byte comparison can settle.
    pub frontier: Vec<String>,
    pub conditional_exits: BTreeMap<u32, u32>,
    pub candidates: Vec<Instruction>,
}

impl Flow {
    pub(crate) fn occupied(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.instructions
            .iter()
            .map(|i| (i.address, i.end()))
            .chain(self.tables.iter().map(|(&a, b)| (a, a + b.len() as u32)))
            .chain(
                self.cases
                    .iter()
                    .map(|(&a, t)| (a, a + t.bytes.len() as u32)),
            )
    }
}

fn imm(ins: &Instruction) -> Option<u32> {
    match ins.operands.first()?.op_type {
        Imm(a) => Some(a as u32),
        _ => None,
    }
}
fn reg(op: &X86Operand, r: u32) -> bool {
    matches!(op.op_type, Reg(id) if id.0 as u32 == r)
}
fn low_byte(r: RegId) -> Option<u32> {
    match r.0 as u32 {
        X86_REG_EAX => Some(X86_REG_AL),
        X86_REG_EBX => Some(X86_REG_BL),
        X86_REG_ECX => Some(X86_REG_CL),
        X86_REG_EDX => Some(X86_REG_DL),
        _ => None,
    }
}
fn one(decoder: &Decoder, image: &Image, address: u32) -> Result<Option<Instruction>> {
    Ok(decoder
        .decode_prefix(address, image.read(address, 5))?
        .into_iter()
        .next())
}

fn callable_cell_tail(image: &Image, ins: &Instruction, symbols: &impl Resolver) -> bool {
    let Some(operand) = ins.operands.first() else {
        return false;
    };
    let Mem(target) = operand.op_type else {
        return false;
    };
    ins.is(X86_INS_JMP)
        && operand.size == 4
        && target.base().0 == 0
        && target.index().0 == 0
        && target.segment().0 == 0
        && image.absolute_pointer(ins.address + ins.disp_offset as u32)
        && (symbols.procedure_variable(target.disp() as u32)
            || image.imports.contains_key(&(target.disp() as u32)))
}

fn case_dispatch(
    image: &Image,
    jump: &Instruction,
    seen: &BTreeMap<u32, Instruction>,
    contains: impl Fn(u32) -> bool,
    reviewed: Option<CaseLayout>,
) -> Option<(BTreeMap<u32, Table>, Vec<u32>)> {
    if !jump.is(X86_INS_JMP) {
        return None;
    }
    let Mem(targets) = jump.operands.first()?.op_type else {
        return None;
    };
    let previous: BTreeMap<_, _> = seen.values().map(|i| (i.end(), i)).collect();
    let load = previous.get(&jump.address).copied();
    let low = low_byte(targets.index());
    let indexed = load.is_some_and(|i| {
        i.operands.len() == 2
            && ((i.is(X86_INS_MOV) && low.is_some_and(|r| reg(&i.operands[0], r)))
                || (i.is(X86_INS_MOVZX)
                    && reg(&i.operands[0], targets.index().0 as u32)
                    && i.operands[0].size == 4))
            && matches!(i.operands[1].op_type, Mem(_))
            && i.operands[1].size == 1
    });
    let (indexed, count) = if let Some(layout) = reviewed {
        // Some assembler dispatches use the domain of a typed argument
        // instead of a local CMP. Verify every slot of the reviewed table.
        if !(1..=256).contains(&layout.slots)
            || layout.index_bytes > 256
            || layout.index_bytes != 0 && !indexed
            || jump.disp_size != 4
            || !image.relocated(jump.address.checked_add(u32::from(jump.disp_offset))?)
        {
            return None;
        }
        if layout.index_bytes != 0 {
            (true, layout.index_bytes)
        } else {
            (false, layout.slots)
        }
    } else {
        let guard = if indexed {
            load.and_then(|i| previous.get(&i.address).copied())
        } else {
            load
        }?;
        let bound = previous.get(&guard.address)?;
        if !guard.is(X86_INS_JA)
            || !bound.is(X86_INS_CMP)
            || bound.operands.len() != 2
            || !reg(&bound.operands[0], targets.index().0 as u32)
        {
            return None;
        }
        let Imm(maximum @ 0..=255) = bound.operands[1].op_type else {
            return None;
        };
        (indexed, maximum as usize + 1)
    };
    // Direct DWORD tables can use ESI, EDI or EBP. A byte register is
    // required only by MOV's compact index load; O+ uses MOVZX to the full
    // index register, which also supports registers without a byte view.
    if targets.base().0 != 0
        || targets.index().0 == 0
        || targets.scale() != 4
        || targets.segment().0 != 0
    {
        return None;
    }
    let manual = reviewed.and_then(|layout| layout.table_offset);
    let start = if let Some(offset) = manual {
        jump.address.checked_add_signed(offset)?
    } else {
        jump.end()
    };
    if !contains(start) {
        return None;
    }
    let mut data = BTreeMap::new();
    let size = if indexed {
        let load = load?;
        let Mem(source) = load.operands[1].op_type else {
            return None;
        };
        if source.base() != targets.index()
            || source.index().0 != 0
            || source.segment().0 != 0
            || source.disp() != start as i64
            || targets.disp() != start as i64 + count as i64
        {
            return None;
        }
        let indices = image.read(start, count);
        if indices.len() != count {
            return None;
        }
        let size = 4 * (*indices.iter().max()? as usize + 1);
        if reviewed.is_some_and(|layout| {
            size != 4 * layout.slots
                || image.has_relocation(start, count)
                || !image.relocated(load.address + u32::from(load.disp_offset))
        }) {
            return None;
        }
        data.insert(
            start,
            Table {
                kind: "case_indices".into(),
                bytes: indices.to_vec(),
            },
        );
        size
    } else {
        let bias = reviewed.map_or(0, |layout| layout.table_bias);
        if targets.disp() as u32 != start.wrapping_add_signed(bias) {
            return None;
        }
        4 * count
    };
    let address = if indexed {
        targets.disp() as u32
    } else {
        start
    };
    let end = address.checked_add(size as u32)?;
    let raw = image.read(address, size);
    if raw.len() != size
        || !contains(end - 1)
        || reviewed.is_some() && manual.is_none() && image.relocated(end)
    {
        return None;
    }
    let entries: Vec<_> = raw
        .as_chunks::<4>()
        .0
        .iter()
        .map(|c| u32::from_le_bytes(*c))
        .collect();
    if entries
        .iter()
        .any(|a| !contains(*a) || start <= *a && *a < end)
        || (0..size).step_by(4).any(|i| {
            let slot = address + i as u32;
            if reviewed.is_some() {
                !image.relocated(slot) || image.has_relocation(slot + 1, 3)
            } else {
                !image.absolute_pointer(slot)
            }
        })
    {
        return None;
    }
    data.insert(
        address,
        Table {
            kind: "case_targets".into(),
            bytes: raw.to_vec(),
        },
    );
    Some((data, entries))
}

fn local(op: &X86Operand) -> Option<i64> {
    if let Mem(m) = op.op_type
        && op.size == 4
        && m.base().0 as u32 == X86_REG_EBP
        && m.index().0 == 0
        && m.segment().0 == 0
        && m.disp() < 0
    {
        return Some(m.disp());
    }
    None
}

pub fn case_regions(
    image: &Image,
    decoded: &[Instruction],
    ranges: &[(u32, u32)],
) -> BTreeMap<u32, (u32, Vec<u32>)> {
    let seen = decoded
        .iter()
        .map(|i| (i.address, i.clone()))
        .collect::<BTreeMap<_, _>>();
    let previous = decoded
        .iter()
        .map(|i| (i.end(), i))
        .collect::<BTreeMap<_, _>>();
    fn dead(address: u32, seen: &BTreeMap<u32, Instruction>, visited: &BTreeSet<u32>) -> bool {
        if visited.contains(&address) || visited.len() >= 256 {
            return false;
        }
        let Some(ins) = seen.get(&address).filter(|i| !i.call && !i.ret) else {
            return false;
        };
        if ins.read.iter().any(|r| {
            matches!(
                r.0 as u32,
                X86_REG_EAX | X86_REG_AX | X86_REG_AL | X86_REG_AH
            )
        }) {
            return false;
        }
        if ins.written.iter().any(|r| r.0 as u32 == X86_REG_EAX) {
            return true;
        }
        let mut visited = visited.clone();
        visited.insert(address);
        if ins.jump {
            if !imm(ins).is_some_and(|a| dead(a, seen, &visited)) {
                return false;
            }
            if ins.is(X86_INS_JMP) {
                return true;
            }
        }
        dead(ins.end(), seen, &visited)
    }
    let mut out = BTreeMap::new();
    for ins in decoded {
        if !ins.is(X86_INS_JMP)
            || !matches!(ins.operands[0].op_type,Mem(m) if m.index().0 as u32==X86_REG_EAX)
        {
            continue;
        }
        let Some((tables, entries)) = case_dispatch(
            image,
            ins,
            &seen,
            |a| ranges.iter().any(|(lo, hi)| *lo <= a && a < *hi),
            None,
        ) else {
            continue;
        };
        let indices = tables.values().find(|t| t.kind == "case_indices");
        if indices.is_some() && !entries.iter().all(|a| dead(*a, &seen, &BTreeSet::new())) {
            continue;
        }
        let start = if indices.is_some() {
            previous[&ins.address].address
        } else {
            ins.address
        };
        if decoded
            .iter()
            .any(|b| b.jump && imm(b).is_some_and(|a| a == start || a == ins.address))
        {
            continue;
        }
        let end = tables
            .iter()
            .map(|(a, t)| *a + t.bytes.len() as u32)
            .max()
            .unwrap();
        let targets = if let Some(indices) = indices {
            indices.bytes.iter().map(|i| entries[*i as usize]).collect()
        } else {
            entries
        };
        out.insert(start, (end, targets));
    }
    out
}

fn heap_code_transfer(
    jump: u32,
    instructions: &[Instruction],
    symbols: &impl Resolver,
    table_targets: &BTreeSet<u32>,
) -> bool {
    let Some(index) = instructions
        .iter()
        .position(|i| i.address == jump)
        .filter(|i| *i >= 4)
    else {
        return false;
    };
    let sequence = &instructions[index - 4..=index];
    if sequence
        .windows(2)
        .any(|pair| pair[0].end() != pair[1].address)
    {
        return false;
    }
    let (call, store, reload, write, branch) = (
        &sequence[0],
        &sequence[1],
        &sequence[2],
        &sequence[3],
        &sequence[4],
    );
    let name = imm(call)
        .map(|a| symbols.name(a).replace('.', "_"))
        .unwrap_or_default();
    if !call.is(X86_INS_CALL)
        || !matches!(name.trim_start_matches('_'), "allocec" | "ec_mem_allocec")
    {
        return false;
    }
    if [store, reload, write]
        .iter()
        .any(|i| !i.is(X86_INS_MOV) || i.operands.len() != 2)
    {
        return false;
    }
    let Some(slot) = local(&store.operands[0]) else {
        return false;
    };
    if !reg(&store.operands[1], X86_REG_EAX)
        || !reg(&reload.operands[0], X86_REG_EAX)
        || local(&reload.operands[1]) != Some(slot)
    {
        return false;
    }
    let Mem(dest) = write.operands[0].op_type else {
        return false;
    };
    if write.operands[0].size != 4
        || dest.base().0 as u32 != X86_REG_EAX
        || dest.index().0 != 0
        || dest.segment().0 != 0
        || dest.disp() != 0
        || !matches!(write.operands[1].op_type, Imm(_))
        || !branch.is(X86_INS_JMP)
        || local(&branch.operands[0]) != Some(slot)
    {
        return false;
    }
    !table_targets
        .iter()
        .copied()
        .chain(instructions.iter().filter(|i| i.jump).filter_map(imm))
        .any(|a| store.address <= a && a <= branch.address)
}

/// Decode internal holes between established code or metadata without claiming
/// reachability. A donor's upper bound can include linker padding or another
/// epilogue, so unowned trailing bytes are not candidates.
fn candidates(
    image: &Image,
    decoder: &Decoder,
    ranges: &[(u32, u32)],
    occupied: &[(u32, u32)],
) -> Result<Vec<Instruction>> {
    let mut result = Vec::new();
    for &(lo, hi) in ranges {
        let mut cursor = lo;
        for &(start, end) in occupied.iter().filter(|&&(a, b)| a < hi && lo < b) {
            if cursor < start {
                let decoded = decoder
                    .decode_prefix(cursor, image.read_exact(cursor, (start - cursor) as usize)?)?;
                if decoded.last().is_some_and(|i| i.end() == start) {
                    result.extend(decoded);
                }
            }
            cursor = cursor.max(end);
        }
    }
    Ok(result)
}

pub fn decode(
    image: &Image,
    decoder: &Decoder,
    start: u32,
    ranges: &[(u32, u32)],
    symbols: &impl Resolver,
) -> Result<Flow> {
    let mut flow = walk(image, decoder, start, ranges, symbols)?;
    let occupied = crate::native::intervals::merge(flow.occupied().collect())?;
    flow.candidates = candidates(image, decoder, ranges, &occupied)?;
    flow.issues.append(&mut flow.frontier);
    flow.issues.extend(
        flow.conditional_exits
            .keys()
            .map(|address| format!("Conditional branch leaves owned ranges at {address:#x}")),
    );
    Ok(flow)
}

pub(crate) fn walk(
    image: &Image,
    decoder: &Decoder,
    start: u32,
    ranges: &[(u32, u32)],
    symbols: &impl Resolver,
) -> Result<Flow> {
    let contains = |a| ranges.iter().any(|(lo, hi)| *lo <= a && a < *hi);
    let mut pending = vec![start];
    pending.extend_from_slice(symbols.code_entries(start));
    let mut seen = BTreeMap::<u32, Instruction>::new();
    let (mut issues, mut tables) = (Vec::new(), BTreeMap::new());
    for &entry in symbols.code_entries(start) {
        if !contains(entry) {
            issues.push(format!("Code entry {entry:#x} leaves owned ranges"));
        }
    }
    let mut cases = BTreeMap::new();
    let mut frontier = Vec::new();
    let mut conditional_exits = BTreeMap::new();
    let (mut indirect, mut table_targets) = (Vec::new(), BTreeSet::new());
    let mut biased_cases = BTreeMap::new();
    while let Some(mut address) = pending.pop() {
        if seen.contains_key(&address) || !contains(address) {
            continue;
        }
        let end = ranges
            .iter()
            .find(|(lo, hi)| *lo <= address && address < *hi)
            .unwrap()
            .1;
        let batch_start = address;
        let mut stopped = false;
        for ins in decoder.decode_prefix(
            address,
            image.read(address, (end - address).min(128) as usize),
        )? {
            if seen.contains_key(&ins.address) {
                stopped = true;
                break;
            }
            seen.insert(address, ins.clone());
            let following = ins.end();
            if ins.is(X86_INS_PUSH)
                && let Some(target) = imm(&ins).filter(|a| {
                    contains(*a) && image.absolute_pointer(ins.address + ins.imm_offset as u32)
                })
            {
                if let Some(previous) = address.checked_sub(3).and_then(|a| seen.get(&a))
                    && previous.is(X86_INS_MOV)
                    && matches!(previous.operands.first().map(|o| &o.op_type), Some(Mem(m)) if m.segment().0 as u32 == X86_REG_FS)
                    // Installing an exception frame stores ESP. A relocated
                    // push immediately after that can be a string argument
                    // (SR1 TWeaponEffect.AddTargetEffect), not a continuation.
                    // The finally epilogue restores the saved chain instead.
                    && previous.operands.get(1).is_some_and(|op| !reg(op, X86_REG_ESP))
                {
                    pending.push(target);
                }
                if let Some(handler) = one(decoder, image, target)?.filter(|i| i.is(X86_INS_JMP))
                    && let Some(target_name) = imm(&handler).map(|a| symbols.name(a))
                    && ["handlefinally", "handleonexception", "handleanyexception"]
                        .iter()
                        .any(|name| target_name.contains(name))
                {
                    pending.push(target);
                }
            }
            if ins.call
                && let Some(target) = imm(&ins)
            {
                if contains(target) {
                    pending.push(target);
                }
                if symbols.terminal(target) {
                    stopped = true;
                    break;
                }
            }
            if ins.ret {
                stopped = true;
                break;
            }
            if ins.jump {
                if ins.is(X86_INS_JMP)
                    && contains(following)
                    && let Some(cleanup) =
                        one(decoder, image, following)?.filter(|i| i.is(X86_INS_CALL))
                    && imm(&cleanup).is_some_and(|a| symbols.name(a).contains("doneexcept"))
                {
                    pending.push(following);
                }
                if let Some(target) = imm(&ins) {
                    let runtime = symbols.name(target);
                    if ins.is(X86_INS_JMP)
                        && runtime.contains("handleanyexception")
                        && contains(following)
                    {
                        pending.push(following);
                    }
                    if ins.is(X86_INS_JMP) && runtime.contains("handlefinally") {
                        let continuation = one(decoder, image, following)?;
                        if continuation
                            .as_ref()
                            .is_some_and(|i| i.is(X86_INS_JMP) && imm(i).is_some_and(&contains))
                        {
                            pending.push(following);
                        } else {
                            frontier.push(format!(
                                "Unrecognized finally continuation at {following:#x}"
                            ));
                        }
                    }
                    if ins.is(X86_INS_JMP) && runtime.contains("handleonexception") {
                        let count = image.u32(following).unwrap_or(0);
                        let length = 4 + count as usize * 8;
                        let raw = if (1..=256).contains(&count) {
                            image.read(following, length)
                        } else {
                            &[]
                        };
                        if !(1..=256).contains(&count)
                            || raw.len() != length
                            || !following
                                .checked_add(length as u32 - 1)
                                .is_some_and(&contains)
                        {
                            issues.push(format!(
                                "Invalid exception dispatch table at {following:#x}"
                            ));
                        } else {
                            let handlers: Vec<_> = raw[4..]
                                .as_chunks::<8>()
                                .0
                                .iter()
                                .map(|b| u32::from_le_bytes(b[4..].try_into().unwrap()))
                                .collect();
                            if handlers.iter().any(|a| !contains(*a)) {
                                issues.push(format!(
                                    "Exception handler outside routine at {following:#x}"
                                ));
                            } else {
                                tables.insert(following, raw.to_vec());
                                pending.extend(handlers);
                            }
                        }
                    }
                    if contains(target) {
                        pending.push(target);
                    } else if !ins.is(X86_INS_JMP) {
                        conditional_exits.insert(address, target);
                    }
                } else if let Some((data, targets)) = {
                    let reviewed = symbols.reviewed_case_layout(ins.address);
                    reviewed
                        .and_then(|layout| {
                            case_dispatch(image, &ins, &seen, contains, Some(layout))
                        })
                        .or_else(|| {
                            reviewed
                                .is_none_or(|layout| layout.table_offset.is_none())
                                .then(|| case_dispatch(image, &ins, &seen, contains, None))
                                .flatten()
                        })
                } {
                    if let Some(layout) = symbols.reviewed_case_layout(address)
                        && layout.table_offset.is_some()
                    {
                        for (&start, data) in &data {
                            if layout.table_bias != 0 {
                                biased_cases.insert(
                                    ins.address,
                                    (start.wrapping_add_signed(layout.table_bias), start),
                                );
                            }
                            let after = start + data.bytes.len() as u32;
                            if layout.trailing_ret
                                && contains(after)
                                && image.read(after, 1) == [0xc3]
                                && !image.has_relocation(after, 1)
                            {
                                pending.push(after);
                            }
                        }
                        if layout.dormant_return
                            && following.checked_add(2).is_some_and(&contains)
                            && image.read(following, 3) == [0x31, 0xc0, 0xc3]
                            && !image.has_relocation(following, 3)
                        {
                            pending.push(following);
                        }
                    }
                    for (start, table) in data {
                        match cases.entry(start) {
                            std::collections::btree_map::Entry::Occupied(entry) => {
                                if *entry.get() != table {
                                    issues.push(format!("Conflicting case table at {start:#x}"));
                                }
                            }
                            std::collections::btree_map::Entry::Vacant(entry) => {
                                entry.insert(table);
                            }
                        }
                    }
                    pending.extend(&targets);
                    table_targets.extend(targets);
                } else if callable_cell_tail(image, &ins, symbols) {
                    // A declaration or the PE import table proves a callable
                    // DWORD cell. DCC32 also appends an unreachable
                    // one-byte RET to an assembler body's final tail jump.
                    if contains(following) && image.read(following, 1) == [0xc3] {
                        pending.push(following);
                    }
                } else {
                    indirect.push(ins.address);
                }
                if ins.is(X86_INS_JMP) {
                    stopped = true;
                    break;
                }
            }
            if ins.is(X86_INS_INT3) || ins.is(X86_INS_UD2) {
                // A conditional jump over a single INT3 identifies an intentional
                // breakpoint and the instruction where a debugger can resume.
                let guarded_breakpoint = ins.is(X86_INS_INT3)
                    && contains(following)
                    && seen.range(..address).next_back().is_some_and(|(_, guard)| {
                        guard.end() == address
                            && guard.jump
                            && !guard.is(X86_INS_JMP)
                            && imm(guard) == Some(following)
                    });
                if !guarded_breakpoint {
                    issues.push(format!("Trap at {address:#x}"));
                }
                stopped = true;
                break;
            }
            address = following;
        }
        if !stopped && address < end {
            if address == batch_start {
                issues.push(format!("Cannot decode {address:#x}"));
            } else {
                pending.push(address);
            }
        }
    }
    let instructions: Vec<_> = seen.values().cloned().collect();
    for jump in indirect {
        if !symbols.interface_exit(start, jump)
            && !heap_code_transfer(jump, &instructions, symbols, &table_targets)
        {
            frontier.push(format!("Indirect branch/table at {jump:#x}"));
        }
    }
    let metadata: Vec<_> = tables
        .iter()
        .map(|(a, raw)| (*a, *a + raw.len() as u32))
        .chain(
            cases
                .iter()
                .map(|(a, table)| (*a, *a + table.bytes.len() as u32)),
        )
        .collect();
    if instructions.windows(2).any(|p| p[0].end() > p[1].address) {
        issues.push("Overlapping instruction streams".into());
    }
    {
        let mut metadata = metadata;
        metadata.sort_unstable();
        if metadata.windows(2).any(|m| m[0].1 > m[1].0)
            || metadata.iter().any(|&(lo, hi)| {
                instructions
                    .iter()
                    .any(|ins| ins.address < hi && ins.end() > lo)
            })
        {
            issues.push("Code entry or table overlaps another instruction or table".into());
        }
    }
    Ok(Flow {
        instructions,
        issues,
        tables,
        cases,
        biased_cases,
        frontier,
        conditional_exits,
        candidates: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn bytes(text: &str) -> Vec<u8> {
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
            .collect()
    }
    #[test]
    fn conditional_breakpoint_keeps_the_trap_and_exact_resume_site() -> Result<()> {
        let decoder = Decoder::new()?;
        for (raw, guarded) in [
            ("84c07401ccc3", true),
            ("84c07402cc90c3", false),
            ("ccc3", false),
            ("84c074020f0bc3", false),
        ] {
            let code = bytes(raw);
            let end = 0x1000 + code.len() as u32;
            let image = Image::fixture(0x1000, code, vec![]);
            let flow = decode(
                &image,
                &decoder,
                0x1000,
                &[(0x1000, end)],
                &Symbols::default(),
            )?;
            assert_eq!(flow.issues.is_empty(), guarded);
            if guarded {
                assert!(flow.instructions.iter().any(|i| i.is(X86_INS_INT3)));
                assert!(
                    flow.instructions
                        .iter()
                        .any(|i| i.address == end - 1 && i.ret)
                );
            }
        }
        Ok(())
    }
    #[test]
    fn exception_install_does_not_follow_string_argument() -> Result<()> {
        let decoder = Decoder::new()?;
        // Both pushes are relocated and inside the broad linker range. The
        // first follows frame installation; the second follows restoration.
        let code = bytes(
            "648920682310000083c404648910681d100000c3909090909090909090b82a000000c3576561706f6e2e00",
        );
        let image = Image::fixture(0x1000, code.clone(), vec![0x1004, 0x100f]);
        let result = decode(
            &image,
            &decoder,
            0x1000,
            &[(0x1000, 0x1000 + code.len() as u32)],
            &Symbols::default(),
        )?;
        assert!(result.issues.is_empty());
        assert!(result.instructions.iter().any(|i| i.address == 0x101d));
        assert!(result.instructions.iter().all(|i| i.address < 0x1023));
        Ok(())
    }
    #[test]
    fn relocated_case_table_and_missing_evidence() -> Result<()> {
        let decoder = Decoder::new()?;
        // CMP register,2 / JA default / JMP [register*4+table].
        // ESI is used by SR1 SF_ShipGoods; unlike EAX it has no x86 byte view.
        for (compare, sib) in [(0xf8, 0x85), (0xfd, 0xad), (0xfe, 0xb5), (0xff, 0xbd)] {
            for (relocated, matching_guard) in [(true, true), (false, true), (true, false)] {
                let mut code = bytes("83f802771fff2485");
                code[1] = if matching_guard { compare } else { 0xfa }; // EDX
                code[7] = sib;
                for address in [0x100cu32, 0x1018, 0x101e, 0x1024] {
                    code.extend(address.to_le_bytes());
                }
                code.extend(bytes("b80b000000c3b816000000c3b821000000c3"));
                let image = Image::fixture(
                    0x1000,
                    code.clone(),
                    if relocated {
                        vec![0x1008, 0x100c, 0x1010, 0x1014]
                    } else {
                        vec![]
                    },
                );
                let result = decode(
                    &image,
                    &decoder,
                    0x1000,
                    &[(0x1000, 0x102a)],
                    &Symbols::default(),
                )?;
                let proven = relocated && matching_guard;
                assert_eq!(result.cases.len(), usize::from(proven));
                assert_eq!(result.issues.is_empty(), proven);
            }
        }
        Ok(())
    }
    #[test]
    fn empty_case_arm_is_a_candidate_until_paired_comparison() -> Result<()> {
        let decoder = Decoder::new()?;
        // JA default; JMP [eax*4+table]; table = [default, second arm].
        // An optimized empty first arm leaves a dormant JMP before the second.
        for displacement in [1, 0] {
            let mut raw = bytes("83f8017715ff24850c1000001a10000019100000e900000000c3c3");
            raw[0x15] = displacement;
            let image = Image::fixture(0x1000, raw, vec![0x1008, 0x100c, 0x1010]);
            let flow = decode(
                &image,
                &decoder,
                0x1000,
                &[(0x1000, 0x101b)],
                &Symbols::default(),
            )?;
            assert_eq!(flow.cases.len(), 1);
            assert!(!flow.instructions.iter().any(|ins| ins.address == 0x1014));
            let candidate = flow
                .candidates
                .iter()
                .find(|ins| ins.address == 0x1014)
                .unwrap();
            assert_eq!(imm(candidate), Some(0x1019 + u32::from(displacement)));
        }
        Ok(())
    }
    #[test]
    fn compact_movzx_case_table_requires_matching_guard_and_relocations() -> Result<()> {
        let decoder = Decoder::new()?;
        // CMP EDX,3 / JA default / MOVZX EDX,byte[EDX+indices] /
        // JMP [EDX*4+targets], followed immediately by four byte indices and
        // two relocated DWORD targets. This is DCC32 O+'s compact switch.
        let raw = bytes(
            "83fa0377260fb69213100000ff249517100000000100011f10000025100000b801000000c3b802000000c3b803000000c3",
        );
        for invalid in 0..5 {
            let mut code = raw.clone();
            let mut relocations = vec![0x1008, 0x100f, 0x1017, 0x101b];
            match invalid {
                1 => code[7] = 0x8a, // MOVZX ECX disagrees with indexed EDX
                2 => {
                    relocations.pop();
                } // every target needs relocation
                3 => code[6] = 0xbe, // signed extension cannot bound the index
                4 => code[15] += 1,  // table must adjoin the complete byte map
                _ => {}
            }
            let image = Image::fixture(0x1000, code, relocations);
            let result = decode(
                &image,
                &decoder,
                0x1000,
                &[(0x1000, 0x1031)],
                &Symbols::default(),
            )?;
            assert_eq!(result.cases.len(), if invalid == 0 { 2 } else { 0 });
            assert_eq!(result.issues.is_empty(), invalid == 0);
            if invalid == 0 {
                assert_eq!(result.instructions.iter().filter(|ins| ins.ret).count(), 3);
            }
        }
        Ok(())
    }
    #[test]
    fn reviewed_case_count_still_requires_exact_relocated_slots() -> Result<()> {
        struct Reviewed(usize);
        impl Resolver for Reviewed {
            fn name(&self, _: u32) -> String {
                String::new()
            }
            fn terminal(&self, _: u32) -> bool {
                false
            }
            fn reviewed_case_layout(&self, address: u32) -> Option<CaseLayout> {
                (address == 0x1000).then_some(CaseLayout {
                    slots: self.0,
                    index_bytes: 0,
                    table_offset: None,
                    table_bias: 0,
                    dormant_return: false,
                    trailing_ret: false,
                })
            }
        }
        // JMP [EDX*4+table], two absolute table entries, and their RETs.
        let code = bytes("ff2495071000000f10000010100000c3c3");
        let decoder = Decoder::new()?;
        let ranges = &[(0x1000, 0x1011)];
        let image = Image::fixture(0x1000, code.clone(), vec![0x1003, 0x1007, 0x100b]);
        let missing = Image::fixture(0x1000, code, vec![0x1003, 0x1007]);
        assert!(
            decode(&image, &decoder, 0x1000, ranges, &Symbols::default())?
                .cases
                .is_empty()
        );
        let proof = decode(&image, &decoder, 0x1000, ranges, &Reviewed(2))?;
        assert!(proof.issues.is_empty());
        assert_eq!(proof.cases[&0x1007].bytes.len(), 8);
        assert!(
            decode(&image, &decoder, 0x1000, ranges, &Reviewed(1))?
                .cases
                .is_empty()
        );
        assert!(
            decode(&missing, &decoder, 0x1000, ranges, &Reviewed(2))?
                .cases
                .is_empty()
        );
        Ok(())
    }
    #[test]
    fn reviewed_assembler_case_requires_its_biased_reference_and_complete_table() -> Result<()> {
        struct Manual(i32);
        impl Resolver for Manual {
            fn name(&self, _: u32) -> String {
                String::new()
            }
            fn terminal(&self, _: u32) -> bool {
                false
            }
            fn reviewed_case_layout(&self, address: u32) -> Option<CaseLayout> {
                (address == 0x1000).then_some(CaseLayout {
                    slots: 2,
                    index_bytes: 0,
                    table_offset: Some(12),
                    table_bias: self.0,
                    dormant_return: true,
                    trailing_ret: false,
                })
            }
        }
        // A biased JMP followed by a dormant return, padding and the table.
        let raw = bytes("ff24950410000031c0c390901410000015100000c3c3");
        let decoder = Decoder::new()?;
        let ranges = [(0x1000, 0x1016)];
        let image = Image::fixture(0x1000, raw.clone(), vec![0x1003, 0x100c, 0x1010]);
        let result = decode(&image, &decoder, 0x1000, &ranges, &Manual(-8))?;
        assert!(result.issues.is_empty());
        assert_eq!(result.biased_cases[&0x1000], (0x1004, 0x100c));
        assert_eq!(result.cases[&0x100c].bytes.len(), 8);
        assert!(result.candidates.iter().any(|ins| ins.address == 0x100a));
        let incomplete = Image::fixture(0x1000, raw, vec![0x1003, 0x100c]);
        for (image, bias) in [(&image, 0), (&incomplete, -8)] {
            assert!(
                decode(image, &decoder, 0x1000, &ranges, &Manual(bias))?
                    .cases
                    .is_empty()
            );
        }
        Ok(())
    }

    #[test]
    fn unvisited_instructions_are_candidates_not_reachability_claims() -> Result<()> {
        for raw in [
            "eb05b82a000000c3",         // frameless Exit
            "558beceb05b82a0000005dc3", // framed Exit
        ] {
            let code = bytes(raw);
            let end = 0x1000 + code.len() as u32;
            let image = Image::fixture(0x1000, code, vec![]);
            let flow = decode(
                &image,
                &Decoder::new()?,
                0x1000,
                &[(0x1000, end)],
                &Symbols::default(),
            )?;
            assert!(!flow.candidates.is_empty());
            assert!(flow.candidates.iter().all(|candidate| {
                flow.instructions.iter().all(|reached| {
                    candidate.end() <= reached.address || reached.end() <= candidate.address
                })
            }));
            assert_eq!(
                flow.instructions
                    .iter()
                    .chain(&flow.candidates)
                    .map(|i| i.bytes.len())
                    .sum::<usize>(),
                (end - 0x1000) as usize
            );
        }
        Ok(())
    }

    #[test]
    fn undecodable_gap_stays_unclassified_and_linker_padding_is_not_a_body() -> Result<()> {
        let image = Image::fixture(0x1000, bytes("eb010fc39090"), vec![]);
        let flow = decode(
            &image,
            &Decoder::new()?,
            0x1000,
            &[(0x1000, 0x1006)],
            &Symbols::default(),
        )?;
        assert!(flow.candidates.is_empty());
        assert_eq!(flow.instructions.last().unwrap().end(), 0x1004);
        Ok(())
    }

    #[test]
    fn independent_code_entries_must_fit_owned_instruction_boundaries() -> Result<()> {
        struct Entries(Vec<u32>);
        impl Resolver for Entries {
            fn name(&self, _: u32) -> String {
                String::new()
            }
            fn terminal(&self, _: u32) -> bool {
                false
            }
            fn code_entries(&self, _: u32) -> &[u32] {
                &self.0
            }
        }
        let image = Image::fixture(0x1000, bytes("b800000000c3"), vec![]);
        for entry in [0x1001, 0x1006] {
            let flow = decode(
                &image,
                &Decoder::new()?,
                0x1000,
                &[(0x1000, 0x1006)],
                &Entries(vec![entry]),
            )?;
            assert!(!flow.issues.is_empty(), "invalid code entry {entry:#x}");
        }
        let flow = decode(
            &image,
            &Decoder::new()?,
            0x1000,
            &[(0x1000, 0x1006)],
            &Entries(vec![0x1005]),
        )?;
        assert!(flow.issues.is_empty());
        Ok(())
    }

    #[test]
    fn unknown_indirect_jump_is_not_proof() -> Result<()> {
        let image = Image::fixture(0x1000, bytes("ffe0"), vec![]);
        let result = decode(
            &image,
            &Decoder::new()?,
            0x1000,
            &[(0x1000, 0x1002)],
            &Symbols::default(),
        )?;
        assert_eq!(result.issues, ["Indirect branch/table at 0x1000"]);
        Ok(())
    }
    #[test]
    fn declared_procedure_variable_tail_retains_only_owned_compiler_return() -> Result<()> {
        // JMP [saved procedure]; D7's dormant RET; unrelated code afterward.
        let image = Image::fixture(0x1000, bytes("ff2580200000c340c3"), vec![0x1002]);
        let mut symbols = Symbols::default();
        symbols.procedure_variables.insert(0x2080);
        for (end, addresses) in [
            (0x1006, vec![0x1000]),
            (0x1007, vec![0x1000, 0x1006]),
            (0x1009, vec![0x1000, 0x1006]),
        ] {
            let result = decode(&image, &Decoder::new()?, 0x1000, &[(0x1000, end)], &symbols)?;
            assert!(result.issues.is_empty(), "{:?}", result.issues);
            assert_eq!(
                result
                    .instructions
                    .iter()
                    .map(|i| i.address)
                    .collect::<Vec<_>>(),
                addresses
            );
        }
        Ok(())
    }
    #[test]
    fn procedure_tail_needs_type_relocation_and_unindexed_memory() -> Result<()> {
        for (code, relocations, declared) in [
            ("ff2580200000c3", vec![0x1002], false),
            ("ff2580200000c3", vec![], true),
            ("ff248580200000c3", vec![0x1003], true),
            ("ff6080c3", vec![], true),
            ("ffe0c3", vec![], true),
        ] {
            let raw = bytes(code);
            let end = 0x1000 + raw.len() as u32;
            let image = Image::fixture(0x1000, raw, relocations);
            let mut symbols = Symbols::default();
            if declared {
                symbols.procedure_variables.insert(0x2080);
            }
            let result = decode(&image, &Decoder::new()?, 0x1000, &[(0x1000, end)], &symbols)?;
            assert_eq!(result.issues, ["Indirect branch/table at 0x1000"], "{code}");
            assert_eq!(result.instructions.len(), 1, "{code}");
        }
        Ok(())
    }
}
