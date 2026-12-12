//! Relocation-aware function comparison. Unknown evidence never proves a match.
#[cfg(test)]
use crate::native::image::Image;
use crate::{
    matching::symbols::{FlowSymbols, Symbols, hex},
    native::flow,
    native::x86::{Decoder, indexed_operand_scales},
};
use anyhow::{Result, ensure};
use capstone::{
    RegId,
    arch::x86::{X86Insn::X86_INS_LEA, X86OperandType::*},
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
#[path = "compare.rs"]
mod comparison;
pub use comparison::*;
mod imports;
mod paired;
mod stock;
mod substitutes;
mod value;
pub use value::{Identity, LiteralKind, TableKind};

#[cfg(test)]
mod chunk_tests {
    use super::*;

    #[test]
    fn unreachable_indexed_tail_remains_in_native_coverage_denominator() -> Result<()> {
        let native = Image::fixture(0x1000, vec![0xc3, 0x90, 0x90], vec![]);
        let rebuilt = Image::fixture(0x2000, vec![0xc3, 0x90, 0x90], vec![]);
        let symbols = Symbols::fixture(&native, &rebuilt);
        let decoder = Decoder::new()?;
        let left = function(0, 0x1000, &[(0x1000, 0x1003)], &symbols, &decoder, true)?;
        let right = function(1, 0x2000, &[(0x2000, 0x2003)], &symbols, &decoder, true)?;
        assert_eq!(left.data.len(), 3);
        assert_eq!(right.data.len(), 1);
        let report = compare("fixture", &left, &right);
        assert_eq!(report.original_bytes, 3);
        assert_eq!(report.denominator(), 3);
        assert!(!report.exact);
        assert!(
            report
                .unresolved
                .iter()
                .any(|issue| issue.contains("2 indexed trailing bytes"))
        );
        Ok(())
    }

    #[test]
    fn contiguous_owned_chunks_can_split_an_instruction_but_gaps_stay_unresolved() -> Result<()> {
        let image = Image::fixture_memory_dump(0x1000, vec![0xb8, 1, 0, 0, 0, 0x90, 0xc3]);
        let symbols = Symbols::fixture(&image, &image);
        let decoder = Decoder::new()?;
        let body = function(
            0,
            0x1000,
            &[(0x1000, 0x1002), (0x1002, 0x1007)],
            &symbols,
            &decoder,
            false,
        )?;
        assert_eq!(body.data.len(), 7);
        assert!(body.issues.is_empty());
        let gap = function(
            0,
            0x1000,
            &[(0x1000, 0x1005), (0x1006, 0x1007)],
            &symbols,
            &decoder,
            false,
        )?;
        assert!(
            gap.issues
                .iter()
                .any(|issue| issue.contains("Additional owned chunks"))
        );
        Ok(())
    }

    #[test]
    fn unreached_bytes_require_paired_bytes_and_matching_relocations() -> Result<()> {
        // Neither a frame shape nor a compiler-specific result slot is needed.
        let code = [0xeb, 5, 0xb8, 42, 0, 0, 0, 0xc3];
        let decoder = Decoder::new()?;
        let native = Image::fixture(0x1000, code.to_vec(), Vec::new());
        for (changed, relocations, exact) in [
            (code.to_vec(), vec![], true),
            ([0xeb, 5, 0xb8, 43, 0, 0, 0, 0xc3].to_vec(), vec![], false),
            (code.to_vec(), vec![0x2002], false),
        ] {
            let rebuilt = Image::fixture(0x2000, changed, relocations);
            let symbols = Symbols::fixture(&native, &rebuilt);
            let left = function(0, 0x1000, &[(0x1000, 0x1008)], &symbols, &decoder, true)?;
            let right = function(1, 0x2000, &[(0x2000, 0x2008)], &symbols, &decoder, true)?;
            assert_eq!(left.candidate_ranges, [(2, 5)]);
            assert_eq!(compare("fixture", &left, &right).exact, exact);
            assert_eq!(
                ExactBody::from_function(&left)
                    .and_then(|p| { p.compare("fixture", 0x1000, 0x2000, 0x2008, &symbols) })
                    .is_some(),
                exact
            );
        }
        Ok(())
    }

    #[test]
    fn relative_operands_in_unvisited_bytes_need_independent_code_entries() -> Result<()> {
        let image = |base, displacement: i32| {
            let mut code = vec![0xeb, 5, 0xe8];
            code.extend(displacement.to_le_bytes());
            code.push(0xc3);
            Image::fixture(base, code, vec![])
        };
        let native = image(0x1000, 0x19);
        let rebuilt = image(0x2000, 0x29);
        let decoder = Decoder::new()?;
        for (native_witness, rebuilt_witness, expected) in [
            (false, false, false),
            // The compiler MAP proves only the rebuilt bytes are code; it must
            // never authorize rewriting call-shaped data in the native gap.
            (false, true, false),
            (true, false, false),
            (true, true, true),
        ] {
            let mut symbols = Symbols::fixture(&native, &rebuilt);
            symbols.evidence.names.insert(0x1020, "Probe.Helper".into());
            symbols.linked.insert(0x2030, 0x1020);
            if native_witness {
                symbols.evidence.code_entries[0].insert(0x1000, vec![0x1002]);
            }
            if rebuilt_witness {
                symbols.evidence.code_entries[1].insert(0x2000, vec![0x2002]);
            }
            let left = function(0, 0x1000, &[(0x1000, 0x1008)], &symbols, &decoder, true)?;
            let right = function(1, 0x2000, &[(0x2000, 0x2008)], &symbols, &decoder, true)?;
            assert_eq!(compare("fixture", &left, &right).exact, expected);
            assert_eq!(
                ExactBody::from_function(&left)
                    .unwrap()
                    .compare("fixture", 0x1000, 0x2000, 0x2008, &symbols)
                    .is_some(),
                expected && !native_witness
            );
        }
        Ok(())
    }

    #[test]
    fn inline_data_addressed_through_an_offset_never_gets_relative_normalization() -> Result<()> {
        let image = |base: u32, displacement: i32, dump| {
            let mut bytes = vec![0xb8];
            bytes.extend((base + 8).to_le_bytes());
            // Compute the data address from a code label plus two. The data
            // happens to decode as CALL, but has no direct incoming relocation.
            bytes.extend([0x83, 0xc0, 2, 0xeb, 5, 0xe8]);
            bytes.extend(displacement.to_le_bytes());
            bytes.push(0xc3);
            if dump {
                Image::fixture_memory_dump(base, bytes)
            } else {
                Image::fixture(base, bytes, vec![base + 1])
            }
        };
        let decoder = Decoder::new()?;
        for dump in [false, true] {
            let native = image(0x1000, 0x11, dump);
            let rebuilt = image(0x2000, 0x21, false);
            let mut symbols = Symbols::fixture(&native, &rebuilt);
            symbols.evidence.names.insert(0x1020, "Probe.Helper".into());
            symbols.linked.insert(0x2030, 0x1020);
            let left = function(0, 0x1000, &[(0x1000, 0x1010)], &symbols, &decoder, true)?;
            let right = function(1, 0x2000, &[(0x2000, 0x2010)], &symbols, &decoder, true)?;
            assert!(!compare("inline data", &left, &right).exact);
            assert!(
                ExactBody::from_function(&left)
                    .unwrap()
                    .compare("inline data", 0x1000, 0x2000, 0x2010, &symbols)
                    .is_none()
            );
        }
        Ok(())
    }

    #[test]
    fn dormant_code_normalizes_only_aligned_relocations_with_matching_targets() -> Result<()> {
        let image = |base: u32, pointer: u32, relocation: u32| {
            let mut bytes = vec![0xeb, 5, 0xb8];
            bytes.extend(pointer.to_le_bytes());
            bytes.push(0xc3);
            Image::fixture(base, bytes, vec![base + relocation])
        };
        let native = image(0x1000, 0x1100, 3);
        let decoder = Decoder::new()?;
        for (pointer, relocation, expected) in
            [(0x2100, 3, true), (0x2104, 3, false), (0x2100, 4, false)]
        {
            let rebuilt = image(0x2000, pointer, relocation);
            let mut symbols = Symbols::fixture(&native, &rebuilt);
            symbols
                .evidence
                .names
                .extend([(0x1100, "Unit.Value".into()), (0x1104, "Unit.Other".into())]);
            symbols.linked.extend([(0x2100, 0x1100), (0x2104, 0x1104)]);
            let original = function(0, 0x1000, &[(0x1000, 0x1008)], &symbols, &decoder, true)?;
            let linked = function(1, 0x2000, &[(0x2000, 0x2008)], &symbols, &decoder, true)?;
            assert_eq!(
                compare("dormant relocation", &original, &linked).exact,
                expected
            );
            let exact = ExactBody::from_function(&original).unwrap();
            assert_eq!(
                exact
                    .compare("dormant relocation", 0x1000, 0x2000, 0x2008, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reference {
    pub offset: usize,
    pub size: usize,
    pub identity: Identity,
    pub relative: bool,
    pub width: usize,
    pub literal: bool,
    pub index_scale: i64,
    pub indexed_target: Option<u32>,
    /// Unvisited bytes may be data: their relative encodings cannot be rewritten.
    #[serde(default)]
    pub fixed_encoding: bool,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Instruction {
    pub address: u32,
    pub raw: Vec<u8>,
    pub text: String,
    pub token: Value,
    pub fuzzy: Value,
    pub refs: Vec<Reference>,
    pub call: Option<String>,
    pub branch: Option<String>,
    pub writes: Vec<Value>,
    pub constants: Vec<Value>,
    pub reads: Vec<Value>,
}
impl Instruction {
    pub fn diagnostic_text(&self) -> String {
        let mut text = self.text.clone();
        for reference in &self.refs {
            let value = reference.identity.string_literal();
            if let Some(value) = value {
                let value = value.strip_suffix('\0').unwrap_or(&value);
                text.push_str(&format!(" ; {value:?}"));
            }
        }
        text
    }
}
#[derive(Serialize, Deserialize)]
pub struct Function {
    pub address: u32,
    pub data: Vec<u8>,
    pub instructions: Vec<Instruction>,
    pub issues: Vec<String>,
    pub literal_aliases: Vec<(usize, usize)>,
    #[serde(default)]
    relocations: Vec<u32>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    candidate_ranges: Vec<(usize, usize)>,
}
// Diagnostics and ABI argument tracking merge the byte/word variants of the
// four general-purpose registers while retaining other register names verbatim.
fn register_family(decoder: &Decoder, reg: RegId) -> String {
    use capstone::arch::x86::X86Reg::*;
    let family = crate::native::x86::family(reg) as u32;
    decoder.reg_name(match family {
        X86_REG_EAX | X86_REG_EBX | X86_REG_ECX | X86_REG_EDX => RegId(family as u16),
        _ => reg,
    })
}

fn register(
    decoder: &Decoder,
    reg: RegId,
    relaxed: bool,
    registers: &mut BTreeMap<String, usize>,
) -> String {
    let name = decoder.reg_name(reg);
    if !relaxed
        || name.is_empty()
        || ["esp", "ebp"].contains(&name.as_str())
        || ["st(", "fp", "xmm"].iter().any(|p| name.starts_with(p))
    {
        return name;
    }
    let family = register_family(decoder, reg);
    let n = registers.len();
    let index = *registers.entry(family).or_insert(n);
    let width = if name.starts_with('e') {
        32
    } else if name.ends_with(['l', 'h']) {
        8
    } else {
        16
    };
    format!(
        "r{index}:{width}{}",
        if name.ends_with('h') { ":high" } else { "" }
    )
}
pub fn tuple_repr(value: &Value) -> String {
    match value {
        Value::Array(a) => format!(
            "({}{})",
            a.iter().map(tuple_repr).collect::<Vec<_>>().join(", "),
            if a.len() == 1 { "," } else { "" }
        ),
        Value::String(s) => format!("'{}'", s.replace('\\', "\\\\").replace('\'', "\\'")),
        Value::Null => "None".into(),
        _ => value.to_string(),
    }
}
pub fn function(
    image_id: usize,
    start: u32,
    ranges: &[(u32, u32)],
    symbols: &Symbols,
    decoder: &Decoder,
    diagnostics: bool,
) -> Result<Function> {
    let image = symbols.images[image_id];
    // IDA can split one contiguous body at a PE section boundary, including
    // through an instruction. Coalesce only adjacent/overlapping owned bytes;
    // gaps still require independent exception/tail evidence.
    let ranges = crate::native::intervals::merge(ranges.to_vec())?;
    let decoded = flow::decode(
        image,
        decoder,
        start,
        &ranges,
        &FlowSymbols {
            symbols,
            image: image_id,
        },
    )?;
    decoded_function(
        image_id,
        start,
        &ranges,
        symbols,
        decoder,
        diagnostics,
        decoded,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn decoded_function(
    image_id: usize,
    start: u32,
    ranges: &[(u32, u32)],
    symbols: &Symbols,
    decoder: &Decoder,
    diagnostics: bool,
    mut decoded: flow::Flow,
    paired: bool,
) -> Result<Function> {
    let image = symbols.images[image_id];
    let candidate_ranges = decoded
        .candidates
        .iter()
        .map(|i| ((i.address - start) as usize, i.bytes.len()))
        .collect::<Vec<_>>();
    let candidates: BTreeSet<_> = decoded.candidates.iter().map(|i| i.address).collect();
    decoded.instructions.append(&mut decoded.candidates);
    decoded.instructions.sort_by_key(|i| i.address);
    let mut issues = decoded.issues;
    ensure!(
        !decoded.instructions.is_empty(),
        "No instructions at {start:#x}"
    );
    let decoded_end = decoded
        .instructions
        .iter()
        .map(|i| i.end())
        .chain(decoded.tables.iter().map(|(a, b)| *a + b.len() as u32))
        .chain(decoded.cases.iter().map(|(a, t)| *a + t.bytes.len() as u32))
        .max()
        .unwrap();
    // A failed native decode still owns its indexed bytes. Preserve their
    // coverage denominator instead of silently shortening the reported body.
    let end = if image_id == 0 {
        decoded_end.max(ranges[0].1)
    } else {
        decoded_end
    };
    if ranges.len() > 1 {
        issues.push("Additional owned chunks need exception/tail validation".into());
    }
    let data = image.read_exact(start, (end - start) as usize)?.to_vec();
    let mut occupied = vec![false; (decoded_end - start) as usize];
    for (address, size) in decoded
        .instructions
        .iter()
        .map(|i| (i.address, i.bytes.len()))
        .chain(decoded.tables.iter().map(|(a, b)| (*a, b.len())))
        .chain(decoded.cases.iter().map(|(a, t)| (*a, t.bytes.len())))
    {
        for p in address..address.saturating_add(size as u32) {
            if let Some(slot) = p
                .checked_sub(start)
                .and_then(|p| occupied.get_mut(p as usize))
            {
                *slot = true;
            }
        }
    }
    let holes = occupied.iter().filter(|b| !**b).count();
    if holes > 0 {
        issues.push(format!(
            "{holes} internal bytes require table/exception metadata validation"
        ));
    }
    if image_id == 0 && ranges[0].1 > decoded_end {
        issues.push(format!(
            "{} indexed trailing bytes are unreachable from the entry",
            ranges[0].1 - decoded_end
        ));
    }
    let mut registers = BTreeMap::new();
    let mut slots = BTreeMap::new();
    let labels = decoded
        .instructions
        .iter()
        .enumerate()
        .map(|(i, ins)| (ins.address, i))
        .collect::<BTreeMap<_, _>>();
    let case_names = decoded
        .cases
        .iter()
        .enumerate()
        .filter_map(|(i, (a, t))| Some((*a, Identity::Table(TableKind::parse(&t.kind)?, i))))
        .collect::<BTreeMap<_, _>>();
    let (mut literal_widths, literal_aliases) =
        literals::arguments(&decoded.instructions, symbols, image_id, decoder);
    literal_widths.extend(literals::copies(
        &decoded.instructions,
        symbols,
        image_id,
        decoder,
    ));
    let bitset_widths = literals::bitsets(&decoded.instructions, decoder);
    let scales = indexed_operand_scales(&decoded.instructions, |call, reg| {
        let Some(Imm(target)) = call.operands.first().map(|op| &op.op_type) else {
            return false;
        };
        symbols
            .native_address(image_id, *target as u32)
            .is_some_and(|a| symbols.short_comparisons.contains(&a))
            && literals::leaf_ignores_register(call, symbols, image_id, decoder, reg)
    });
    let trailing = literals::trailing_identity(symbols, image_id, start, end, ranges[0].1);
    let unknown = |address| Identity::Unknown {
        image: Some(image_id),
        address,
    };
    let local = |address: u32| labels.get(&address).copied().map(Identity::Local);
    let local_pointer = |address: u32| {
        (paired && (start..end).contains(&address)).then(|| Identity::BodyOffset(address - start))
    };
    let mut result = Vec::new();
    for ins in decoded.instructions {
        let (mut refs, mut strict, mut relaxed, mut writes, mut constants, mut reads) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let (mut call, mut branch) = (None, None);
        for (index, op) in ins.operands.iter().enumerate() {
            match op.op_type {
                Reg(reg) => {
                    if diagnostics {
                        strict.push(json!([
                            "reg",
                            op.size,
                            register(decoder, reg, false, &mut registers)
                        ]));
                        relaxed.push(json!([
                            "reg",
                            op.size,
                            register(decoder, reg, true, &mut registers)
                        ]));
                    }
                }
                Imm(value) => {
                    let address = value as u32;
                    let operand;
                    if ins.call
                        || ins.jump
                        || image.relocated(ins.address + ins.imm_offset as u32)
                        || ins.imm_size == 4
                            && (matches!(ins.mnemonic.as_str(), "mov" | "push")
                                || ins.mnemonic == "add"
                                    && (local(address).is_some()
                                        || symbols
                                            .identity(image_id, address, 0, true, 0)
                                            .is_some()))
                            && image.absolute_pointer(ins.address + ins.imm_offset as u32)
                    {
                        let relative = ins.call || ins.jump;
                        let width = if relative {
                            0
                        } else {
                            literal_widths.get(&ins.address).copied().unwrap_or(0)
                        };
                        let scale = if relative {
                            0
                        } else {
                            scales.get(&(ins.address, index)).copied().unwrap_or(0)
                        };
                        let ident = local(address)
                            .or_else(|| (!relative).then(|| local_pointer(address)).flatten())
                            .or_else(|| {
                                trailing
                                    .as_ref()
                                    .filter(|_| {
                                        !relative
                                            && width == 0
                                            && scale == 0
                                            && address == end
                                            && image.relocated(ins.address + ins.imm_offset as u32)
                                    })
                                    .cloned()
                            })
                            .or_else(|| {
                                case_names
                                    .get(&address)
                                    .filter(|name| {
                                        !relative
                                            && matches!(
                                                name,
                                                Identity::Table(TableKind::Assembler, _)
                                            )
                                    })
                                    .cloned()
                            })
                            .or_else(|| {
                                symbols.identity(image_id, address, width, !relative, scale)
                            });
                        let ident = ident.unwrap_or_else(|| unknown(address));
                        refs.push(Reference {
                            offset: ins.imm_offset as usize,
                            size: ins.imm_size as usize,
                            identity: ident.clone(),
                            relative,
                            width,
                            literal: !relative,
                            index_scale: scale,
                            indexed_target: None,
                            fixed_encoding: relative && candidates.contains(&ins.address),
                        });
                        operand = json!([
                            if relative { "target" } else { "address" },
                            ident.to_string()
                        ]);
                        if ins.call {
                            call = Some(ident.to_string());
                        } else if ins.jump {
                            branch = Some(ins.mnemonic.clone());
                        }
                    } else {
                        // Capstone presents sign-extended imm8 operands as signed,
                        // but the equivalent full-width encoding may be unsigned.
                        // Compare the effective operand bits in diagnostics only;
                        // exact matching still checks the original instruction bytes.
                        let value = match op.size {
                            1 => value as u8 as i64,
                            2 => value as u16 as i64,
                            4 => value as u32 as i64,
                            _ => value,
                        };
                        operand = json!(["imm", op.size, value]);
                        constants.push(json!([ins.mnemonic, value]));
                    }
                    if diagnostics {
                        strict.push(operand.clone());
                        relaxed.push(operand);
                    }
                }
                Mem(mem) => {
                    // An absolute/index-only address already defaults to DS.
                    // An explicit DS prefix changes its encoding, not its target.
                    // Keep FS/GS and DS-over-stack-base operands distinct.
                    let redundant_ds = mem.base().0 == 0 && decoder.reg_name(mem.segment()) == "ds";
                    let data_segment = mem.segment().0 == 0 || redundant_ds;
                    let mut displacement = json!(mem.disp());
                    let write = op.access.is_some_and(|a| a.is_writable());
                    if image.relocated(ins.address + ins.disp_offset as u32)
                        || image.is_memory_dump()
                            && ins.disp_size == 4
                            && data_segment
                            && (symbols.states[image_id].arrays.contains(mem.disp() as u32)
                                || symbols
                                    .native_address(image_id, mem.disp() as u32)
                                    .is_some_and(|a| symbols.evidence.arrays.contains_key(&a)))
                        || ins.disp_size == 4
                            && data_segment
                            && case_names.contains_key(&(mem.disp() as u32))
                        || ins.disp_size == 4
                            && mem.base().0 == 0
                            && data_segment
                            && image.absolute_pointer(ins.address + ins.disp_offset as u32)
                        || (mem.base().0 == 0 && mem.index().0 == 0 && data_segment)
                    {
                        let address = mem.disp() as u32;
                        let width = bitset_widths
                            .get(&ins.address)
                            .copied()
                            .unwrap_or(op.size as usize);
                        let scale = scales.get(&(ins.address, index)).copied().unwrap_or(0);
                        let native_site = if image_id == 0 {
                            Some(ins.address)
                        } else {
                            symbols
                                .linked
                                .get(&start)
                                .and_then(|base| base.checked_add(ins.address - start))
                        };
                        let indexed_target = native_site.and_then(|site| {
                            let target = symbols.evidence.indexed_references.get(&site).copied()?;
                            let native_bytes =
                                symbols.images[0].read_exact(site, ins.bytes.len()).ok()?;
                            let displacement = ins.disp_offset as usize
                                ..ins.disp_offset as usize + ins.disp_size as usize;
                            native_bytes
                                .iter()
                                .zip(&ins.bytes)
                                .enumerate()
                                .all(|(i, (a, b))| displacement.contains(&i) || a == b)
                                .then_some(target)
                        });
                        let width = if ins.is(X86_INS_LEA)
                            && indexed_target.is_some()
                            && native_site.is_some_and(|site| {
                                symbols.evidence.stock_index_shapes.contains_key(&site)
                            }) {
                            0
                        } else {
                            width
                        };
                        let ident = if let Some(site) =
                            native_site.filter(|_| indexed_target.is_some())
                        {
                            symbols.indexed_identity(image_id, address, width, scale, site, !write)
                        } else {
                            let table = decoded
                                .biased_cases
                                .get(&ins.address)
                                .filter(|&&(operand, _)| operand == address)
                                .map_or(address, |&(_, table)| table);
                            case_names
                                .get(&table)
                                .cloned()
                                .or_else(|| local_pointer(address))
                                .or_else(|| {
                                    symbols.identity(image_id, address, width, !write, scale)
                                })
                        };
                        let ident = ident.unwrap_or_else(|| unknown(address));
                        refs.push(Reference {
                            offset: ins.disp_offset as usize,
                            size: ins.disp_size as usize,
                            identity: ident.clone(),
                            relative: false,
                            width,
                            literal: !write,
                            index_scale: scale,
                            indexed_target,
                            fixed_encoding: false,
                        });
                        displacement = json!(ident.to_string());
                    }
                    if !diagnostics {
                        continue;
                    }
                    let mut memory = |relax| {
                        let mut offset = displacement.clone();
                        if relax
                            && decoder.reg_name(mem.base()) == "ebp"
                            && mem.index().0 == 0
                            && offset.as_i64().is_some_and(|n| n < 0)
                        {
                            let count = slots.len();
                            let n = *slots.entry(offset.as_i64().unwrap()).or_insert(count);
                            offset = json!(format!("slot{n}"));
                        }
                        json!([
                            "mem",
                            op.size,
                            if redundant_ds {
                                String::new()
                            } else {
                                decoder.reg_name(mem.segment())
                            },
                            register(decoder, mem.base(), relax, &mut registers),
                            register(decoder, mem.index(), relax, &mut registers),
                            mem.scale(),
                            offset
                        ])
                    };
                    strict.push(memory(false));
                    relaxed.push(memory(true));
                    let stack = ["esp", "ebp"].contains(&decoder.reg_name(mem.base()).as_str());
                    if !write && ins.mnemonic != "lea" && !stack {
                        reads.push(json!([ins.mnemonic, op.size, displacement, mem.scale()]));
                    }
                    if write && !stack {
                        writes.push(json!([ins.mnemonic, op.size, displacement, mem.scale()]));
                    }
                }
                _ => (),
            }
        }
        if ins.call && call.is_none() {
            call = Some(format!("indirect:{}", tuple_repr(&json!(strict))));
        }
        if ins.ret {
            let imm = ins
                .operands
                .first()
                .and_then(|o| {
                    if let Imm(n) = o.op_type {
                        Some(n)
                    } else {
                        None
                    }
                })
                .unwrap_or(0);
            branch = Some(format!("ret:{imm}"));
        }
        for r in &refs {
            if !r.identity.is_resolved() {
                issues.push(format!(
                    "Unresolved reference at {:#x}: {}",
                    ins.address, r.identity
                ));
            }
        }
        strict.insert(0, json!(ins.mnemonic));
        relaxed.insert(0, json!(ins.mnemonic));
        result.push(Instruction {
            address: ins.address,
            raw: ins.bytes,
            text: if diagnostics { ins.text } else { String::new() },
            token: Value::Array(strict),
            fuzzy: Value::Array(relaxed),
            refs,
            call,
            branch,
            writes,
            constants,
            reads,
        });
    }
    // Exception and case tables share pointer normalization, but only exception
    // dispatch entries may name non-local targets or the nil catch-all class.
    for (address, raw, kind) in decoded
        .tables
        .into_iter()
        .map(|(address, raw)| (address, raw, "exception_dispatch".to_owned()))
        .chain(
            decoded
                .cases
                .into_iter()
                .map(|(address, table)| (address, table.bytes, table.kind)),
        )
    {
        let exception = kind == "exception_dispatch";
        let mut refs = Vec::new();
        let mut token = vec![json!(kind)];
        if exception {
            token.push(json!(u32::from_le_bytes(raw[..4].try_into()?)));
        }
        if exception || kind == "case_targets" {
            for offset in ((if exception { 4 } else { 0 })..raw.len()).step_by(4) {
                let value = u32::from_le_bytes(raw[offset..offset + 4].try_into()?);
                let ident = if exception
                    && offset % 8 == 4
                    && value == 0
                    && !image.relocated(address + offset as u32)
                {
                    Some(Identity::CatchAll)
                } else {
                    local(value).or_else(|| {
                        exception
                            .then(|| symbols.identity(image_id, value, 0, false, 0))
                            .flatten()
                    })
                };
                let resolved = ident.is_some();
                if !resolved {
                    issues.push(format!(
                        "Unresolved {} table reference at {:#x}",
                        if exception { "exception" } else { "case" },
                        address + offset as u32
                    ));
                }
                refs.push(Reference {
                    offset,
                    size: 4,
                    identity: ident.unwrap_or(Identity::Unknown {
                        image: None,
                        address: value,
                    }),
                    relative: false,
                    width: 0,
                    literal: false,
                    index_scale: 0,
                    indexed_target: None,
                    fixed_encoding: false,
                });
            }
            token.extend(refs.iter().map(|r| json!(r.identity.to_string())));
        } else if paired && kind == "asm_data" {
            let mut cursor = address;
            let limit = address + raw.len() as u32;
            for &site in &image.relocations[image.relocations.partition_point(|&ea| ea < address)..]
            {
                if site >= limit {
                    break;
                }
                ensure!(
                    cursor <= site && limit - site >= 4,
                    "Invalid inline data relocation at {site:#x}"
                );
                let target = image.u32(site).unwrap();
                let identity = local_pointer(target)
                    .or_else(|| symbols.identity(image_id, target, 0, false, 0))
                    .unwrap_or_else(|| unknown(target));
                if !identity.is_resolved() {
                    issues.push(format!("Unresolved inline data pointer at {site:#x}"));
                }
                refs.push(Reference {
                    offset: (site - address) as usize,
                    size: 4,
                    identity,
                    relative: false,
                    width: 0,
                    literal: false,
                    index_scale: 0,
                    indexed_target: None,
                    fixed_encoding: false,
                });
                cursor = site + 4;
            }
            token.push(json!(hex(&raw)));
        } else {
            token.push(json!(hex(&raw)));
        }
        let text = if exception {
            format!(
                "{kind} {}",
                refs.iter()
                    .map(|r| r.identity.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        } else {
            format!("{kind} {}", tuple_repr(&json!(&token[1..])))
        };
        result.push(Instruction {
            address,
            raw,
            text,
            token: Value::Array(token.clone()),
            fuzzy: Value::Array(token),
            refs,
            call: None,
            branch: None,
            writes: vec![],
            constants: vec![],
            reads: vec![],
        });
    }
    result.sort_by_key(|i| i.address);
    let absolute_sites: BTreeSet<_> = result
        .iter()
        .flat_map(|i| {
            i.refs
                .iter()
                .filter(|r| !r.relative && r.size == 4 && r.identity != Identity::CatchAll)
                .map(move |r| i.address - start + r.offset as u32)
        })
        .collect();
    let relocations: Vec<_> = if image.is_memory_dump() && image.relocations.is_empty() {
        absolute_sites.iter().copied().collect()
    } else {
        image
            .relocations
            .iter()
            .copied()
            .filter(|&site| start <= site && site < end)
            .map(|site| site - start)
            .collect()
    };
    for &site in &relocations {
        if !absolute_sites.contains(&site) {
            issues.push(format!(
                "Relocation at {:#x} does not name a decoded pointer operand",
                start + site
            ));
        }
    }
    issues.sort();
    issues.dedup();
    Ok(Function {
        address: start,
        data,
        instructions: result,
        issues,
        literal_aliases: literal_aliases
            .into_iter()
            .map(|(a, b)| ((a - start) as usize, (b - start) as usize))
            .collect(),
        candidate_ranges,
        relocations,
    })
}
struct Fixup<'a> {
    offset: usize,
    instruction_end: usize,
    reference: &'a Reference,
}
pub struct ExactBody<'a> {
    data: &'a [u8],
    references: Vec<Fixup<'a>>,
    relocations: &'a [u32],
    literal_aliases: &'a [(usize, usize)],
}
impl<'a> ExactBody<'a> {
    pub fn from_function(original: &'a Function) -> Option<Self> {
        // The byte fast path does not decode rebuilt control flow.
        if !original.issues.is_empty() {
            return None;
        }
        let mut references = Vec::new();
        for i in &original.instructions {
            for r in &i.refs {
                if !r.identity.is_resolved() {
                    return None;
                }
                references.push(Fixup {
                    offset: (i.address - original.address) as usize + r.offset,
                    instruction_end: (i.address - original.address) as usize + i.raw.len(),
                    reference: r,
                });
            }
        }
        Some(Self {
            data: &original.data,
            references,
            relocations: &original.relocations,
            literal_aliases: &original.literal_aliases,
        })
    }
    pub fn compare(
        &self,
        name: &str,
        native_start: u32,
        address: u32,
        end: u32,
        symbols: &Symbols,
    ) -> Option<Comparison> {
        // Reviewed native roots do not establish the role of skipped rebuilt
        // bytes. The paired path must independently decode both sides first.
        if symbols.evidence.code_entries[0].contains_key(&native_start) {
            return None;
        }
        let rebuilt = symbols.images[1];
        let size = self.data.len();
        if address.checked_add(size as u32)? > end {
            return None;
        }
        let raw = rebuilt.read_exact(address, size).ok()?;
        if self
            .literal_aliases
            .iter()
            .any(|&(l, r)| raw.get(l..l + 4) != raw.get(r..r + 4))
        {
            return None;
        }
        let lo = rebuilt.relocations.partition_point(|a| *a < address);
        let hi = rebuilt
            .relocations
            .partition_point(|a| *a < address + size as u32);
        if rebuilt.relocations[lo..hi]
            .iter()
            .map(|a| a - address)
            .ne(self.relocations.iter().copied())
        {
            return None;
        }
        let mut adjusted = raw.to_vec();
        for fixup in self
            .references
            .iter()
            .filter(|f| !f.reference.fixed_encoding)
        {
            let r = fixup.offset..fixup.offset + fixup.reference.size;
            adjusted
                .get_mut(r.clone())?
                .copy_from_slice(self.data.get(r)?);
        }
        if adjusted != self.data {
            return None;
        }
        for f in &self.references {
            let r = &f.reference;
            let left = read_int(self.data.get(f.offset..f.offset + r.size)?, r.relative);
            let right = read_int(raw.get(f.offset..f.offset + r.size)?, r.relative);
            if r.identity == Identity::CatchAll {
                if r.relative || r.size != 4 || left != 0 || right != 0 {
                    return None;
                }
            } else if r.identity.is_internal() {
                if r.relative {
                    if left != right {
                        return None;
                    }
                } else if right as u32
                    != address.wrapping_add(left as u32).wrapping_sub(native_start)
                {
                    return None;
                }
            } else {
                let target = if r.relative {
                    address
                        .wrapping_add(f.instruction_end as u32)
                        .wrapping_add(right as u32)
                } else {
                    right as u32
                };
                let identity = if r.indexed_target.is_some() {
                    let site = native_start
                        .checked_add(u32::try_from(f.offset.checked_sub(r.offset)?).ok()?)?;
                    symbols.indexed_identity(1, target, r.width, r.index_scale, site, r.literal)
                } else {
                    symbols.identity(1, target, r.width, r.literal, r.index_scale)
                };
                if identity.as_ref() != Some(&r.identity) {
                    return None;
                }
            }
        }
        Some(Comparison {
            name: name.into(),
            original_bytes: size,
            rebuilt_bytes: size,
            raw_equal: self.data.iter().zip(raw).filter(|(a, b)| a == b).count(),
            relocated_equal: size,
            instruction_score: 100.,
            fuzzy_score: 100.,
            exact: true,
            signals: vec![],
            unresolved: vec![],
            differences: vec![],
        })
    }
}
fn read_int(data: &[u8], signed: bool) -> i64 {
    let mut value = data
        .iter()
        .enumerate()
        .fold(0u64, |v, (i, b)| v | ((*b as u64) << (i * 8)));
    if signed && !data.is_empty() && data[data.len() - 1] & 0x80 != 0 {
        value |= u64::MAX << (data.len() * 8);
    }
    value as i64
}

#[cfg(test)]
mod proof_tests {
    use super::*;
    use crate::matching::symbols::DynamicArrayRtti;
    fn image(base: u32, literal: u32, opcode: u8, relocated: bool) -> Image {
        let mut data = vec![opcode];
        data.extend((base + 0x20).to_le_bytes());
        data.push(0xc3);
        data.resize(0x20, 0);
        data.extend(literal.to_le_bytes());
        Image::fixture(
            base,
            data,
            if relocated {
                vec![base + 1]
            } else {
                Vec::new()
            },
        )
    }
    fn identities<'a>(native: &'a Image, rebuilt: &'a Image) -> Symbols<'a> {
        Symbols::fixture(native, rebuilt)
    }
    fn record_type(base: u32, size: u32, count: u32) -> Image {
        let mut data = (base + 4).to_le_bytes().to_vec();
        data.extend([14, 0]);
        data.extend(size.to_le_bytes());
        data.extend(count.to_le_bytes());
        Image::fixture(base, data, vec![base])
    }
    fn resource_record(base: u32, identifier: u32) -> Image {
        let mut data = (base + 8).to_le_bytes().to_vec();
        data.extend(identifier.to_le_bytes());
        data.extend([0; 4]);
        data.extend(base.to_le_bytes());
        let mut image = Image::fixture(base, data, vec![base, base + 12]);
        image
            .resource_strings
            .insert((identifier, 0), vec![b'A', 0]);
        image
    }
    fn resource_identities<'a>(native: &'a Image, rebuilt: &'a Image) -> Symbols<'a> {
        let mut symbols = identities(native, rebuilt);
        symbols
            .evidence
            .names
            .insert(native.base + 8, "SysInit.HInstance".into());
        symbols.linked.insert(rebuilt.base + 8, native.base + 8);
        symbols
            .evidence
            .resource_string_descriptors
            .insert(native.base);
        symbols
    }
    #[test]
    fn resource_string_ids_require_reviewed_records_module_and_complete_language_payloads() {
        let native = resource_record(0x1000, 0xff81);
        let rebuilt = resource_record(0x2000, 0xff80);
        let symbols = resource_identities(&native, &rebuilt);
        assert_eq!(
            symbols.identity(0, 0x1000, 0, true, 0),
            symbols.identity(1, 0x2000, 0, true, 0)
        );
        assert_eq!(
            symbols.identity(0, 0x100c, 4, true, 0),
            symbols.identity(1, 0x200c, 4, true, 0)
        );
        assert!(
            symbols
                .identity(0, 0x1000, 0, true, 0)
                .unwrap()
                .to_string()
                .starts_with("resourcestring:")
        );
        for mut invalid in [
            resource_record(0x2000, 0x10000),
            Image::fixture(0x2000, vec![0; 7], vec![0x2000]),
            resource_record(0x2000, 0xff80),
            resource_record(0x2000, 0xff80),
            resource_record(0x2000, 0xff80),
            resource_record(0x2000, 0xff80),
        ]
        .into_iter()
        .enumerate()
        {
            match invalid.0 {
                2 => invalid.1.relocations.remove(0),
                3 => {
                    invalid.1.relocations.insert(1, 0x2004);
                    0
                }
                4 => {
                    invalid.1.resource_strings.clear();
                    0
                }
                5 => {
                    invalid
                        .1
                        .resource_strings
                        .insert((0xff80, 1033), vec![b'A', 0]);
                    0
                }
                _ => 0,
            };
            assert!(
                resource_identities(&native, &invalid.1)
                    .identity(1, 0x2000, 0, true, 0)
                    .is_none()
            );
        }
        let mut unknown = resource_identities(&native, &rebuilt);
        unknown.evidence.resource_string_descriptors.clear();
        assert!(unknown.identity(0, 0x1000, 0, true, 0).is_none());
        assert!(unknown.identity(1, 0x2000, 0, true, 0).is_none());
        let mut wrong_module = resource_identities(&native, &rebuilt);
        wrong_module
            .evidence
            .names
            .insert(0x1008, "Other.Module".into());
        assert!(wrong_module.identity(1, 0x2000, 0, true, 0).is_none());
        let mut wrong_payload = resource_record(0x2000, 0xff80);
        wrong_payload
            .resource_strings
            .insert((0xff80, 0), vec![b'B', 0]);
        assert!(
            resource_identities(&native, &wrong_payload)
                .identity(1, 0x2000, 0, true, 0)
                .is_none()
        );
    }
    #[test]
    fn exception_catch_all_requires_a_nil_unrelocated_class_and_owned_handler() -> Result<()> {
        let make = |base: u32, class: u32, relocate_class: bool, handler: u32| {
            let mut data = vec![0xe9];
            data.extend(0xfbu32.to_le_bytes());
            data.extend(1u32.to_le_bytes());
            data.extend(class.to_le_bytes());
            data.extend(handler.to_le_bytes());
            data.push(0xc3);
            data.resize(0x100, 0);
            data.push(0xc3);
            let mut relocations = vec![base + 13];
            if relocate_class {
                relocations.push(base + 9);
            }
            Image::fixture(base, data, relocations)
        };
        let native = make(0x1000, 0, false, 0x1011);
        let decoder = Decoder::new()?;
        for (class, relocated, handler, accepted) in [
            (0, false, 0x2011, true),
            (0, true, 0x2011, false),
            (0xdeadbeef, false, 0x2011, false),
            (0, false, 0, false),
        ] {
            let rebuilt = make(0x2000, class, relocated, handler);
            let mut symbols = identities(&native, &rebuilt);
            symbols
                .evidence
                .names
                .insert(0x1100, "System.@HandleOnException".into());
            symbols.linked.insert(0x2100, 0x1100);
            let original = function(0, 0x1000, &[(0x1000, 0x1012)], &symbols, &decoder, true)?;
            assert!(original.issues.is_empty(), "{:?}", original.issues);
            let linked = function(1, 0x2000, &[(0x2000, 0x2012)], &symbols, &decoder, true)?;
            assert_eq!(linked.issues.is_empty(), accepted, "{:?}", linked.issues);
            let exact = ExactBody::from_function(&original)
                .and_then(|body| body.compare("fixture", 0x1000, 0x2000, 0x2012, &symbols));
            assert_eq!(exact.is_some(), accepted);
        }
        Ok(())
    }
    #[test]
    fn unmanaged_record_rtti_accepts_zero_managed_fields() {
        let native = record_type(0x1000, 24, 0);
        let rebuilt = record_type(0x2000, 24, 0);
        let symbols = identities(&native, &rebuilt);
        for (image, address) in [(0, 0x1004), (1, 0x2004)] {
            assert_eq!(
                symbols
                    .identity(image, address, 0, true, 0)
                    .map(|id| id.to_string())
                    .as_deref(),
                Some("rtti:record:24:[]")
            );
        }
    }
    #[test]
    fn unmanaged_record_rtti_requires_valid_header_and_size() {
        let native = record_type(0x1000, 24, 0);
        for (size, count) in [(0, 0), (0x100001, 0), (24, 4097), (24, 1)] {
            let malformed = record_type(0x2000, size, count);
            assert!(
                identities(&native, &malformed)
                    .rtti(1, 0x2004, &[])
                    .is_none()
            );
        }
        for fault in 0..4 {
            let mut malformed = record_type(0x2000, 24, 0);
            match fault {
                0 => malformed.relocations.clear(),
                1 => malformed.relocations.push(0x2006),
                2 => malformed.sections[0].raw_size -= 1,
                3 => {
                    malformed = Image::fixture(
                        0x2000,
                        [
                            0x2005u32.to_le_bytes().as_slice(),
                            &[14, 0],
                            24u32.to_le_bytes().as_slice(),
                            0u32.to_le_bytes().as_slice(),
                        ]
                        .concat(),
                        vec![0x2000],
                    );
                }
                _ => unreachable!(),
            }
            assert!(
                identities(&native, &malformed)
                    .rtti(1, 0x2004, &[])
                    .is_none()
            );
        }
    }
    #[test]
    fn variant_rtti_requires_a_complete_relocated_descriptor() {
        let make = |base: u32, name: &[u8], relocated: bool| {
            let mut data = (base + 4).to_le_bytes().to_vec();
            data.extend([12, name.len() as u8]);
            data.extend(name);
            Image::fixture(base, data, if relocated { vec![base] } else { vec![] })
        };
        let native = make(0x1000, b"OleVariant", true);
        let rebuilt = make(0x2000, b"OleVariant", true);
        assert_eq!(
            identities(&native, &rebuilt).rtti(0, 0x1004, &[]),
            Some("rtti:12:".into())
        );
        assert_eq!(
            identities(&native, &rebuilt).rtti(1, 0x2004, &[]),
            Some("rtti:12:".into())
        );
        let unrelocated = make(0x2000, b"OleVariant", false);
        assert!(
            identities(&native, &unrelocated)
                .rtti(1, 0x2004, &[])
                .is_none()
        );
        let truncated = Image::fixture(
            0x2000,
            [0x2004u32.to_le_bytes().as_slice(), &[12, 10], b"Ole"].concat(),
            vec![0x2000],
        );
        assert!(
            identities(&native, &truncated)
                .rtti(1, 0x2004, &[])
                .is_none()
        );
    }
    #[test]
    fn managed_record_rtti_preserves_field_identities_and_validation() {
        let make = |base: u32, offset: u32, relocate_field: bool| {
            let mut data = (base + 4).to_le_bytes().to_vec();
            data.extend([14, 0]);
            data.extend(24u32.to_le_bytes());
            data.extend(1u32.to_le_bytes());
            data.extend((base + 32).to_le_bytes());
            data.extend(offset.to_le_bytes());
            data.resize(32, 0);
            data.extend((base + 36).to_le_bytes());
            data.extend([11, 0]);
            let mut relocations = vec![base, base + 32];
            if relocate_field {
                relocations.insert(1, base + 14);
            }
            Image::fixture(base, data, relocations)
        };
        let native = make(0x1000, 4, true);
        assert_eq!(
            identities(&native, &native).rtti(0, 0x1004, &[]).as_deref(),
            Some("rtti:record:24:[(4, 'rtti:11:')]")
        );
        for (offset, relocated) in [(24, true), (4, false)] {
            let malformed = make(0x2000, offset, relocated);
            assert!(
                identities(&native, &malformed)
                    .rtti(1, 0x2004, &[])
                    .is_none()
            );
        }
    }
    fn dynamic_array_type(base: u32, extended: bool) -> Image {
        let mut data = (base + 4).to_le_bytes().to_vec();
        data.extend([17, 0]);
        data.extend(24u32.to_le_bytes());
        data.extend(0u32.to_le_bytes());
        data.extend(u32::MAX.to_le_bytes());
        let mut relocations = vec![base];
        if extended {
            data.extend((base + 32).to_le_bytes());
            data.resize(32, 0);
            data.extend((base + 36).to_le_bytes());
            data.extend([14, 0]);
            data.extend(24u32.to_le_bytes());
            data.extend(0u32.to_le_bytes());
            relocations.extend([base + 18, base + 32]);
        }
        Image::fixture(base, data, relocations)
    }
    fn nested_dynamic_array_type(base: u32, fault: Option<usize>) -> Image {
        let mut data = (base + 4).to_le_bytes().to_vec();
        data.extend([17, 0]);
        data.extend(if fault == Some(0) { 8u32 } else { 4u32 }.to_le_bytes());
        data.extend((base + 32).to_le_bytes());
        data.extend(if fault == Some(1) { 12u32 } else { u32::MAX }.to_le_bytes());
        data.extend(0u32.to_le_bytes());
        data.resize(32, 0);
        data.extend(
            if fault == Some(4) {
                base + 4
            } else {
                base + 36
            }
            .to_le_bytes(),
        );
        data.extend([if fault == Some(5) { 14 } else { 17 }, 0]);
        data.extend(if fault == Some(6) { 0u32 } else { 8u32 }.to_le_bytes());
        data.extend(0u32.to_le_bytes());
        data.extend(u32::MAX.to_le_bytes());
        data.extend(0u32.to_le_bytes());
        if fault == Some(7) {
            data.pop();
        }
        let mut relocations = vec![base, base + 10, base + 32];
        if fault == Some(2) {
            relocations.retain(|ea| *ea != base + 10);
        }
        if fault == Some(3) {
            relocations.retain(|ea| *ea != base + 32);
        }
        if fault == Some(8) {
            relocations.push(base + 18);
        }
        Image::fixture(base, data, relocations)
    }
    #[test]
    fn nested_dynamic_array_rtti_accepts_verified_nil_eltype2_cleanup() {
        let native = nested_dynamic_array_type(0x1000, None);
        let rebuilt = nested_dynamic_array_type(0x2000, None);
        let symbols = identities(&native, &rebuilt);
        let identity = "rtti:array:4:4294967295:['rtti:array:8:4294967295:['unmanaged', 'unmanaged']', 'unmanaged']";
        assert_eq!(symbols.rtti(0, 0x1004, &[]).as_deref(), Some(identity));
        assert_eq!(symbols.rtti(1, 0x2004, &[]).as_deref(), Some(identity));
    }
    #[test]
    fn nested_dynamic_array_rtti_rejects_invalid_cleanup_storage() {
        let native = nested_dynamic_array_type(0x1000, None);
        for fault in 0..9 {
            let rebuilt = nested_dynamic_array_type(0x2000, Some(fault));
            assert!(
                identities(&native, &rebuilt).rtti(1, 0x2004, &[]).is_none(),
                "fault {fault}"
            );
        }
    }
    fn nested_boolean_array_fixture(base: u32) -> (Vec<u8>, Vec<u32>) {
        let mut bytes = Vec::new();
        let mut relocations = Vec::new();
        // Each dimension carries the terminal Boolean descriptor. Only the
        // outer dimension has a cleanup descriptor and holds four-byte pointers.
        for (offset, name, width, child) in [(0, b".3", 4u32, 32), (32, b".2", 1, 0)] {
            bytes.resize(offset, 0);
            let cell = base + offset as u32;
            bytes.extend((cell + 4).to_le_bytes());
            bytes.extend([17, 2]);
            bytes.extend(name);
            bytes.extend(width.to_le_bytes());
            bytes.extend((if child == 0 { 0 } else { base + child }).to_le_bytes());
            bytes.extend(u32::MAX.to_le_bytes());
            bytes.extend((base + 64).to_le_bytes());
            relocations.extend([cell, cell + 20]);
            if child != 0 {
                relocations.push(cell + 12);
            }
        }
        for offset in [64, 112] {
            bytes.resize(offset, 0);
            let cell = base + offset as u32;
            bytes.extend((cell + 4).to_le_bytes());
            bytes.extend([3, 7]);
            bytes.extend(b"Boolean");
            bytes.push(1); // Unsigned byte, ordinal range 0..1.
            bytes.extend(0u32.to_le_bytes());
            bytes.extend(1u32.to_le_bytes());
            bytes.extend(cell.to_le_bytes());
            bytes.extend(b"\x05False\x04True");
            relocations.extend([cell, cell + 22]);
        }
        relocations.sort_unstable();
        (bytes, relocations)
    }
    #[test]
    fn nested_boolean_array_rtti_matches_relocated_terminal_type() {
        let make = |base| {
            let (bytes, relocations) = nested_boolean_array_fixture(base);
            Image::fixture(base, bytes, relocations)
        };
        let native = make(0x1000);
        let rebuilt = make(0x2000);
        let symbols = identities(&native, &rebuilt);
        let leaf = "rtti:enum-array-element:010000000001000000";
        let row = format!("rtti:array:1:4294967295:['unmanaged', '{leaf}']");
        let outer = format!("rtti:array:4:4294967295:['{row}', 'rtti:enum:Boolean']");
        assert_eq!(symbols.rtti(0, 0x1004, &[]), Some(outer.clone()));
        assert_eq!(symbols.rtti(1, 0x2004, &[]), Some(outer));
    }
    #[test]
    fn nested_boolean_array_rtti_verifies_both_widths_and_terminal_descriptor() {
        let base = 0x2000;
        let (bytes, relocations) = nested_boolean_array_fixture(base);
        for (offset, value) in [
            (8, 1),           // Outer elements must hold array references.
            (40, 4),          // Inner elements must fit the terminal enum.
            (20, base + 112), // Different enum cell, even with identical contents.
            (52, 0),          // Outer enum has no matching inner element.
            (16, 12),         // Different variant type.
            (86, base + 112), // Enum descriptor has a different base type.
        ] {
            let mut bad = bytes.clone();
            bad[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
            let image = Image::fixture(base, bad, relocations.clone());
            assert!(identities(&image, &image).rtti(0, base + 4, &[]).is_none());
        }
        for offset in [70, 91] {
            // A different enum can share Boolean's ordinal range.
            let mut bad = bytes.clone();
            bad[offset] = b'X';
            let image = Image::fixture(base, bad, relocations.clone());
            assert!(identities(&image, &image).rtti(0, base + 4, &[]).is_none());
        }
        for offset in [12, 20, 32, 52, 64, 86] {
            let mut bad = relocations.clone();
            bad.retain(|&ea| ea != base + offset);
            let image = Image::fixture(base, bytes.clone(), bad);
            assert!(identities(&image, &image).rtti(0, base + 4, &[]).is_none());
        }
    }
    #[test]
    fn relocated_typeinfo_cells_prove_register_and_dereferenced_boolean_uses() {
        let fixture = |base: u32, ord_type: u8| {
            let mut bytes = (base + 4).to_le_bytes().to_vec();
            bytes.extend(b"\x03\x07Boolean");
            bytes.extend([ord_type, 0, 0, 0, 0, 1, 0, 0, 0]);
            bytes.extend(base.to_le_bytes());
            bytes.extend(b"\x05False\x04True");
            Image::fixture(base, bytes, vec![base, base + 22])
        };
        let original = fixture(0x1000, 1);
        let matching = fixture(0x2000, 1);
        let changed = fixture(0x3000, 0);
        let ident =
            |other, width| identities(&original, other).identity(1, other.base, width, true, 0);
        for width in [0, 4] {
            assert_eq!(
                ident(&matching, width).map(|id| id.to_string()).as_deref(),
                Some("rtti-reference:rtti:enum:Boolean")
            );
            assert!(ident(&changed, width).is_none());
        }
    }

    #[test]
    fn dynamic_array_rtti_profiles_are_explicit_and_per_image() -> Result<()> {
        let native = dynamic_array_type(0x1000, false);
        let rebuilt = dynamic_array_type(0x2000, true);
        let mut symbols = identities(&native, &rebuilt);
        assert!(symbols.rtti(0, 0x1004, &[]).is_none());
        symbols.evidence.dynamic_array_rtti[0] = DynamicArrayRtti::Legacy;
        assert_eq!(
            symbols.rtti(0, 0x1004, &[]).as_deref(),
            Some("rtti:array:24:4294967295:['unmanaged']")
        );
        assert_eq!(
            symbols.rtti(1, 0x2004, &[]).as_deref(),
            Some("rtti:array:24:4294967295:['unmanaged', 'rtti:record:24:[]']")
        );
        Ok(())
    }
    #[test]
    fn legacy_dynamic_array_rtti_does_not_consume_following_vmt() {
        let native = dynamic_array_type(0x1000, false);
        let mut data = (0x2004u32).to_le_bytes().to_vec();
        data.extend([17, 0]);
        data.extend(24u32.to_le_bytes());
        data.extend(0u32.to_le_bytes());
        data.extend(u32::MAX.to_le_bytes());
        // An adjacent class header has a relocated self pointer, not elType2.
        data.extend(0x2020u32.to_le_bytes());
        data.resize(32, 0);
        data.extend([14, 0, 0, 0]);
        let rebuilt = Image::fixture(0x2000, data, vec![0x2000, 0x2012]);
        let mut symbols = identities(&native, &rebuilt);
        assert!(symbols.rtti(1, 0x2004, &[]).is_none());
        symbols.evidence.dynamic_array_rtti = [DynamicArrayRtti::Legacy; 2];
        assert_eq!(symbols.rtti(0, 0x1004, &[]), symbols.rtti(1, 0x2004, &[]));
        assert!(symbols.rtti(1, 0x2004, &[]).is_some());
    }
    #[test]
    fn legacy_dynamic_array_rtti_rejects_malformed_runtime_payload() {
        let native = dynamic_array_type(0x1000, false);
        for fault in 0..5 {
            let mut data = (0x2004u32).to_le_bytes().to_vec();
            data.extend([17, 0]);
            data.extend(if fault == 0 { 0u32 } else { 24u32 }.to_le_bytes());
            data.extend(if fault == 1 { 0x2040u32 } else { 0u32 }.to_le_bytes());
            data.extend(u32::MAX.to_le_bytes());
            if fault == 2 {
                data.pop();
            }
            let mut relocations = vec![0x2000];
            if fault == 3 {
                relocations.push(0x200a);
            }
            if fault == 4 {
                relocations.push(0x200e);
            }
            let rebuilt = Image::fixture(0x2000, data, relocations);
            let mut symbols = identities(&native, &rebuilt);
            symbols.evidence.dynamic_array_rtti = [DynamicArrayRtti::Legacy; 2];
            assert!(symbols.rtti(1, 0x2004, &[]).is_none());
        }
    }
    #[test]
    fn dump_indexed_array_displacements_require_declared_storage_and_equal_contents() -> Result<()>
    {
        let make = |base: u32, changed: bool| {
            let mut bytes = vec![0x8a, 0x83]; // mov al,[ebx+table]
            bytes.extend((base + 0x20).to_le_bytes());
            bytes.push(0xc3);
            bytes.resize(0x20, 0);
            bytes.extend([0, 1, if changed { 3 } else { 2 }, 4]);
            bytes
        };
        let native = Image::fixture_memory_dump(0x1000, make(0x1000, false));
        let decoder = Decoder::new()?;
        for changed in [false, true] {
            let rebuilt = Image::fixture(0x2000, make(0x2000, changed), vec![0x2002]);
            let mut symbols = identities(&native, &rebuilt);
            symbols.evidence.names.insert(0x1020, "Order".into());
            symbols
                .evidence
                .arrays
                .insert(0x1020, symbols::ArrayLayout::new(0, 1));
            symbols.evidence.constants.insert(0x1020, 4);
            symbols.linked.insert(0x2020, 0x1020);
            symbols.states[0].constants.insert(0x1020, 4);
            symbols.states[1].constants.insert(0x2020, 4);
            symbols.refresh();
            let original = function(0, 0x1000, &[(0x1000, 0x1007)], &symbols, &decoder, true)?;
            let result = function(1, 0x2000, &[(0x2000, 0x2007)], &symbols, &decoder, true)?;
            let comparison = compare("Order", &original, &result);
            assert_eq!(comparison.exact, !changed, "{}", comparison.render(20));
            symbols.evidence.arrays.clear();
            symbols.refresh();
            let unproven = function(0, 0x1000, &[(0x1000, 0x1007)], &symbols, &decoder, true)?;
            assert!(unproven.instructions[0].refs.is_empty());
        }
        Ok(())
    }
    #[test]
    fn memory_dump_byte_case_tables_keep_index_and_target_validation() -> Result<()> {
        let make = |base: u32, changed_index: bool| {
            let mut data = vec![0x83, 0xf8, 2, 0x77, 24, 0x8a, 0x80];
            data.extend((base + 18).to_le_bytes());
            data.extend([0xff, 0x24, 0x85]);
            data.extend((base + 21).to_le_bytes());
            data.extend([0, 1, u8::from(changed_index)]);
            data.extend((base + 29).to_le_bytes());
            data.extend((base + 32).to_le_bytes());
            data.extend([0x33, 0xc0, 0xc3, 0xb8, 1, 0, 0, 0, 0xc3]);
            data
        };
        let native = Image::fixture_memory_dump(0x1000, make(0x1000, false));
        let decoder = Decoder::new()?;
        for changed in [false, true] {
            let rebuilt = Image::fixture(
                0x2000,
                make(0x2000, changed),
                vec![0x2007, 0x200e, 0x2015, 0x2019],
            );
            let symbols = identities(&native, &rebuilt);
            let original = function(0, 0x1000, &[(0x1000, 0x1026)], &symbols, &decoder, true)?;
            assert!(original.instructions.iter().any(|ins| {
                ins.refs
                    .iter()
                    .any(|r| matches!(r.identity, Identity::Table(TableKind::Indices, _)))
            }));
            let exact = ExactBody::from_function(&original).expect("validated case table");
            assert_eq!(
                exact
                    .compare("Case", 0x1000, 0x2000, 0x2026, &symbols)
                    .is_some(),
                !changed
            );
        }
        Ok(())
    }
    #[test]
    fn memory_dump_wide_literals_require_complete_header_and_payload() {
        let make = |text: &[u8]| {
            let mut bytes = vec![0; 4];
            bytes.extend((text.len() as u32).to_le_bytes());
            bytes.extend(text);
            bytes.extend([0, 0]);
            bytes
        };
        let mut native = Image::fixture_memory_dump(0x1000, make(b"A\0B\0"));
        native.sections[0].flags = 0xe0000040;
        let rebuilt = Image::fixture(0x2000, make(b"A\0B\0"), vec![]);
        let symbols = identities(&native, &rebuilt);
        let value = symbols.identity(0, 0x1008, 0, true, 0);
        assert!(
            value
                .as_ref()
                .is_some_and(|v| matches!(v, Identity::Literal(LiteralKind::WideString, _)))
        );
        assert_eq!(value, symbols.identity(1, 0x2008, 0, true, 0));
        let changed = Image::fixture(0x2000, make(b"A\0C\0"), vec![]);
        assert_ne!(
            value,
            identities(&native, &changed).identity(1, 0x2008, 0, true, 0)
        );
        let mut truncated = make(b"A\0B\0");
        truncated.pop();
        let invalid = Image::fixture_memory_dump(0x1000, truncated);
        assert!(
            identities(&invalid, &rebuilt)
                .identity(0, 0x1008, 0, true, 0)
                .is_none()
        );
    }
    #[test]
    fn memory_dump_exactness_checks_storage_and_linked_relocations() -> Result<()> {
        let mut bytes = vec![0xa1];
        bytes.extend(0x1020u32.to_le_bytes());
        bytes.push(0xc3);
        bytes.resize(0x20, 0);
        bytes.extend(0x12345678u32.to_le_bytes());
        let native = Image::fixture_memory_dump(0x1000, bytes);
        let decoder = Decoder::new()?;
        for (value, opcode, relocated, expected) in [
            (0x12345678, 0xa1, true, true),
            (0x12345679, 0xa1, true, false),
            (0x12345678, 0xa3, true, false),
            (0x12345678, 0xa1, false, false),
        ] {
            let rebuilt = image(0x2000, value, opcode, relocated);
            let symbols = identities(&native, &rebuilt);
            let original = function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, false)?;
            let exact = ExactBody::from_function(&original).expect("resolved scalar load");
            assert_eq!(
                exact
                    .compare("Load", 0x1000, 0x2000, 0x2006, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
    #[test]
    fn memory_dump_pointer_loads_do_not_normalize_numeric_comparisons() -> Result<()> {
        let make = |base: u32, number: u32| {
            let mut bytes = vec![0xb8];
            bytes.extend((base + 0x20).to_le_bytes());
            bytes.push(0x3d);
            bytes.extend(number.to_le_bytes());
            bytes.push(0xc3);
            bytes.resize(0x24, 0);
            bytes
        };
        let native = Image::fixture_memory_dump(0x1000, make(0x1000, 0x1020));
        let decoder = Decoder::new()?;
        for (number, expected) in [(0x1020, true), (0x2020, false)] {
            let rebuilt = Image::fixture(0x2000, make(0x2000, number), vec![0x2001]);
            let mut symbols = identities(&native, &rebuilt);
            symbols
                .evidence
                .names
                .insert(0x1020, "Globals.Value".into());
            symbols.linked.insert(0x2020, 0x1020);
            let original = function(0, 0x1000, &[(0x1000, 0x100b)], &symbols, &decoder, true)?;
            assert_eq!(original.instructions[0].refs.len(), 1);
            assert!(original.instructions[1].refs.is_empty());
            let exact = ExactBody::from_function(&original).expect("resolved pointer load");
            assert_eq!(
                exact
                    .compare("Pointer", 0x1000, 0x2000, 0x200b, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
    #[test]
    fn memory_dump_add_immediate_needs_a_proven_pointer_identity() -> Result<()> {
        let make = |constant: u32| {
            let mut bytes = vec![0x81, 0xc2];
            bytes.extend(constant.to_le_bytes());
            bytes.push(0xc3);
            bytes.resize(0x30, 0xcc);
            bytes
        };
        let native = Image::fixture_memory_dump(0x1000, make(0x1020));
        let decoder = Decoder::new()?;
        for (constant, expected) in [(0x1020, true), (0x2020, false)] {
            let rebuilt = Image::fixture(0x2000, make(constant), vec![]);
            let symbols = identities(&native, &rebuilt);
            let original = function(0, 0x1000, &[(0x1000, 0x1007)], &symbols, &decoder, false)?;
            assert!(original.instructions[0].refs.is_empty());
            let exact = ExactBody::from_function(&original).expect("numeric add");
            assert_eq!(
                exact
                    .compare("Random", 0x1000, 0x2000, 0x2007, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
    #[test]
    fn exact_proof_checks_storage_opcodes_and_relocations() -> Result<()> {
        let native = image(0x1000, 0x12345678, 0xa1, true);
        let decoder = Decoder::new()?;
        for (value, opcode, relocated, expected) in [
            (0x12345678, 0xa1, true, true),
            (0x12345679, 0xa1, true, false),
            (0x12345678, 0xa3, true, false),
            (0x12345678, 0xa1, false, false),
        ] {
            let rebuilt = image(0x2000, value, opcode, relocated);
            let symbols = identities(&native, &rebuilt);
            let original = function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, false)?;
            let exact = ExactBody::from_function(&original).expect("bounded scalar literal");
            assert_eq!(
                exact
                    .compare("Load", 0x1000, 0x2000, 0x2006, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
    #[test]
    fn reviewed_indexed_reference_requires_linked_base_and_complete_data() -> Result<()> {
        let make = |base: u32, displacement: u32, literal: u32, opcode: u8| {
            let mut data = vec![opcode, 0x04, 0x85];
            data.extend(displacement.to_le_bytes());
            data.push(0xc3);
            data.resize(0x40, 0);
            data.extend([0; 8]);
            data.extend(literal.to_le_bytes());
            data.resize(0x60, 0);
            data.extend([0x55; 12]);
            Image::fixture(base, data, vec![base + 3])
        };
        let native = make(0x1000, 0x1040, 123, 0xd9);
        let decoder = Decoder::new()?;
        for (displacement, data, opcode, expected) in [
            (0x2040, 123, 0xd9, true),
            (0x2044, 123, 0xd9, false),
            (0x2040, 124, 0xd9, false),
            (0x2040, 123, 0xdb, false),
        ] {
            let rebuilt = make(0x2000, displacement, data, opcode);
            let mut symbols = identities(&native, &rebuilt);
            // A different array with a biased base explains the same operand.
            symbols.evidence.arrays.extend([
                (0x1040, symbols::ArrayLayout::new(0, 4)),
                (0x1060, symbols::ArrayLayout::new(32, 4)),
            ]);
            symbols
                .evidence
                .names
                .extend([(0x1040, "Grades".into()), (0x1060, "Other".into())]);
            symbols
                .linked
                .extend([(0x2000, 0x1000), (0x2040, 0x1040), (0x2060, 0x1060)]);
            symbols.states[0]
                .constants
                .extend([(0x1040, 12), (0x1060, 12)]);
            symbols.states[1]
                .constants
                .extend([(0x2040, 12), (0x2060, 12)]);
            symbols.evidence.indexed_references.insert(0x1000, 0x1040);
            symbols.refresh();
            let body = function(0, 0x1000, &[(0x1000, 0x1008)], &symbols, &decoder, false)?;
            let proof = ExactBody::from_function(&body).unwrap();
            let diagnostic = function(1, 0x2000, &[(0x2000, 0x2008)], &symbols, &decoder, true)?;
            assert_eq!(compare("Grades", &body, &diagnostic).exact, expected);
            assert_eq!(
                proof
                    .compare("Grades", 0x1000, 0x2000, 0x2008, &symbols)
                    .is_some(),
                expected
            );
            for (scale, site) in [(8, 0x1000), (4, 0x1001)] {
                assert!(
                    symbols
                        .indexed_identity(0, 0x1040, 4, scale, site, true)
                        .is_none()
                );
            }
        }
        Ok(())
    }
    #[test]
    fn nested_array_rows_require_scalar_stride_linked_storage_and_complete_content() -> Result<()> {
        let make = |base: u32, displacement: u32, changed: bool| {
            let mut data = vec![0x8b, 0x04, 0x85];
            data.extend(displacement.to_le_bytes());
            data.push(0xc3);
            data.resize(0x40, 0);
            data.extend([7; 24]);
            if changed {
                *data.last_mut().unwrap() = 8;
            }
            Image::fixture(base, data, vec![base + 3])
        };
        let native = make(0x1000, 0x103c, false);
        let decoder = Decoder::new()?;
        for (displacement, changed, ambiguous, expected) in [
            (0x203c, false, false, true),
            (0x2040, false, false, false),
            (0x203c, true, false, false),
            (0x203c, false, true, false),
        ] {
            let rebuilt = make(0x2000, displacement, changed);
            let mut symbols = identities(&native, &rebuilt);
            symbols.evidence.names.insert(0x1040, "Rows".into());
            symbols.evidence.arrays.insert(
                0x1040,
                symbols::ArrayLayout::from_dimensions(
                    &[(1, 2, 12), (1, 3, 4)],
                    Some(&crate::project::source::ArrayUses {
                        prefixes: BTreeSet::from([vec![1], vec![2]]),
                        ..Default::default()
                    }),
                )?,
            );
            symbols.states[0].constants.insert(0x1040, 24);
            symbols.states[1].constants.insert(0x2040, 24);
            symbols.linked.extend([(0x2000, 0x1000), (0x2040, 0x1040)]);
            if ambiguous {
                symbols
                    .evidence
                    .arrays
                    .insert(0x1044, symbols::ArrayLayout::new(8, 4));
                symbols.linked.insert(0x2044, 0x1044);
            }
            symbols.refresh();
            let original = function(0, 0x1000, &[(0x1000, 0x1008)], &symbols, &decoder, true)?;
            let output = function(1, 0x2000, &[(0x2000, 0x2008)], &symbols, &decoder, true)?;
            assert_eq!(compare("Rows", &original, &output).exact, expected);
            let proof = ExactBody::from_function(&original);
            assert_eq!(
                proof
                    .and_then(|p| p.compare("Rows", 0x1000, 0x2000, 0x2008, &symbols))
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
    #[test]
    fn relocated_add_uses_proven_index_stride_and_complete_array() -> Result<()> {
        let make = |base: u32, displacement: u32, factor: u8, changed: bool| {
            let mut data = vec![0x6b, 0xc7, factor, 0x05];
            data.extend(displacement.to_le_bytes());
            data.push(0xc3);
            data.resize(0x40, 0);
            data.extend([7; 55]);
            if changed {
                *data.last_mut().unwrap() = 8;
            }
            Image::fixture(base, data, vec![base + 4])
        };
        let native = make(0x1000, 0x1035, 11, false);
        let decoder = Decoder::new()?;
        for (displacement, factor, changed, expected) in [
            (0x2035, 11, false, true),
            (0x2036, 11, false, false),
            (0x2035, 10, false, false),
            (0x2035, 11, true, false),
        ] {
            let rebuilt = make(0x2000, displacement, factor, changed);
            let mut symbols = identities(&native, &rebuilt);
            symbols.evidence.names.insert(0x1040, "Names".into());
            symbols
                .evidence
                .arrays
                .insert(0x1040, symbols::ArrayLayout::new(11, 11));
            symbols.states[0].constants.insert(0x1040, 55);
            symbols.states[1].constants.insert(0x2040, 55);
            symbols.linked.extend([(0x2000, 0x1000), (0x2040, 0x1040)]);
            symbols.refresh();
            let original = function(0, 0x1000, &[(0x1000, 0x1009)], &symbols, &decoder, true)?;
            let output = function(1, 0x2000, &[(0x2000, 0x2009)], &symbols, &decoder, true)?;
            assert_eq!(compare("Names", &original, &output).exact, expected);
            let proof = ExactBody::from_function(&original).unwrap();
            assert_eq!(
                proof
                    .compare("Names", 0x1000, 0x2000, 0x2009, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
    #[test]
    fn string_initializer_tables_require_known_use_and_complete_identity_in_dumps() -> Result<()> {
        let data = |base: u32| {
            let mut bytes = vec![0; 0xc0];
            bytes[..11].copy_from_slice(&[
                0xb8, 0, 0, 0, 0, // MOV EAX, descriptor
                0xe8, 0x16, 0, 0, 0, // CALL known InitWideStrings at base+0x20
                0xc3,
            ]);
            bytes[1..5].copy_from_slice(&(base + 0x40).to_le_bytes());
            bytes[0x20] = 0xc3;
            for (offset, value) in [
                (0x40, 2),
                (0x44, base + 0x80),
                (0x48, base + 0xa0),
                (0x4c, base + 0x84),
                (0x50, base + 0xb0),
                (0x9c, 2),
                (0xac, 2),
            ] {
                bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
            }
            bytes[0xa0] = b'A';
            bytes[0xb0] = b'B';
            bytes
        };
        let relocations =
            |base: u32| vec![base + 1, base + 0x44, base + 0x48, base + 0x4c, base + 0x50];
        let entry = unit_entries::Entry {
            address: 0x1000,
            unit: "Fixture".into(),
            section: "initialization".into(),
            source: "Fixture.pas".into(),
            linked_unit: None,
        };
        let decoder = Decoder::new()?;
        for case in [
            "relocated image",
            "complete dump",
            "ordinary image without relocations",
            "dump with incomplete relocations",
            "changed final string",
            "changed destination identity",
            "unknown destination",
            "unknown helper",
            "initialized destination",
            "unterminated final string",
        ] {
            let mut native_data = data(0x1000);
            if case == "initialized destination" {
                native_data[0x84] = 1;
            }
            let native = match case {
                "relocated image" => Image::fixture(0x1000, native_data, relocations(0x1000)),
                "ordinary image without relocations" => Image::fixture(0x1000, native_data, vec![]),
                _ => Image::fixture_memory_dump(0x1000, native_data),
            };
            let mut native = native;
            if case == "dump with incomplete relocations" {
                native.relocations = vec![0x1044, 0x1048];
            }
            let mut rebuilt_data = data(0x2000);
            if case == "changed final string" {
                rebuilt_data[0xb0] = b'C';
            }
            if case == "unterminated final string" {
                rebuilt_data[0xb2] = 1;
            }
            let rebuilt = Image::fixture(0x2000, rebuilt_data, relocations(0x2000));
            let mut symbols = identities(&native, &rebuilt);
            symbols.evidence.wide_initializer = Some(0x1020);
            symbols
                .evidence
                .names
                .extend([(0x1080, "First".into()), (0x1084, "Second".into())]);
            symbols
                .linked
                .extend([(0x2020, 0x1020), (0x2080, 0x1080), (0x2084, 0x1084)]);
            if case == "changed destination identity" {
                symbols.linked.insert(0x2084, 0x1080);
            }
            if case == "unknown destination" {
                symbols.linked.remove(&0x2084);
            }
            if case == "unknown helper" {
                symbols.linked.remove(&0x2020);
            }
            unit_entries::bind_initializers(&entry, 0x2000, &mut symbols, &decoder)?;
            assert_eq!(
                symbols.linked.get(&0x2040).copied(),
                matches!(case, "relocated image" | "complete dump").then_some(0x1040),
                "{case}"
            );
        }
        Ok(())
    }

    #[test]
    fn named_overloads_survive_stripped_prefixes_but_require_unique_complete_proof() -> Result<()> {
        let body = |global: u32, alternate_mov: bool| {
            let mut code = vec![0xa1]; // MOV EAX,[known private global]
            code.extend(global.to_le_bytes());
            code.extend(if alternate_mov {
                [0x89, 0xc2]
            } else {
                [0x8b, 0xd0]
            });
            code.push(0xc3);
            code
        };
        let decoder = Decoder::new()?;
        for case in [
            "unique",
            "ambiguous",
            "alternate MOV encoding",
            "unknown reference",
            "unrelated name",
        ] {
            let mut native_data = vec![0; 0xc8];
            native_data[..8].copy_from_slice(&body(0x10c0, false));
            native_data[0x20..0x28].copy_from_slice(&body(
                if case == "ambiguous" { 0x10c0 } else { 0x10c4 },
                false,
            ));
            // A fixed-address native image can omit relocations. Named absolute
            // memory operands remain independently proved by both symbol maps.
            let native = Image::fixture(0x1000, native_data, vec![]);
            let mut rebuilt_data = vec![0; 0xc8];
            rebuilt_data[..8].copy_from_slice(&body(0x20c0, case == "alternate MOV encoding"));
            let rebuilt = Image::fixture(0x2000, rebuilt_data, vec![0x2001]);
            let mut symbols = identities(&native, &rebuilt);
            symbols.evidence.names.extend([
                (0x10c0, "FirstGlobal".into()),
                (0x10c4, "SecondGlobal".into()),
            ]);
            if case != "unknown reference" {
                symbols.linked.insert(0x20c0, 0x10c0);
            }
            symbols
                .evidence
                .library_ends
                .extend([(0x1000, 0x1008), (0x1020, 0x1028)]);
            let linked = crate::native::dccmap::Symbol {
                address: 0x2000,
                name: "Fixture.Overload".into(),
                section: 1,
            };
            let native_prefix = native.prefix(&decoder, 0x1000, 1, 1)?.unwrap();
            assert_ne!(
                Some(native_prefix.clone()),
                rebuilt.prefix(&decoder, 0x2000, 1, 1)?,
                "missing native relocations must not filter a reviewed overload"
            );
            let named = if case == "unrelated name" {
                BTreeSet::from([0x1020])
            } else {
                BTreeSet::from([0x1000, 0x1020])
            };
            let prefixes =
                BTreeMap::from([(("fixture".into(), native_prefix), BTreeSet::from([0x1000]))]);
            let candidates = symbols.overload_candidates(&linked, named, &prefixes, &decoder)?;
            assert_eq!(candidates.contains(&0x1000), case != "unrelated name");
            symbols.pending.push((linked.clone(), candidates));
            let original = function(0, 0x1000, &[(0x1000, 0x1008)], &symbols, &decoder, false)?;
            assert!(
                ExactBody::from_function(&original)
                    .unwrap()
                    .compare("Overload", 0x1000, 0x2000, 0x2008, &symbols)
                    .is_none()
            );
            symbols.resolve_overloads(&[linked], &decoder)?;
            assert_eq!(
                symbols.linked.get(&0x2000).copied(),
                (case == "unique").then_some(0x1000),
                "{case}"
            );
            assert_eq!(
                symbols.pending.len(),
                usize::from(case != "unique"),
                "{case}"
            );
        }
        Ok(())
    }

    #[test]
    fn sign_extended_immediates_share_diagnostics_but_not_exact_bytes() -> Result<()> {
        let decoder = Decoder::new()?;
        for prefix in [&[][..], &[0x66][..]] {
            let mut native_data = prefix.to_vec();
            native_data.extend([0x81, 0xc4, 0xdc, 0xff]); // ADD SP/ESP,-36
            if prefix.is_empty() {
                native_data.extend([0xff, 0xff]);
            }
            native_data.push(0xc3);
            let native = Image::fixture(0x1000, native_data.clone(), vec![]);
            for (immediate, equivalent) in [(0xdc, true), (0xdd, false)] {
                let mut rebuilt_data = prefix.to_vec();
                rebuilt_data.extend([0x83, 0xc4, immediate, 0xc3]);
                let rebuilt = Image::fixture(0x2000, rebuilt_data.clone(), vec![]);
                let symbols = identities(&native, &rebuilt);
                let original = function(
                    0,
                    0x1000,
                    &[(0x1000, 0x1000 + native_data.len() as u32)],
                    &symbols,
                    &decoder,
                    true,
                )?;
                let output = function(
                    1,
                    0x2000,
                    &[(0x2000, 0x2000 + rebuilt_data.len() as u32)],
                    &symbols,
                    &decoder,
                    true,
                )?;
                let comparison = compare("stack adjustment", &original, &output);
                assert!(!comparison.exact);
                assert_eq!(comparison.instruction_score == 100.0, equivalent);
                assert_eq!(comparison.signals.is_empty(), equivalent);
                assert!(!comparison.differences.is_empty());
            }
        }
        Ok(())
    }

    #[test]
    fn absolute_ds_prefix_resolves_the_same_reference_without_hiding_encoding() -> Result<()> {
        let make = |base: u32, prefix: Option<u8>, stack: bool| {
            let mut data = prefix.into_iter().collect::<Vec<_>>();
            data.extend([0xd8, if stack { 0x9d } else { 0x1d }]); // FCOMP m32
            data.extend((base + 0x20).to_le_bytes());
            data.push(0xc3);
            let end = base + data.len() as u32;
            data.resize(0x24, 0);
            (Image::fixture_memory_dump(base, data), end)
        };
        let decoder = Decoder::new()?;
        for (prefix, stack, equivalent) in [
            (0x3e, false, true),  // redundant DS for absolute addressing
            (0x64, false, false), // FS is a different address space
            (0x3e, true, false),  // EBP defaults to SS, not DS
        ] {
            let (native, native_end) = make(0x1000, Some(prefix), stack);
            let (rebuilt, rebuilt_end) = make(0x2000, None, stack);
            let mut symbols = identities(&native, &rebuilt);
            symbols.evidence.names.insert(0x1020, "Zero".into());
            symbols.linked.insert(0x2020, 0x1020);
            let original = function(0, 0x1000, &[(0x1000, native_end)], &symbols, &decoder, true)?;
            let output = function(
                1,
                0x2000,
                &[(0x2000, rebuilt_end)],
                &symbols,
                &decoder,
                true,
            )?;
            assert_eq!(original.instructions[0].refs.len(), usize::from(equivalent));
            let comparison = compare("zero comparison", &original, &output);
            assert!(!comparison.exact);
            assert_eq!(comparison.instruction_score == 100.0, equivalent);
            assert_eq!(comparison.signals.is_empty(), equivalent || stack);
            assert!(!comparison.differences.is_empty());
        }
        Ok(())
    }

    #[test]
    fn nil_managed_initializers_require_zero_storage_without_relocations() {
        let native = Image::fixture(0x1000, vec![0; 4], vec![]);
        for kind in ["dynamic_array", "interface"] {
            for (value, relocations, expected) in [
                (0u32, vec![], true),
                (1, vec![], false),
                (0, vec![0x2000], false),
                (0, vec![0x2001], false),
            ] {
                let rebuilt = Image::fixture(0x2000, value.to_le_bytes().to_vec(), relocations);
                let mut symbols = identities(&native, &rebuilt);
                symbols.linked.insert(0x2000, 0x1000);
                symbols.evidence.constant_layouts.insert(
                    0x1000,
                    Some(BTreeMap::from([(
                        0,
                        symbols::ConstantPointer::Managed(kind.into()),
                    )])),
                );
                symbols.states[0].constants.insert(0x1000, 4);
                symbols.states[1].constants.insert(0x2000, 4);
                let original = symbols.constant_identity(0, 0x1000, 4, 0);
                assert!(original.is_some());
                assert_eq!(
                    symbols.constant_identity(1, 0x2000, 4, 0) == original,
                    expected,
                    "{kind}: {value}"
                );
            }
        }
    }
    #[test]
    fn unknown_call_is_not_exact_evidence() -> Result<()> {
        let native = Image::fixture(0x1000, vec![0xe8, 0xfb, 0x0f, 0, 0, 0xc3], vec![]);
        let symbols = identities(&native, &native);
        let body = function(
            0,
            0x1000,
            &[(0x1000, 0x1006)],
            &symbols,
            &Decoder::new()?,
            false,
        )?;
        assert!(!body.issues.is_empty());
        assert!(ExactBody::from_function(&body).is_none());
        Ok(())
    }
}

pub mod discovery;
mod literals;
pub mod report;
pub mod session;
pub mod symbols;
pub mod unit_entries;
