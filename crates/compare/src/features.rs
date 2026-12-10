//! Binary facts are extracted once. Neither symbol names nor raw addresses are
//! similarity features; names label results and unit membership supplies context.
use super::model::*;
use super::sequence::token;
use anyhow::{Context, Result, ensure};
use pasmatch::native::{
    dccmap::MapFile,
    image::Image,
    x86::{Decoder, Instruction},
};
use regex::Regex;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs,
    path::Path,
};

pub fn digest(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

fn u32_at(data: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        data.get(offset..offset + 4)?.try_into().ok()?,
    ))
}

// A truncated memory dump can retain useful CODE while its import/resource
// directory points beyond EOF. Omit only unavailable directories in our private
// parsing copy, and expose their indices in the cache. Original bytes stay intact.
pub(super) fn image(data: &[u8]) -> Result<(Image, Vec<usize>)> {
    let pe = u32_at(data, 0x3c).context("Missing DOS header")? as usize;
    ensure!(data.get(pe..pe + 4) == Some(b"PE\0\0"), "Missing PE header");
    let optional = pe + 24;
    ensure!(
        data.get(optional..optional + 2) == Some(&[0x0b, 0x01]),
        "Expected PE32"
    );
    let read16 = |at| -> Result<usize> {
        Ok(u16::from_le_bytes(
            data.get(at..at + 2)
                .context("Truncated PE header")?
                .try_into()?,
        ) as usize)
    };
    let sections = optional + read16(pe + 20)?;
    let count = read16(pe + 6)?;
    let headers = u32_at(data, optional + 60).context("Missing header size")?;
    let flat = pasmatch::native::image::flat_image_size(data);
    let mut missing = Vec::new();
    let mut copy = data.to_vec();
    let directories = u32_at(data, optional + 92).unwrap_or(0).min(16) as usize;
    for k in 0..directories {
        let at = optional + 96 + k * 8;
        let rva = u32_at(data, at).context("Truncated directories")?;
        let size = u32_at(data, at + 4).context("Truncated directories")?;
        if rva == 0 || size == 0 {
            continue;
        }
        let mut offset = if k == 4 || rva < headers || flat.is_some() {
            Some(rva as u64)
        } else {
            None
        };
        let mut available = u64::MAX;
        for s in 0..if flat.is_some() { 0 } else { count } {
            let at = sections + s * 40;
            let va = u32_at(data, at + 12).context("Truncated section table")?;
            let raw = u32_at(data, at + 16).context("Truncated section table")?;
            if k != 4 && rva >= va && rva - va < raw {
                offset = Some(u32_at(data, at + 20).unwrap() as u64 + (rva - va) as u64);
                available = (raw - (rva - va)) as u64;
                break;
            }
        }
        if offset.is_none_or(|o| o + size as u64 > data.len() as u64) || size as u64 > available {
            copy[at..at + 8].fill(0);
            missing.push(k);
        }
    }
    Ok((Image::parse(copy)?, missing))
}

fn read32(image: &Image, address: u32) -> Option<u32> {
    u32_at(image.read(address, 4), 0)
}

// NoCD dumps commonly strip the PE relocation table. Recover encoded absolute
// memory addresses and pointer-loading immediates from instructions in every
// input, so retaining that table does not change the comparison fingerprint.
// Keep stack/object displacements, TLS offsets, comparisons and bit masks.
pub(super) fn absolute_operands(image: &Image, ins: &Instruction) -> Vec<(usize, u32)> {
    use capstone::arch::x86::X86OperandType;
    ins.operands
        .iter()
        .filter_map(|op| {
            let (offset, target) = match op.op_type {
                X86OperandType::Mem(mem)
                    if ins.disp_size == 4 && mem.base().0 == 0 && mem.segment().0 == 0 =>
                {
                    (ins.disp_offset, mem.disp() as u32)
                }
                X86OperandType::Imm(value)
                    if ins.imm_size == 4
                        && matches!(ins.mnemonic.as_str(), "mov" | "push" | "add") =>
                {
                    (ins.imm_offset, value as u32)
                }
                _ => return None,
            };
            if offset as usize + 4 > ins.bytes.len() {
                return None;
            }
            image.section(target).map(|_| (offset as usize, target))
        })
        .collect()
}

fn classes(image: &Image) -> BTreeMap<u32, String> {
    image
        .classes()
        .into_iter()
        .map(|(vmt, class)| (vmt, class.name))
        .collect()
}

fn valid_literal(s: &str) -> bool {
    (4..=500).contains(&s.chars().count())
        && s.chars().all(|c| !c.is_control() || "\r\n\t".contains(c))
        && s.chars().filter(|c| c.is_alphanumeric()).count() >= 3
}

fn wide_literal(raw: &[u8], bytes: usize) -> Option<String> {
    if !bytes.is_multiple_of(2) || raw.get(bytes..bytes + 2) != Some(&[0, 0]) {
        return None;
    }
    let words: Vec<_> = raw[..bytes]
        .as_chunks::<2>()
        .0
        .iter()
        .map(|b| u16::from_le_bytes([b[0], b[1]]))
        .collect();
    String::from_utf16(&words).ok().filter(|s| valid_literal(s))
}

fn literal(image: &Image, ea: u32, code: &[(u32, u32)]) -> Option<String> {
    let i = code.partition_point(|(a, _)| *a <= ea);
    if i > 0 && ea < code[i - 1].0.saturating_add(code[i - 1].1) {
        return None;
    }
    let raw = image.read(ea, 2048);
    let n = ea
        .checked_sub(4)
        .and_then(|p| read32(image, p))
        .unwrap_or(0) as usize;
    if (4..=1000).contains(&n) {
        // A static Delphi string has an authoritative refcount/length header.
        // Test it before BSTR: every even-length ANSI string with zero padding
        // otherwise looks like valid UTF-16, making evidence depend on layout.
        if ea.checked_sub(8).and_then(|p| read32(image, p)) == Some(u32::MAX) {
            // Delphi 2009+ UnicodeString adds codepage and element-size words;
            // its length counts characters, unlike WideString/BSTR bytes.
            if ea.checked_sub(12).and_then(|p| read32(image, p)) == Some(0x0002_04b0) {
                return wide_literal(raw, n * 2);
            }
            if raw.get(n) != Some(&0) {
                return None;
            }
            let (s, _, errors) = encoding_rs::WINDOWS_1251.decode(&raw[..n]);
            return (!errors && valid_literal(&s)).then(|| s.into_owned());
        }
        if let Some(s) = wide_literal(raw, n) {
            return Some(s);
        }
    }
    if let Some(end) = raw.iter().position(|b| *b == 0)
        && (5..160).contains(&end)
        && raw[..end]
            .iter()
            .all(|b| (32..127).contains(b) || [9, 10, 13].contains(b))
    {
        let s = String::from_utf8_lossy(&raw[..end]);
        return valid_literal(&s).then(|| s.into_owned());
    }
    None
}

const REGISTERS: &str =
    r"\b(?:e?[abcd]x|[abcd][lh]|e?(?:si|di|bp|sp)|[xyz]?mm[0-9]+)\b|\bst\([0-7]\)";

fn normalized_register(r: &str, frame: bool, registers: &mut HashMap<String, usize>) -> String {
    let family = match r {
        "eax" | "ax" | "al" | "ah" => "a",
        "ebx" | "bx" | "bl" | "bh" => "b",
        "ecx" | "cx" | "cl" | "ch" => "c",
        "edx" | "dx" | "dl" | "dh" => "d",
        "esi" | "si" => "si",
        "edi" | "di" => "di",
        "esp" | "sp" => "sp",
        "ebp" | "bp" => "bp",
        // x87 stack positions are operand roles, not allocatable registers.
        _ if r.starts_with("st(") => return r.into(),
        _ if r.starts_with("xmm") || r.starts_with("ymm") || r.starts_with("zmm") => &r[1..],
        _ => r,
    };
    let width = if r.starts_with("xmm") {
        "128"
    } else if r.starts_with("ymm") {
        "256"
    } else if r.starts_with("zmm") {
        "512"
    } else if r.starts_with("mm") {
        "64"
    } else if r.starts_with('e') {
        "32"
    } else if r.ends_with('l') {
        "8l"
    } else if r.ends_with('h') {
        "8h"
    } else {
        "16"
    };
    let name = if family == "sp" || (family == "bp" && frame) || ["a", "c", "d"].contains(&family) {
        family.to_string()
    } else {
        let next = registers.len();
        // MMX and SIMD register banks do not alias. XMM/YMM/ZMM do share a
        // family, but retain the width of the actual operand.
        let key = if r.starts_with("mm") {
            format!("mmx:{family}")
        } else {
            family.to_string()
        };
        format!("v{}", registers.entry(key).or_insert(next))
    };
    format!("{name}:{width}")
}

#[derive(Default, serde::Serialize)]
pub struct Labels {
    remapped: bool,
    names: BTreeMap<u32, Vec<String>>,
    units: Vec<(u32, u32, String)>,
    originals: BTreeMap<u32, u32>,
    maintained: BTreeMap<u32, (String, String)>,
}

impl Labels {
    pub fn load(
        map: Option<&Path>,
        baseline: Option<&Path>,
        source: Option<&Path>,
        bindings: Option<&pasmatch::project::bindings::TargetBindings>,
    ) -> Result<Self> {
        let mut out = Self {
            remapped: baseline.is_some(),
            ..Self::default()
        };
        if let Some(path) = map {
            let map = MapFile::read(path)?;
            let mut before: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
            if let Some(path) = baseline {
                for s in MapFile::read(path)?.symbols {
                    before.entry(s.name).or_default().insert(s.address);
                }
            }
            let mut after: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
            for s in map.symbols {
                out.names.entry(s.address).or_default().push(s.name.clone());
                after.entry(s.name).or_default().insert(s.address);
            }
            let mut origins: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
            for (name, aa) in after {
                if let Some(bb) = before.get(&name)
                    && aa.len() == 1
                    && bb.len() == 1
                {
                    origins
                        .entry(*aa.first().unwrap())
                        .or_default()
                        .insert(*bb.first().unwrap());
                }
            }
            out.originals = origins
                .into_iter()
                .filter(|(_, b)| b.len() == 1)
                .map(|(a, b)| (a, *b.first().unwrap()))
                .collect();
            out.units = map.contributions;
        }
        if let Some(path) = source {
            let routine = Regex::new(r"\{\s*@routine\s+(?:\$|0x)([0-9a-fA-F]+)\s+([^}\r\n]+)")?;
            let scaffold = Regex::new(r"\{\s*@scaffold\s+([^}\r\n]+)")?;
            let bracket =
                Regex::new(r"Unit bracket \(inferred\): \S+ 0x([0-9A-Fa-f]+)\.\.0x([0-9A-Fa-f]+)")?;
            let mut pending = vec![path.to_path_buf()];
            while let Some(path) = pending.pop() {
                if path.is_dir() {
                    for e in fs::read_dir(path)? {
                        pending.push(e?.path());
                    }
                } else if matches!(
                    path.extension().and_then(|s| s.to_str()),
                    Some("pas" | "dpr")
                ) {
                    let text = fs::read_to_string(&path)?;
                    let unit = path.file_stem().unwrap().to_string_lossy().into_owned();
                    if map.is_none() && bindings.is_none() {
                        for c in bracket.captures_iter(&text) {
                            out.units.push((
                                u32::from_str_radix(&c[1], 16)?,
                                u32::from_str_radix(&c[2], 16)?.saturating_add(1),
                                unit.clone(),
                            ));
                        }
                    }
                    for c in routine.captures_iter(&text) {
                        let address = u32::from_str_radix(&c[1], 16)?;
                        let address = if let Some(bindings) = bindings {
                            let Some(target) = bindings.resolve(address, false)? else {
                                continue;
                            };
                            target
                        } else {
                            address
                        };
                        out.maintained
                            .insert(address, (unit.clone(), c[2].trim().into()));
                    }
                    if let Some(bindings) = bindings {
                        for c in scaffold.captures_iter(&text) {
                            let name = c[1].trim();
                            if let Some(address) = bindings.symbol(&unit, name) {
                                ensure!(
                                    out.maintained
                                        .insert(address, (unit.clone(), name.into()))
                                        .is_none(),
                                    "Duplicate maintained target address {address:#x}"
                                );
                            }
                        }
                    }
                }
            }
        }
        out.units.sort();
        Ok(out)
    }
}

pub fn extract(
    binary: &Path,
    data: &[u8],
    inventory: Inventory,
    labels: Labels,
    recipe: String,
) -> Result<Index> {
    ensure!(
        inventory.sha256.eq_ignore_ascii_case(&digest(data)),
        "Function inventory belongs to a different binary"
    );
    let (image, unavailable_directories) = image(data)?;
    extract_image(
        binary,
        image,
        inventory,
        labels,
        recipe,
        unavailable_directories,
    )
}

fn extract_image(
    binary: &Path,
    image: Image,
    inventory: Inventory,
    labels: Labels,
    recipe: String,
    unavailable_directories: Vec<usize>,
) -> Result<Index> {
    let decoder = Decoder::new()?;
    let class_names = classes(&image);
    let imports: BTreeMap<_, _> = image
        .imports
        .iter()
        .map(|(a, i)| {
            (
                *a,
                format!(
                    "{}!{}",
                    i.dll.trim_end_matches(".dll"),
                    match &i.name {
                        pasmatch::native::image::ImportName::Name(s) => s.clone(),
                        pasmatch::native::image::ImportName::Ordinal(n) => format!("#{n}"),
                    }
                ),
            )
        })
        .collect();
    let mut boundaries = inventory.functions;
    boundaries.sort_by_key(|f| f.ea);
    ensure!(
        boundaries.windows(2).all(|w| w[0].ea != w[1].ea),
        "Duplicate function entry"
    );
    // IDA can follow a dump's stale jumps into unbacked sections. A partial body
    // must not acquire an exact fingerprint; omit it and report the entry instead.
    let mut unavailable_functions = Vec::new();
    boundaries.retain(|f| {
        let available = f
            .chunks
            .iter()
            .all(|&(a, b)| b > a && image.read(a, (b - a) as usize).len() == (b - a) as usize);
        if !available {
            unavailable_functions.push(f.ea);
        }
        available
    });
    let entries: HashSet<_> = boundaries.iter().map(|f| f.ea).collect();
    let mut code: Vec<_> = boundaries
        .iter()
        .flat_map(|f| f.instructions.iter().copied())
        .collect();
    code.sort_unstable();
    code.dedup();
    let mut thunks = BTreeMap::new();
    for &ea in &entries {
        let raw = image.read(ea, 6);
        if raw.starts_with(&[0xff, 0x25])
            && let Some(name) = u32_at(raw, 2).and_then(|p| imports.get(&p))
        {
            thunks.insert(ea, name.clone());
        }
    }
    let num = Regex::new(r"\b(?:0x[0-9a-f]+|[0-9]+)\b")?;
    let reg = Regex::new(REGISTERS)?;
    let mut literals = HashMap::new();
    let mut functions = Vec::new();
    let mut undecoded = BTreeSet::new();
    for f in boundaries {
        let mut chunks = f.chunks.clone();
        chunks.sort_by_key(|(a, _)| (*a != f.ea, *a));
        ensure!(
            !chunks.is_empty() && chunks[0].0 == f.ea,
            "No entry chunk at {:#x}",
            f.ea
        );
        let mut raw = Vec::new();
        let mut offsets = Vec::new();
        for &(a, b) in &chunks {
            ensure!(b > a, "Invalid chunk at {a:#x}");
            offsets.push((a, b, raw.len()));
            raw.extend_from_slice(image.read_exact(a, (b - a) as usize)?);
        }
        let local = |ea: u32| {
            offsets
                .iter()
                .find(|(a, b, _)| *a <= ea && ea < *b)
                .map(|(a, _, o)| *o + (ea - a) as usize)
        };
        let mut normalized = raw.clone();
        let mut refs: BTreeMap<usize, (usize, u32, &'static str)> = BTreeMap::new();
        for &(a, b, o) in &offsets {
            let begin = image.relocations.partition_point(|v| *v < a);
            for &site in &image.relocations[begin..] {
                if site.saturating_add(4) > b {
                    break;
                }
                refs.insert(
                    o + (site - a) as usize,
                    (4, read32(&image, site).unwrap(), "absolute"),
                );
            }
        }
        let mut heads = f.instructions;
        heads.sort_unstable();
        heads.dedup();
        heads.sort_by_key(|(a, _)| (!(chunks[0].0 <= *a && *a < chunks[0].1), *a));
        let mut decoded = Vec::new();
        for &(ea, n) in &heads {
            ensure!(
                n > 0 && n <= 15 && local(ea).is_some() && local(ea + n - 1).is_some(),
                "Invalid instruction at {ea:#x}"
            );
            let raw = image.read_exact(ea, n as usize)?;
            let item = decode_item(&decoder, ea, raw)?;
            undecoded.extend(item.undecoded);
            // IDA folds FWAIT + FNSTSW into one item; Capstone returns both.
            decoded.extend(item.instructions);
        }
        let frame = decoded.iter().take(6).any(|i| i.text == "mov ebp, esp");
        let addresses: HashSet<_> = decoded.iter().map(|i| i.address).collect();
        let mut result = Function {
            ea: f.ea,
            name: labels
                .names
                .get(&f.ea)
                .map(|v| v.join(" | "))
                .unwrap_or(f.name),
            bytes: raw.len() as u32,
            ..Function::default()
        };
        let units: BTreeSet<_> = labels
            .units
            .iter()
            .filter(|(a, b, _)| *a <= f.ea && f.ea < *b)
            .map(|(_, _, u)| u.clone())
            .collect();
        if units.len() == 1 {
            result.unit = units.first().unwrap().clone();
        }
        result.original = if labels.remapped {
            labels.originals.get(&f.ea).copied()
        } else {
            Some(f.ea)
        };
        if let Some((unit, name)) = result.original.and_then(|ea| labels.maintained.get(&ea)) {
            result.maintained = true;
            if result.unit.is_empty() {
                result.unit = unit.clone();
            }
            if !labels.names.contains_key(&f.ea) {
                result.name = format!("{unit}.{name}");
            }
        }
        result.category = if thunks.contains_key(&f.ea) {
            "imports"
        } else if result.unit.is_empty() {
            "unattributed"
        } else {
            pasmatch::inspect::coverage::category(&result.unit)
        }
        .into();
        let mut registers = HashMap::new();
        let mut leaders = BTreeSet::from([f.ea]);
        let mut branches = 0;
        let mut loops = 0;
        let mut returns = 0;
        for ins in &decoded {
            let offset = local(ins.address).unwrap();
            for (operand, target) in absolute_operands(&image, ins) {
                refs.entry(offset + operand)
                    .or_insert((4, target, "absolute"));
            }
            let pointers: Vec<_> = refs
                .range(offset..offset + ins.bytes.len())
                .filter(|(_, (_, _, kind))| *kind == "absolute")
                .map(|(_, (_, target, _))| *target)
                .collect();
            for ptr in &pointers {
                if entries.contains(ptr) && ins.mnemonic != "nop" {
                    result.code_sites.push(CallSite {
                        instruction: result.coarse.len() as u32,
                        target: *ptr,
                    });
                }
                if let Some(name) = imports.get(ptr) {
                    result.imports.push(name.clone());
                } else if let Some(name) = class_names.get(ptr) {
                    result.classes.push(name.clone());
                } else if let Some(text) = literals
                    .entry(*ptr)
                    .or_insert_with(|| literal(&image, *ptr, &code))
                {
                    result.strings.push(text.clone());
                    if ins.mnemonic != "nop" {
                        result.string_sites.push(StringSite {
                            instruction: result.coarse.len() as u32,
                            text: text.clone(),
                        });
                    }
                }
            }
            let target = if ins.call || ins.jump {
                ins.operands.first().and_then(|o| match o.op_type {
                    capstone::arch::x86::X86OperandType::Imm(n) => Some(n as u32),
                    _ => None,
                })
            } else {
                None
            };
            if let Some(t) = target {
                // Far branches in old protection stubs can have unusable
                // Capstone immediate metadata. Never mask outside the item.
                if matches!(ins.imm_size, 1 | 2 | 4)
                    && ins.imm_offset as usize + ins.imm_size as usize <= ins.bytes.len()
                {
                    refs.insert(
                        local(ins.address).unwrap() + ins.imm_offset as usize,
                        (
                            ins.imm_size as usize,
                            t,
                            if ins.call { "call" } else { "branch" },
                        ),
                    );
                }
                if ins.call || (ins.jump && !addresses.contains(&t)) {
                    if entries.contains(&t) {
                        result.calls.push(t);
                        result.call_sites.push(CallSite {
                            instruction: result.coarse.len() as u32,
                            target: t,
                        });
                    }
                    if let Some(name) = thunks.get(&t) {
                        result.imports.push(name.clone());
                    }
                } else if addresses.contains(&t) {
                    branches += 1;
                    loops += u32::from(t < ins.address);
                    leaders.insert(t);
                    leaders.insert(ins.end());
                }
            }
            if ins.ret {
                returns += 1;
                leaders.insert(ins.end());
            }
            if ins.mnemonic == "nop" {
                continue;
            }
            let operands = ins.text.strip_prefix(&ins.mnemonic).unwrap_or("").trim();
            let mut coarse = Vec::new();
            let mut fine = Vec::new();
            for op in operands.split(", ").filter(|s| !s.is_empty()) {
                let normalized: String = if op.contains('[') {
                    let width = ["xmmword", "qword", "dword", "word", "byte", "tbyte"]
                        .into_iter()
                        .find(|w| op.starts_with(w))
                        .unwrap_or("mem");
                    let region = if op.contains("fs:") {
                        "tls"
                    } else if op.contains("esp") || (frame && op.contains("ebp")) {
                        "stack"
                    } else if !pointers.is_empty() && !reg.is_match(op) {
                        "global"
                    } else {
                        "object"
                    };
                    coarse.push(format!("M{width}:{region}"));
                    num.replace_all(op, "N").into_owned()
                } else if reg.find(op).is_some_and(|m| m.as_str() == op) {
                    let width = if op.starts_with("st") {
                        "fpu"
                    } else if op.contains("mm") {
                        "simd"
                    } else if op.starts_with('e') {
                        "32"
                    } else if op.ends_with(['l', 'h']) {
                        "8"
                    } else {
                        "16"
                    };
                    coarse.push(format!("R{width}"));
                    op.into()
                } else {
                    let kind = if target.is_some() {
                        "target"
                    } else if !pointers.is_empty() {
                        "address"
                    } else if ["0", "1", "-1"].contains(&op) {
                        op
                    } else {
                        "constant"
                    };
                    coarse.push(format!("I:{kind}"));
                    if matches!(kind, "target" | "address") {
                        kind.into()
                    } else {
                        op.into()
                    }
                };
                let renamed = reg.replace_all(&normalized, |c: &regex::Captures<'_>| {
                    normalized_register(&c[0], frame, &mut registers)
                });
                fine.push(renamed.into_owned());
            }
            result.coarse.push(token(
                format!("{} {}", ins.mnemonic, coarse.join(",")).as_bytes(),
            ));
            result.fine.push(token(
                format!("{} {}", ins.mnemonic, fine.join(",")).as_bytes(),
            ));
            result.ops.push(token(ins.mnemonic.as_bytes()));
        }
        let mut hash = Sha256::new();
        for (a, b) in &chunks {
            hash.update((b - a).to_le_bytes());
        }
        let mut aliases = HashMap::new();
        for (offset, (width, target, kind)) in refs {
            ensure!(
                offset + width <= normalized.len(),
                "Reference crosses function body at {:#x}: offset {offset}, width {width}, body {}",
                result.ea,
                normalized.len()
            );
            normalized[offset..offset + width].fill(0);
            hash.update((offset as u64).to_le_bytes());
            hash.update((width as u64).to_le_bytes());
            hash.update(kind.as_bytes());
            let identity = if let Some(o) = local(target) {
                format!("local:{o}")
            } else if let Some(s) = imports.get(&target) {
                format!("iat:{s}")
            } else if let Some(s) = thunks.get(&target) {
                format!("import:{s}")
            } else if let Some(s) = class_names.get(&target) {
                format!("class:{s}")
            } else if let Some(Some(s)) = literals.get(&target) {
                format!("string:{s}")
            } else {
                let next = aliases.len();
                format!("external:{}", aliases.entry(target).or_insert(next))
            };
            hash.update((identity.len() as u64).to_le_bytes());
            hash.update(identity.as_bytes());
        }
        hash.update(&normalized);
        result.exact = format!("{:x}", hash.finalize());
        for refs in [
            &mut result.strings,
            &mut result.imports,
            &mut result.classes,
        ] {
            refs.sort();
            refs.dedup();
        }
        result.calls.sort_unstable();
        result.calls.dedup();
        result.cfg = [
            leaders.iter().filter(|a| addresses.contains(a)).count() as u32,
            branches,
            loops,
            returns,
        ];
        functions.push(result);
    }
    let mut vmts = BTreeMap::new();
    for (vmt, name) in class_names {
        let mut slots = BTreeMap::new();
        for slot in (-32i32..1024).step_by(4) {
            if let Some(t) = read32(&image, vmt.wrapping_add_signed(slot))
                && entries.contains(&t)
            {
                slots.insert(slot, t);
            } else if slot >= 0 {
                break;
            }
        }
        vmts.insert(name, slots);
    }
    Ok(Index {
        version: INDEX_VERSION,
        sha256: inventory.sha256.to_ascii_lowercase(),
        recipe,
        binary: binary.display().to_string(),
        label: String::new(),
        unavailable_directories,
        unavailable_functions,
        undecoded: undecoded.into_iter().collect(),
        functions,
        vmts,
    })
}

struct DecodedItem {
    instructions: Vec<Instruction>,
    undecoded: Option<(u32, u32)>,
}

fn decode_item(decoder: &Decoder, ea: u32, raw: &[u8]) -> Result<DecodedItem> {
    let mut ins = decoder.decode_prefix(ea, raw)?;
    let consumed: usize = ins.iter().map(|i| i.bytes.len()).sum();
    let missing = if consumed < raw.len() {
        // Older executables contain invalid x87 encodings that IDA marks code.
        // Retain those bytes as a token rather than dropping part of the body.
        let address = ea + consumed as u32;
        let bytes = raw[consumed..].to_vec();
        let missing = (address, bytes.len() as u32);
        let text = format!(
            "invalid {}",
            bytes.iter().map(|b| format!("{b:02x}")).collect::<String>()
        );
        ins.push(Instruction {
            address,
            bytes,
            id: 0,
            mnemonic: "invalid".into(),
            text,
            operands: Vec::new(),
            written: Vec::new(),
            read: Vec::new(),
            call: false,
            jump: false,
            ret: false,
            imm_offset: 0,
            imm_size: 0,
            disp_offset: 0,
            disp_size: 0,
        });
        Some(missing)
    } else {
        None
    };
    Ok(DecodedItem {
        instructions: ins,
        undecoded: missing,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_labels_resolve_overlay_identities_and_ignore_donor_brackets() -> Result<()> {
        let path =
            std::env::temp_dir().join(format!("rangers-overlay-labels-{}", std::process::id()));
        fs::create_dir_all(path.join("source"))?;
        fs::write(
            path.join("source/Probe.pas"),
            "// Unit bracket (inferred): Probe 0x401000..0x401fff\n{ @routine $401000 Kept }\n{ @routine $401100 Gone }\n{ @scaffold Added }\n",
        )?;
        fs::write(
            path.join("project.toml"),
            "[project]\nsource='source'\nbindings='bindings.json'\n",
        )?;
        fs::write(
            path.join("bindings.json"),
            r#"{"version":1,"addresses":{"0x401000":5246976,"0x401100":null},"symbols":{"Probe.Added":5247232}}"#,
        )?;
        let input = super::super::source_bindings(&path.join("source"), None)?.unwrap();
        let bindings = pasmatch::project::bindings::TargetBindings::open(&input.path)?;
        let labels = Labels::load(None, None, Some(&path.join("source")), Some(&bindings))?;
        assert!(labels.units.is_empty());
        assert_eq!(labels.maintained.len(), 2);
        assert_eq!(
            labels.maintained[&0x501000],
            ("Probe".into(), "Kept".into())
        );
        assert_eq!(
            labels.maintained[&0x501100],
            ("Probe".into(), "Added".into())
        );
        assert!(!labels.maintained.contains_key(&0x401000));
        fs::remove_dir_all(path)?;
        Ok(())
    }

    #[test]
    fn fwait_and_unsupported_x87_items_retain_every_byte() -> Result<()> {
        let decoder = Decoder::new()?;
        let item = decode_item(&decoder, 0x1000, &[0x9b, 0xdf, 0xe0])?;
        let (ins, missing) = (item.instructions, item.undecoded);
        assert!(missing.is_none());
        assert_eq!(ins.len(), 2);
        assert_eq!(
            ins.iter().flat_map(|i| i.bytes.clone()).collect::<Vec<_>>(),
            [0x9b, 0xdf, 0xe0]
        );
        let item = decode_item(&decoder, 0x1000, &[0xde, 0xd7])?;
        let (ins, missing) = (item.instructions, item.undecoded);
        assert_eq!(missing, Some((0x1000, 2)));
        assert_eq!(ins[0].bytes, [0xde, 0xd7]);
        Ok(())
    }

    #[test]
    fn absolute_addresses_without_relocations_preserve_nonpointer_operands() -> Result<()> {
        let image = Image::fixture(0x401000, vec![0; 128], Vec::new());
        let instructions = Decoder::new()?.decode(
            0x401000,
            &[
                0xa1, 0x30, 0x10, 0x40, 0x00, // mov eax, [global]
                0xba, 0x34, 0x10, 0x40, 0x00, // mov edx, pointer
                0x3d, 0x34, 0x10, 0x40, 0x00, // cmp eax, constant
                0x8b, 0x85, 0x30, 0x10, 0x40, 0x00, // mov eax, [ebp + field]
                0x64, 0xa1, 0x30, 0x10, 0x40, 0x00, // mov eax, fs:[offset]
            ],
        )?;
        assert_eq!(
            absolute_operands(&image, &instructions[0]),
            vec![(1, 0x401030)]
        );
        assert_eq!(
            absolute_operands(&image, &instructions[1]),
            vec![(1, 0x401034)]
        );
        for ins in &instructions[2..] {
            assert!(absolute_operands(&image, ins).is_empty());
        }
        Ok(())
    }

    #[test]
    fn literals_exclude_code_and_require_valid_managed_headers() {
        let mut bytes = vec![0; 128];
        bytes[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
        bytes[4..8].copy_from_slice(&6u32.to_le_bytes());
        bytes[8..14].copy_from_slice(b"Planet");
        let image = Image::fixture(0x1000, bytes, Vec::new());
        assert_eq!(literal(&image, 0x1008, &[]).as_deref(), Some("Planet"));
        assert_eq!(literal(&image, 0x1008, &[(0x1006, 5)]), None);
    }

    #[test]
    fn ansi_literals_do_not_depend_on_padding_or_length_parity() {
        for text in [b"Error.OpenFile".as_slice(), b"Error.CloseFile".as_slice()] {
            for padding in [0, 0x41, 0xff] {
                let mut bytes = vec![padding; 128];
                bytes[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
                bytes[4..8].copy_from_slice(&(text.len() as u32).to_le_bytes());
                bytes[8..8 + text.len()].copy_from_slice(text);
                bytes[8 + text.len()] = 0;
                let image = Image::fixture(0x1000, bytes, Vec::new());
                assert_eq!(
                    literal(&image, 0x1008, &[]).as_deref(),
                    Some(std::str::from_utf8(text).unwrap()),
                    "padding {padding:#x}"
                );
            }
        }
        let mut bytes = vec![0; 64];
        bytes[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
        bytes[4..8].copy_from_slice(&6u32.to_le_bytes());
        bytes[8..14].copy_from_slice(&[0xcf, 0xf0, 0xe8, 0xe2, 0xe5, 0xf2]);
        let image = Image::fixture(0x1000, bytes, Vec::new());
        assert_eq!(literal(&image, 0x1008, &[]).as_deref(), Some("Привет"));
    }

    #[test]
    fn managed_ansi_binary_data_does_not_fall_back_to_wide_text() {
        let mut bytes = vec![0; 64];
        bytes[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
        bytes[4..8].copy_from_slice(&8u32.to_le_bytes());
        // Valid UTF-16 Chinese, but invalid ANSI text under the actual header.
        bytes[8..16].copy_from_slice(&[0x01, 0x4e, 0x02, 0x4e, 0x03, 0x4e, 0x04, 0x4e]);
        let image = Image::fixture(0x1000, bytes, Vec::new());
        assert_eq!(literal(&image, 0x1008, &[]), None);
    }

    #[test]
    fn wide_literals_respect_bstr_bytes_and_unicode_string_characters() {
        let text = "Wide Привет";
        let words: Vec<_> = text.encode_utf16().collect();
        for managed in [false, true] {
            let mut bytes = vec![0; 128];
            if managed {
                bytes[0..4].copy_from_slice(&0x0002_04b0u32.to_le_bytes());
                bytes[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
            }
            let n = words.len() * if managed { 1 } else { 2 };
            bytes[8..12].copy_from_slice(&(n as u32).to_le_bytes());
            for (k, word) in words.iter().enumerate() {
                bytes[12 + k * 2..14 + k * 2].copy_from_slice(&word.to_le_bytes());
            }
            let image = Image::fixture(0x1000, bytes, Vec::new());
            assert_eq!(literal(&image, 0x100c, &[]).as_deref(), Some(text));
        }
        // Missing terminators or unpaired surrogates are not evidence.
        assert_eq!(wide_literal(&[b'A', 0, b'B', 0], 4), None);
        assert_eq!(wide_literal(&[0, 0xd8, b'A', 0, 0, 0], 4), None);
    }

    #[test]
    fn register_renaming_preserves_width_byte_lane_and_architectural_roles() {
        let normalized = |r, frame| normalized_register(r, frame, &mut HashMap::new());
        assert_eq!(normalized("ebx", false), normalized("esi", false));
        assert_ne!(normalized("eax", false), normalized("ax", false));
        assert_ne!(normalized("al", false), normalized("ah", false));
        assert_ne!(normalized("bl", false), normalized("bh", false));
        assert_ne!(normalized("ebx", false), normalized("bx", false));
        assert_ne!(normalized("esi", false), normalized("si", false));
        assert_ne!(normalized("esp", true), normalized("sp", true));
        assert_ne!(normalized("ebp", true), normalized("bp", true));
        assert_ne!(normalized("ebp", true), normalized("ebx", true));
        assert_ne!(normalized("st(0)", false), normalized("st(1)", false));
        assert_ne!(normalized("xmm0", false), normalized("ymm0", false));
        assert_ne!(normalized("mm0", false), normalized("xmm0", false));
        let mut registers = HashMap::new();
        assert_eq!(normalized_register("ebx", false, &mut registers), "v0:32");
        assert_eq!(normalized_register("esi", false, &mut registers), "v1:32");
        assert_eq!(normalized_register("bl", false, &mut registers), "v0:8l");
    }

    #[test]
    fn register_recognition_and_renaming_preserve_mmx_and_simd_banks() -> Result<()> {
        let regex = Regex::new(REGISTERS)?;
        let registers = "mm0, mm1, xmm0, ymm0, zmm0, st(0), st(1)";
        assert_eq!(
            regex
                .find_iter(registers)
                .map(|m| m.as_str())
                .collect::<Vec<_>>(),
            ["mm0", "mm1", "xmm0", "ymm0", "zmm0", "st(0)", "st(1)"]
        );
        let mut registers = HashMap::new();
        assert_eq!(normalized_register("mm0", false, &mut registers), "v0:64");
        assert_eq!(normalized_register("mm1", false, &mut registers), "v1:64");
        assert_eq!(normalized_register("mm0", false, &mut registers), "v0:64");
        assert_eq!(normalized_register("xmm0", false, &mut registers), "v2:128");
        assert_eq!(normalized_register("ymm0", false, &mut registers), "v2:256");
        assert_eq!(normalized_register("zmm0", false, &mut registers), "v2:512");
        Ok(())
    }

    fn fixture_index(base: u32, text: &[u8]) -> Result<Index> {
        let mut bytes = vec![0; 256];
        let mut body = vec![0xba]; // mov edx, string pointer
        body.extend_from_slice(&(base + 0x88).to_le_bytes());
        body.push(0x90);
        for (k, target) in [base + 0x40, base + 0x50, base + 0x40, base + 0x40]
            .into_iter()
            .enumerate()
        {
            let next = base + body.len() as u32 + 5;
            body.push(if k == 3 { 0xe9 } else { 0xe8 }); // last is a tail call
            body.extend_from_slice(&target.wrapping_sub(next).to_le_bytes());
            if k == 0 {
                body.push(0x90);
            }
        }
        bytes[..body.len()].copy_from_slice(&body);
        bytes[0x40] = 0xc3;
        bytes[0x50] = 0xc3;
        bytes[0x80..0x84].copy_from_slice(&u32::MAX.to_le_bytes());
        bytes[0x84..0x88].copy_from_slice(&(text.len() as u32).to_le_bytes());
        bytes[0x88..0x88 + text.len()].copy_from_slice(text);
        let decoder = Decoder::new()?;
        let mut functions = Vec::new();
        for (offset, size) in [(0, body.len()), (0x40, 1), (0x50, 1)] {
            let ea = base + offset as u32;
            functions.push(Boundary {
                ea,
                name: format!("sub_{ea:x}"),
                chunks: vec![(ea, ea + size as u32)],
                instructions: decoder
                    .decode(ea, &bytes[offset..offset + size])?
                    .iter()
                    .map(|ins| (ins.address, ins.bytes.len() as u32))
                    .collect(),
            });
        }
        extract_image(
            Path::new("fixture.exe"),
            Image::fixture(base, bytes, Vec::new()),
            Inventory {
                sha256: String::new(),
                functions,
            },
            Labels::default(),
            String::new(),
            Vec::new(),
        )
    }

    #[test]
    fn call_sites_preserve_order_repetition_and_nop_free_instruction_positions() -> Result<()> {
        let index = fixture_index(0x1000, b"Error.OpenFile")?;
        let f = &index.functions[0];
        assert_eq!(f.calls, [0x1040, 0x1050]);
        assert_eq!(
            f.call_sites
                .iter()
                .map(|s| (s.instruction, s.target))
                .collect::<Vec<_>>(),
            [(1, 0x1040), (2, 0x1050), (3, 0x1040), (4, 0x1040)]
        );
        assert_eq!(f.coarse.len(), 5);
        Ok(())
    }

    #[test]
    fn exact_fingerprints_preserve_string_identity_across_relocation() -> Result<()> {
        let first = fixture_index(0x1000, b"Error.OpenFile")?;
        let moved = fixture_index(0x2000, b"Error.OpenFile")?;
        let changed = fixture_index(0x1000, b"Error.SaveFile")?;
        assert_eq!(first.functions[0].strings, ["Error.OpenFile"]);
        assert_eq!(first.functions[0].exact, moved.functions[0].exact);
        assert_ne!(first.functions[0].exact, changed.functions[0].exact);
        // Approximate body retrieval still sees the same instructions.
        assert_eq!(first.functions[0].fine, changed.functions[0].fine);
        Ok(())
    }

    fn callback_fixture_index(base: u32) -> Result<Index> {
        let mut bytes = vec![0; 256];
        let mut body = Vec::new();
        for (k, (opcode, target)) in [
            (0xb8, base + 0x40), // mov eax, first callback
            (0xba, base + 0x88), // mov edx, first setting name
            (0xb9, base + 0x50), // mov ecx, second callback
            (0x68, base + 0xb8), // push second setting name
            (0xbb, base + 0x40), // mov ebx, repeated first callback
            (0x68, base + 0x88), // push repeated first setting name
        ]
        .into_iter()
        .enumerate()
        {
            body.push(opcode);
            body.extend_from_slice(&target.to_le_bytes());
            if k == 1 {
                body.push(0x90);
            }
        }
        body.push(0xc3);
        bytes[..body.len()].copy_from_slice(&body);
        bytes[0x40] = 0xc3;
        bytes[0x50] = 0xc3;
        for (header, text) in [(0x80, b"Slider.First".as_slice()), (0xb0, b"Slider.Second")] {
            bytes[header..header + 4].copy_from_slice(&u32::MAX.to_le_bytes());
            bytes[header + 4..header + 8].copy_from_slice(&(text.len() as u32).to_le_bytes());
            bytes[header + 8..header + 8 + text.len()].copy_from_slice(text);
        }
        let decoder = Decoder::new()?;
        let functions = [(0, body.len()), (0x40, 1), (0x50, 1)]
            .into_iter()
            .map(|(offset, size)| {
                let ea = base + offset as u32;
                Ok(Boundary {
                    ea,
                    name: format!("sub_{ea:x}"),
                    chunks: vec![(ea, ea + size as u32)],
                    instructions: decoder
                        .decode(ea, &bytes[offset..offset + size])?
                        .iter()
                        .map(|ins| (ins.address, ins.bytes.len() as u32))
                        .collect(),
                })
            })
            .collect::<Result<Vec<_>>>()?;
        extract_image(
            Path::new("callbacks.exe"),
            Image::fixture(base, bytes, Vec::new()),
            Inventory {
                sha256: String::new(),
                functions,
            },
            Labels::default(),
            String::new(),
            Vec::new(),
        )
    }

    #[test]
    fn callback_and_literal_sites_preserve_binding_landmarks_without_inventing_calls() -> Result<()>
    {
        let index = callback_fixture_index(0x1000)?;
        let relocated = callback_fixture_index(0x2000)?;
        let f = &index.functions[0];
        assert!(f.calls.is_empty());
        assert!(f.call_sites.is_empty());
        assert_eq!(f.coarse.len(), 7);
        assert_eq!(
            f.code_sites
                .iter()
                .map(|s| (s.instruction, s.target))
                .collect::<Vec<_>>(),
            [(0, 0x1040), (2, 0x1050), (4, 0x1040)]
        );
        assert_eq!(
            f.string_sites
                .iter()
                .map(|s| (s.instruction, s.text.as_str()))
                .collect::<Vec<_>>(),
            [
                (1, "Slider.First"),
                (3, "Slider.Second"),
                (5, "Slider.First")
            ]
        );
        assert_eq!(f.strings, ["Slider.First", "Slider.Second"]);
        assert_eq!(f.exact, relocated.functions[0].exact);
        Ok(())
    }
}
