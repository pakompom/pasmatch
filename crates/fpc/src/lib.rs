//! Match i386 ELF functions at their declared symbol boundaries.
mod case_table;
mod discovery;
mod graph;
mod objects;
mod relocations;
mod source;
use pasmatch::matching::report::{number, percent};
mod elf;
use crate::elf::{Image, Location, Symbol};
use anyhow::{Context, Result, bail, ensure};
use capstone::arch::x86::X86OperandType;
use goblin::elf::{
    reloc::{R_386_32, R_386_PC32, R_386_PLT32, Reloc},
    sym,
};
use pasmatch::native::x86::{Decoder, Instruction};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[derive(Default, Deserialize)]
struct Settings {
    native: Option<PathBuf>,
    objects: Option<PathBuf>,
    linked: Option<PathBuf>,
    linked_symbols: Option<PathBuf>,
    unit_ownership: Option<PathBuf>,
    #[serde(default)]
    platform_unit_dirs: Vec<PathBuf>,
    #[serde(default)]
    game_unit_dirs: Vec<PathBuf>,
    #[serde(default)]
    aliases: Vec<PathBuf>,
    #[serde(default)]
    defines: Vec<String>,
}

#[derive(Deserialize)]
struct Config {
    #[serde(default)]
    fpc: Settings,
    project: ProjectSettings,
}

#[derive(Deserialize)]
struct ProjectSettings {
    cache: Option<PathBuf>,
    source: Option<PathBuf>,
    program: Option<PathBuf>,
}

fn read_aliases(paths: &[PathBuf]) -> Result<BTreeMap<String, String>> {
    let mut aliases = BTreeMap::new();
    for path in paths {
        let data = fs::read_to_string(path).with_context(|| format!("Read {}", path.display()))?;
        for (i, line) in data.lines().map(str::trim).enumerate() {
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let fields: Vec<_> = line.split('\t').collect();
            ensure!(
                fields.len() >= 2,
                "{}:{}: expected two tab-separated symbols",
                path.display(),
                i + 1
            );
            let [first, target] = [fields[0], fields[1]];
            if first == "built_symbol" || first == "-" || target == "-" {
                continue;
            }
            for name in [Some(&first), fields.get(3)]
                .into_iter()
                .flatten()
                .filter(|s| !s.is_empty())
            {
                let target = target.to_string();
                let old = aliases.insert(name.to_ascii_uppercase(), target.clone());
                ensure!(
                    old.is_none_or(|old| old == target),
                    "{}:{}: conflicting bindings for {name}",
                    path.display(),
                    i + 1
                );
            }
        }
    }
    Ok(aliases)
}

fn object_paths(path: &Path, allow_empty: bool) -> Result<Vec<PathBuf>> {
    if !path.is_dir() {
        return Ok(vec![path.to_owned()]);
    }
    let mut paths = Vec::new();
    for entry in fs::read_dir(path)? {
        let path = entry?.path();
        if path.is_file() && path.extension().is_some_and(|e| e == "o") {
            paths.push(path);
        }
    }
    paths.sort();
    ensure!(
        allow_empty || !paths.is_empty(),
        "No .o files in {}",
        path.display()
    );
    Ok(paths)
}

fn hex_address(name: &str) -> Option<u32> {
    u32::from_str_radix(name.trim_start_matches("0X").trim_start_matches('$'), 16).ok()
}

fn numbered_literal(name: &str) -> bool {
    name.rsplit_once("$_").is_some_and(|(_, suffix)| {
        let Some((prefix, digits)) = suffix.split_at_checked(2) else {
            return false;
        };
        prefix.eq_ignore_ascii_case("LD")
            && !digits.is_empty()
            && digits.bytes().all(|c| c.is_ascii_digit())
    })
}

#[derive(Clone, Copy, PartialEq)]
struct Alias {
    location: Location,
    extent: Option<u32>,
}

struct Bindings<'a> {
    native: &'a Image,
    linked: Option<&'a Image>,
    objects: graph::Addresses,
    // Only explicit compatibility bindings from the TSV accept case variants.
    aliases: BTreeMap<String, Option<Alias>>,
}

impl<'a> Bindings<'a> {
    fn new(
        native: &'a Image,
        aliases: BTreeMap<String, String>,
        built: &[Image],
        linked: Option<&'a Image>,
    ) -> Result<Self> {
        let mut context = Self {
            native,
            linked,
            aliases: BTreeMap::new(),
            objects: graph::Addresses::default(),
        };
        let mut resolved = BTreeMap::new();
        let mut reviewed = graph::ReviewedObjects::default();
        let mut claimed = Vec::<(Location, u32)>::new();
        let mut folded = BTreeMap::new();
        if !aliases.is_empty() {
            for (name, loc) in &native.names {
                folded
                    .entry(name.to_ascii_uppercase())
                    .and_modify(|old| {
                        if *old != *loc {
                            *old = None;
                        }
                    })
                    .or_insert(*loc);
            }
        }
        for (key, alias) in aliases {
            if !alias.starts_with("0x") && !alias.starts_with("0X") {
                let target = native
                    .names
                    .get(&alias)
                    .or_else(|| folded.get(&alias.to_ascii_uppercase()));
                resolved.insert(
                    key,
                    target.copied().flatten().map(|location| Alias {
                        location,
                        extent: None,
                    }),
                );
                continue;
            }
            let address = hex_address(&alias.to_ascii_uppercase())
                .with_context(|| format!("Invalid address binding {alias} for {key}"))?;
            resolved.insert(key.clone(), None);
            let Some(target) = native.location(address).filter(|loc| native.data(*loc)) else {
                continue;
            };
            let mut verified = false;
            let mut extent = None;
            let mut objects = reviewed.clone();
            for image in built {
                let locations: BTreeSet<_> = image
                    .names
                    .iter()
                    .filter(|(name, _)| name.eq_ignore_ascii_case(&key))
                    .map(|(_, loc)| *loc)
                    .collect();
                if locations.is_empty() {
                    continue;
                }
                let Some(loc) = locations
                    .first()
                    .copied()
                    .flatten()
                    .filter(|_| locations.len() == 1)
                else {
                    verified = false;
                    break;
                };
                let mut definitions = image
                    .aliases(loc)
                    .filter(|s| s.name.eq_ignore_ascii_case(&key));
                let Some(symbol) = definitions.next() else {
                    verified = false;
                    break;
                };
                if symbol.kind != sym::STT_OBJECT
                    || symbol.size == 0
                    || !image.data(loc)
                    || definitions.any(|s| s.kind != symbol.kind || s.size != symbol.size)
                    || extent
                        .replace(symbol.size)
                        .is_some_and(|old| old != symbol.size)
                    || native.has_fixup(target, symbol.size)
                    || !(objects::string_fields(image, loc, symbol.size).is_some_and(|fields| {
                        image
                            .read(loc, symbol.size)
                            .zip(native.read(target, symbol.size))
                            .is_some_and(|(input, original)| {
                                objects::equal_initializer(native, original, input, &fields)
                            })
                    }) || graph::verified_initializer(
                        &context,
                        image,
                        symbol,
                        target,
                        &mut objects,
                    ))
                    || linked
                        .and_then(|image| image.names.get(&symbol.name).copied().flatten())
                        .is_some_and(|left| objects.bind(left, target, symbol.size).is_none())
                {
                    verified = false;
                    break;
                }
                verified = true;
            }
            if verified && let Some(size) = extent {
                let end = u64::from(target.1) + u64::from(size);
                if claimed.iter().any(|&(at, len)| {
                    at.0 == target.0
                        && u64::from(at.1) < end
                        && u64::from(target.1) < u64::from(at.1) + u64::from(len)
                }) {
                    continue;
                }
                claimed.push((target, size));
                reviewed = objects;
                resolved.insert(
                    key,
                    Some(Alias {
                        location: target,
                        extent,
                    }),
                );
            }
        }
        context.aliases = resolved;
        Ok(context)
    }

    fn bounded(&self, name: &str) -> bool {
        self.objects.independent(name).is_some()
            || self
                .aliases
                .get(&name.to_ascii_uppercase())
                .is_some_and(|a| a.is_some_and(|v| v.extent.is_some()))
    }

    fn named(&self, name: &str) -> Option<Location> {
        if !self.aliases.is_empty()
            && let Some(target) = self.aliases.get(&name.to_ascii_uppercase())
        {
            return target.map(|alias| alias.location);
        }
        // FPC numbers local literals in source order, independently in each build.
        if name.starts_with('.') || numbered_literal(name) {
            return None;
        }
        if graph::family(name).is_some() {
            return self.native.location(self.objects.independent(name)?.0);
        }
        self.native.names.get(name).copied().flatten()
    }

    fn at(&self, image: &Image, loc: Location) -> Option<u32> {
        let mut addresses = BTreeSet::new();
        for s in image.aliases(loc) {
            if let Some(n) = self.named(&s.name) {
                addresses.insert(self.native.address(n));
            }
        }
        if !addresses.is_empty() {
            return (addresses.len() == 1).then(|| *addresses.first().unwrap());
        }
        // A linker can reference an interior byte of a named data object.
        let (&start, _) = image.at.range((loc.0, 0)..loc).next_back()?;
        let delta = loc.1 - start.1;
        for s in image
            .aliases(start)
            .filter(|s| s.kind == sym::STT_OBJECT && s.size > delta)
        {
            if let Some(n) = self.named(&s.name)
                && (self
                    .native
                    .aliases(n)
                    .any(|ns| ns.kind == sym::STT_OBJECT && ns.size > delta)
                    || self
                        .aliases
                        .get(&s.name.to_ascii_uppercase())
                        .copied()
                        .flatten()
                        .is_some_and(|alias| {
                            alias.location == n && alias.extent.is_some_and(|size| delta < size)
                        }))
            {
                addresses.insert(self.native.address(n).wrapping_add(delta));
            }
        }
        (addresses.len() == 1).then(|| *addresses.first().unwrap())
    }
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn address_immediate(ins: &Instruction) -> bool {
    ins.imm_size == 4
        && matches!(ins.mnemonic.as_str(), "mov" | "push")
        && ins
            .operands
            .last()
            .is_some_and(|op| matches!(op.op_type, X86OperandType::Imm(_)))
}

fn equal_literal(
    built: &Image,
    b: Location,
    native: &Image,
    n: Location,
    instruction: Option<(&Instruction, u32)>,
) -> bool {
    if !built.readonly_data(b) || !native.readonly_data(n) {
        return false;
    }
    // Smartlinked FPC objects give many anonymous literals their own input
    // section. Preserve its complete contents and the interior reference offset.
    let (section, size) = built.section(b);
    if built.relocatable
        && section.starts_with(".rodata.n_")
        && numbered_literal(section)
        && b.1 < size
        && let Some(start) = n.1.checked_sub(b.1)
    {
        let original = (n.0, start);
        if !built.has_fixup((b.0, 0), size)
            && !native.has_fixup(original, size)
            && let Some(bytes) = built.read((b.0, 0), size)
            && native.read(original, size) == Some(bytes)
        {
            return true;
        }
    }
    if let Some((ins, field)) = instruction && field == u32::from(ins.disp_offset)
        && matches!(ins.mnemonic.as_str(), "fld" | "fadd" | "fsub" | "fsubr" | "fmul" | "fdiv" | "fdivr" | "fcom" | "fcomp" | "fild")
        && let Some(width) = ins.operands.iter().find_map(|op| {
            matches!(op.op_type, X86OperandType::Mem(m) if m.base().0 == 0 && m.index().0 == 0 && m.segment().0 == 0)
                .then_some(u32::from(op.size)).filter(|size| *size > 0)
        })
        && !built.has_fixup(b, width) && !native.has_fixup(n, width)
        && let Some(bytes) = built.read(b, width) {
        return Some(bytes) == native.read(n, width)
    }
    // FPC 3.0 AnsiString literal, with refcount -1, length, payload and trailing NUL.
    let header = |(section, off): Location| Some((section, off.checked_sub(12)?));
    let Some(head) = header(b).and_then(|l| built.read(l, 12)) else {
        return false;
    };
    if header(n).and_then(|l| native.read(l, 12)) != Some(head)
        || head[2..4] != [1, 0]
        || word(&head[4..]) != u32::MAX
    {
        return false;
    }
    let length = word(&head[8..]);
    (1..65536).contains(&length)
        && !built.has_fixup(header(b).unwrap(), 12 + length + 1)
        && !native.has_fixup(header(n).unwrap(), 12 + length + 1)
        && built.read(b, length + 1).is_some_and(|bytes| {
            bytes.last() == Some(&0) && native.read(n, length + 1) == Some(bytes)
        })
}

struct Pair<'a> {
    built: &'a Image,
    b: &'a Symbol,
    native: &'a Image,
    n: &'a Symbol,
    bindings: &'a Bindings<'a>,
}

impl Pair<'_> {
    /// Resolve the version selected by the linker at this specific object relocation.
    fn linked_import(&self, r: &Reloc) -> Option<&str> {
        let linked = self.bindings.linked?;
        let loc = linked.names.get(&self.b.name).copied().flatten()?;
        let caller = &linked.symbols[*linked.functions.get(&loc)?];
        let b = self.b.location?;
        if caller.size != self.b.size || linked.has_fixup(loc, caller.size) {
            return None;
        }
        let object = self.built.read(b, caller.size)?;
        let code = linked.read(loc, caller.size)?;
        // An older executable may contain the same routine name. Require its
        // complete body to agree with the object outside the linker operands.
        let mut end = 0;
        for ((_, at), fixup) in self.built.relocations.range(b..(b.0, b.1 + caller.size)) {
            let off = (at - b.1) as usize;
            if !matches!(fixup.r_type, R_386_PC32 | R_386_PLT32 | R_386_32)
                || off < end
                || off + 4 > code.len()
                || object[end..off] != code[end..off]
            {
                return None;
            }
            end = off + 4;
        }
        if object[end..] != code[end..] {
            return None;
        }
        let off = (r.r_offset as u32).checked_sub(b.1)?;
        let mut destination = word(code.get(off as usize..off as usize + 4)?);
        if matches!(r.r_type, R_386_PC32 | R_386_PLT32) {
            destination = destination
                .wrapping_add(linked.address(loc))
                .wrapping_add(off + 4);
        }
        linked.plt_imports.get(&destination).map(String::as_str)
    }

    fn rel_target(
        &self,
        r: &Reloc,
        addend: u32,
        target: u32,
        ins: Option<(&Instruction, u32)>,
    ) -> Option<bool> {
        let sym = &self.built.symbols[r.r_sym];
        if let Some(loc) = self.bindings.named(&sym.name) {
            if self.bindings.bounded(&sym.name) {
                return (r.r_type == R_386_32)
                    .then_some(())
                    .and_then(|_| self.bindings.objects.target(self, sym, addend, ins))
                    .map(|a| a == target);
            }
            return Some(self.native.address(loc).wrapping_add(addend) == target);
        }
        if self
            .bindings
            .aliases
            .contains_key(&sym.name.to_ascii_uppercase())
        {
            return None;
        }
        let takes_address = r.r_type == R_386_32
            && ins.is_some_and(|(ins, field)| {
                address_immediate(ins) && field == u32::from(ins.imm_offset)
            });
        if (matches!(r.r_type, R_386_PC32 | R_386_PLT32) || takes_address)
            && addend == 0
            && sym.undefined
            && matches!(sym.kind, sym::STT_NOTYPE | sym::STT_FUNC)
            && let Some(import) = self.native.plt_imports.get(&target)
        {
            if !sym.name.contains('@') && import.contains('@') {
                if import.split_once('@')?.0 != sym.name {
                    return Some(false);
                }
                let selected = self.linked_import(r)?;
                if selected.split('@').next()? != sym.name {
                    return None;
                }
                return Some(selected == import);
            }
            return Some(import == &sym.name);
        }
        if r.r_type == R_386_PLT32 {
            return None;
        }
        if r.r_type == R_386_32
            && let Some(address) = self.bindings.objects.target(self, sym, addend, ins)
        {
            return Some(address == target);
        }
        let loc = sym.location?;
        let b = (loc.0, loc.1.wrapping_add(addend));
        let (bs, off) = self.b.location.unwrap();
        if b.0 == bs && (off..off + self.b.size).contains(&b.1) {
            return Some(
                self.native
                    .address(self.n.location.unwrap())
                    .wrapping_add(b.1 - off)
                    == target,
            );
        }
        if let Some(address) = self.bindings.at(self.built, b) {
            return Some(address == target);
        }
        // Section relocations also encode a Pascal table's negative lower-bound bias.
        if sym.kind == sym::STT_SECTION
            && (addend as i32) < 0
            && let Some(address) = self.bindings.at(self.built, loc)
            && self.built.aliases(loc).any(|s| s.kind == sym::STT_OBJECT)
        {
            if self
                .built
                .aliases(loc)
                .any(|s| self.bindings.bounded(&s.name))
            {
                return None;
            }
            return Some(address.wrapping_add(addend) == target);
        }
        (r.r_type == R_386_32
            && self
                .native
                .location(target)
                .is_some_and(|n| equal_literal(self.built, b, self.native, n, ins)))
        .then_some(true)
    }

    fn compare(&self, decoder: &Decoder) -> Result<Outcome> {
        if self.b.size != self.n.size {
            return Ok(Outcome::issue(
                Status::Different,
                format!("size {} vs native {}", self.b.size, self.n.size),
            ));
        }
        let b = self.b.location.unwrap();
        let n = self.n.location.unwrap();
        if self.native.has_fixup(n, self.n.size)
            || !self.built.relocatable && self.built.has_fixup(b, self.b.size)
        {
            return Ok(Outcome::issue(
                Status::Unverified,
                "unresolved ELF loader relocation in code".into(),
            ));
        }
        let built = self
            .built
            .read(b, self.b.size)
            .context("Unmapped rebuilt function")?;
        let native = self
            .native
            .read(n, self.n.size)
            .context("Unmapped native function")?;
        let address = self.native.address(n);
        let mut adjusted = built.to_vec();
        let mut count = 0;
        let mut decoded = None;
        let mut unresolved = None;
        if self.built.relocatable {
            if self
                .built
                .relocations
                .range((b.0, b.1.saturating_sub(3))..b)
                .next()
                .is_some()
            {
                return Ok(Outcome::issue(
                    Status::Unverified,
                    "relocation crosses function start".into(),
                ));
            }
            let mut previous_end = 0;
            for (loc, r) in self.built.relocations.range(b..(b.0, b.1 + self.b.size)) {
                let off = (loc.1 - b.1) as usize;
                if off < previous_end {
                    return Ok(Outcome::issue(
                        Status::Unverified,
                        format!("+0x{off:x} overlapping relocations"),
                    ));
                }
                if !matches!(r.r_type, R_386_32 | R_386_PC32 | R_386_PLT32) || off + 4 > built.len()
                {
                    return Ok(Outcome::issue(
                        Status::Unverified,
                        format!(
                            "+0x{off:x} unsupported or truncated relocation {}",
                            r.r_type
                        ),
                    ));
                }
                previous_end = off + 4;
                let mut addend = r.r_addend.map_or_else(|| word(&built[off..]), |a| a as u32);
                let mut target = word(&native[off..]);
                if matches!(r.r_type, R_386_PC32 | R_386_PLT32) {
                    addend = addend.wrapping_add(4);
                    target = target.wrapping_add(address).wrapping_add(off as u32 + 4);
                }
                let mut evidence = self.rel_target(r, addend, target, None);
                if evidence.is_none() && r.r_type == R_386_32 {
                    // The operand identifies literals, indexed tables and imported callbacks.
                    if decoded.is_none() {
                        decoded = Some(decoder.decode_prefix(0, built)?);
                    }
                    let instruction = decoded.as_ref().and_then(|stream| {
                        let i = stream
                            .partition_point(|i| i.address <= off as u32)
                            .checked_sub(1)?;
                        let ins = &stream[i];
                        let field = off as u32 - ins.address;
                        (ins.end() >= off as u32 + 4
                            && (ins.disp_size == 4 && field == u32::from(ins.disp_offset)
                                || address_immediate(ins) && field == u32::from(ins.imm_offset)))
                        .then_some((ins, field))
                    });
                    if let Some(instruction) = instruction {
                        evidence = self.rel_target(r, addend, target, Some(instruction));
                        if evidence.is_none()
                            && case_table::matches(
                                self,
                                r,
                                addend,
                                target,
                                instruction,
                                decoded.as_ref().unwrap(),
                            )
                        {
                            evidence = Some(true);
                        }
                    }
                }
                if evidence != Some(true) {
                    let s = &self.built.symbols[r.r_sym];
                    let name = if s.name.is_empty() {
                        s.location.map_or_else(
                            || "unnamed ELF symbol".into(),
                            |loc| {
                                self.built
                                    .aliases(loc)
                                    .find(|s| s.kind == sym::STT_OBJECT && !s.name.is_empty())
                                    .map_or_else(
                                        || self.built.section(loc).0.to_owned(),
                                        |s| s.name.clone(),
                                    )
                            },
                        )
                    } else {
                        s.name.clone()
                    };
                    if evidence == Some(false) {
                        return Ok(Outcome::issue(
                            Status::Different,
                            format!(
                                "+0x{off:x} {name} + {addend:#x} differs from native target {target:#x}"
                            ),
                        ));
                    }
                    unresolved.get_or_insert_with(|| {
                        format!("+0x{off:x} unverified {name} + {addend:#x} -> {target:#x}")
                    });
                }
                adjusted[off..off + 4].copy_from_slice(&native[off..off + 4]);
                count += 1;
            }
        } else if built != native
            || self.built.address(b) != address
            || !self.built.plt_imports.is_empty()
            || !self.native.plt_imports.is_empty()
        {
            let base = self.built.address(b);
            let unchanged = built == native && base == address;
            let stream = decoder.decode_prefix(base, built)?;
            if stream.last().map(Instruction::end) != Some(base.wrapping_add(self.b.size)) {
                return Ok(Outcome::issue(
                    Status::Unverified,
                    "incomplete x86 instruction stream".into(),
                ));
            }
            for ins in stream {
                let off = (ins.address - base) as usize;
                if address_immediate(&ins) {
                    let pos = off + usize::from(ins.imm_offset);
                    let end = pos + 4;
                    let bt = word(&built[pos..end]);
                    let nt = word(&native[pos..end]);
                    match (
                        self.built.plt_imports.get(&bt),
                        self.native.plt_imports.get(&nt),
                    ) {
                        (Some(b), Some(n)) if b != n => {
                            return Ok(Outcome::issue(
                                Status::Different,
                                format!("+0x{pos:x} imported address {b} differs from native {n}"),
                            ));
                        }
                        (Some(_), Some(_)) if bt != nt => {
                            adjusted[pos..end].copy_from_slice(&native[pos..end]);
                            count += 1;
                        }
                        (Some(_), None) | (None, Some(_)) => {
                            unresolved.get_or_insert_with(|| {
                                format!("+0x{pos:x} unverified imported address {bt:#x} -> {nt:#x}")
                            });
                            adjusted[pos..end].copy_from_slice(&native[pos..end]);
                        }
                        _ => {}
                    }
                }
                let direct = (ins.jump || ins.call)
                    && matches!(ins.imm_size, 1 | 2 | 4)
                    && ins.operands.len() == 1
                    && ins
                        .operands
                        .iter()
                        .any(|op| matches!(op.op_type, X86OperandType::Imm(_)));
                let absolute = ins.disp_size == 4 && ins.operands.iter().any(|op|
                    matches!(op.op_type,X86OperandType::Mem(m) if m.base().0 == 0 && m.segment().0 == 0));
                let field = if direct {
                    ins.imm_offset
                } else if absolute {
                    ins.disp_offset
                } else {
                    continue;
                };
                let pos = off + field as usize;
                let width = if direct { usize::from(ins.imm_size) } else { 4 };
                let end = pos + width;
                if end > off + ins.bytes.len() {
                    return Ok(Outcome::issue(
                        Status::Unverified,
                        format!("+0x{pos:x} invalid operand width"),
                    ));
                }
                let operand = |code: &[u8]| match width {
                    1 => code[pos] as i8 as u32,
                    2 => i16::from_le_bytes(code[pos..end].try_into().unwrap()) as u32,
                    _ => word(&code[pos..]),
                };
                let mut bt = operand(built);
                let mut nt = operand(native);
                if direct {
                    bt = bt.wrapping_add(ins.end());
                    nt = nt.wrapping_add(address.wrapping_add(ins.end() - base));
                    if width == 2 {
                        bt &= 0xffff;
                        nt &= 0xffff;
                    }
                    if bt >= base
                        && bt - base < self.b.size
                        && nt == address.wrapping_add(bt - base)
                    {
                        continue;
                    }
                }
                if unchanged
                    && !(direct
                        && (self.built.plt_imports.contains_key(&bt)
                            || self.native.plt_imports.contains_key(&nt)))
                {
                    continue;
                }
                if !direct && bt == nt && (base == address || self.built.location(bt).is_none()) {
                    continue;
                }
                let evidence = self.built.location(bt).and_then(|b| {
                    if direct && let Some(import) = self.built.plt_imports.get(&bt) {
                        return self
                            .native
                            .plt_imports
                            .get(&nt)
                            .map(|native| import == native);
                    }
                    if let Some(address) = self.bindings.at(self.built, b) {
                        return Some(address == nt);
                    }
                    (!direct
                        && !self.built.aliases(b).any(|s| {
                            self.bindings
                                .aliases
                                .contains_key(&s.name.to_ascii_uppercase())
                        })
                        && self.native.location(nt).is_some_and(|n| {
                            equal_literal(
                                self.built,
                                b,
                                self.native,
                                n,
                                Some((&ins, u32::from(field))),
                            )
                        }))
                    .then_some(true)
                });
                if evidence == Some(false) {
                    return Ok(Outcome::issue(
                        Status::Different,
                        format!("+0x{pos:x} target {bt:#x} differs from native {nt:#x}"),
                    ));
                }
                if evidence.is_none() {
                    unresolved.get_or_insert_with(|| {
                        format!("+0x{pos:x} unverified target {bt:#x} -> {nt:#x}")
                    });
                }
                if built[pos..end] != native[pos..end] {
                    adjusted[pos..end].copy_from_slice(&native[pos..end]);
                    count += 1;
                }
            }
        }
        if let Some(off) = adjusted.iter().zip(native).position(|(b, n)| b != n) {
            return Ok(Outcome::issue(
                Status::Different,
                format!(
                    "+0x{off:x} byte {:02x} vs native {:02x}",
                    adjusted[off], native[off]
                ),
            ));
        }
        if let Some(detail) = unresolved {
            return Ok(Outcome::issue(Status::Unverified, detail));
        }
        Ok(Outcome {
            status: if count > 0 {
                Status::Relocated
            } else {
                Status::Raw
            },
            verified_references: count,
            detail: None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Raw,
    Relocated,
    Different,
    Unverified,
    Unpaired,
    Ambiguous,
}

#[derive(Serialize)]
struct Outcome {
    status: Status,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<String>,
    #[serde(skip_serializing_if = "is_zero")]
    verified_references: usize,
}
fn is_zero(n: &usize) -> bool {
    *n == 0
}

impl Outcome {
    fn issue(status: Status, detail: String) -> Self {
        Self {
            status,
            detail: Some(detail),
            verified_references: 0,
        }
    }
}

#[derive(Default, Serialize)]
struct Totals {
    #[serde(skip_serializing_if = "Option::is_none")]
    source_pairs: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    source_pair_bytes: Option<usize>,
    routines: usize,
    native_bytes: usize,
    paired: usize,
    paired_bytes: usize,
    raw: usize,
    raw_bytes: usize,
    relocated: usize,
    relocated_bytes: usize,
    different: usize,
    unverified: usize,
    unpaired: usize,
    ambiguous: usize,
    verified_references: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    rename_suggestions: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    caller_rename_suggestions: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rename_suggestion_bytes: Option<usize>,
}

impl Totals {
    fn add(&mut self, row: &Row) {
        let size = row.native_bytes as usize;
        self.routines += 1;
        self.native_bytes += size;
        match row.outcome.status {
            Status::Raw => {
                self.raw += 1;
                self.raw_bytes += size;
            }
            Status::Relocated => {
                self.relocated += 1;
                self.relocated_bytes += size;
            }
            Status::Unverified => {
                self.unverified += 1;
            }
            Status::Different => {
                self.different += 1;
            }
            Status::Unpaired => {
                self.unpaired += 1;
                return;
            }
            Status::Ambiguous => {
                self.ambiguous += 1;
                return;
            }
        }
        self.paired += 1;
        self.paired_bytes += size;
        self.verified_references += row.outcome.verified_references;
    }
}

#[derive(Serialize)]
struct Rebuilt<'a> {
    file: &'a Path,
    symbol: &'a str,
    bytes: u32,
}

#[derive(Serialize)]
struct Row<'a> {
    native: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    source: Option<&'a source::Pair>,
    address: u32,
    native_bytes: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    rebuilt: Option<Rebuilt<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rename_suggestion: Option<&'a discovery::Suggestion<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    caller_rename_suggestion: Option<&'a discovery::CallerSuggestion<'a>>,
    #[serde(flatten)]
    outcome: Outcome,
}

fn unit(name: &str) -> &str {
    if name.eq_ignore_ascii_case("main") || name.eq_ignore_ascii_case("pascalmain") {
        return "ENGINE";
    }
    let name = ["P$", "WRPR_$", "INIT$_$", "FINALIZE$_$"]
        .into_iter()
        .find_map(|prefix| name.strip_prefix(prefix))
        .unwrap_or(name);
    name.split('$').next().unwrap_or(name).trim_end_matches('_')
}

fn project_units(root: &Path, settings: &Settings) -> Result<BTreeSet<String>> {
    #[derive(Deserialize)]
    struct Ownership {
        unit_categories: BTreeMap<String, String>,
    }

    let mut units = BTreeSet::new();
    if let Some(path) = &settings.unit_ownership {
        let path = root.join(path);
        let ownership: Ownership = serde_json::from_slice(&fs::read(&path)?)
            .with_context(|| format!("Read unit categories from {}", path.display()))?;
        for (name, category) in ownership.unit_categories {
            if matches!(category.as_str(), "game_engine" | "unresolved") {
                units.insert(name.to_ascii_uppercase());
            }
        }
    }
    units.extend(units_in_dirs(root, &settings.platform_unit_dirs)?);
    Ok(units)
}

fn units_in_dirs(root: &Path, dirs: &[PathBuf]) -> Result<BTreeSet<String>> {
    let mut units = BTreeSet::new();
    for dir in dirs {
        for path in pasmatch::project::pascal_paths(&root.join(dir))? {
            if let Some(name) = path.file_stem().and_then(|s| s.to_str()) {
                units.insert(name.to_ascii_uppercase());
            }
        }
    }
    Ok(units)
}

pub struct Options<'a> {
    pub objects: Option<&'a Path>,
    pub native: Option<&'a Path>,
    pub aliases: &'a [PathBuf],
    pub selectors: &'a [String],
    pub details: bool,
    pub source_pairs: bool,
    pub source_anchors: Option<&'a Path>,
}

pub fn command(root: &Path, options: Options<'_>) -> Result<i32> {
    let Options {
        objects,
        native: original,
        aliases: extra_aliases,
        selectors,
        details,
        source_pairs,
        source_anchors,
    } = options;
    let config: Config = toml::from_str(&fs::read_to_string(root.join("project.toml"))?)?;
    let native_path = original
        .or(config.fpc.native.as_deref())
        .context("Set fpc.native or use --native")?;
    let object_path = objects.or(config.fpc.objects.as_deref());
    let native = Image::open(&root.join(native_path))?;
    ensure!(
        !native.relocatable && !native.functions.is_empty(),
        "Native ELF needs linked, sized function symbols"
    );
    let inventory = if source_pairs {
        let dir = root.join(
            config
                .project
                .source
                .as_ref()
                .context("Set project.source to the Pascal source directory")?,
        );
        let program = config.project.program.as_ref().map(|p| dir.join(p));
        Some(source::pair(
            root,
            &dir,
            program.as_deref(),
            &config.fpc.defines,
            &native,
            source_anchors.map(|p| root.join(p)).as_deref(),
            &root
                .join(
                    config
                        .project
                        .cache
                        .as_deref()
                        .unwrap_or(Path::new(".local")),
                )
                .join("fpc"),
        )?)
    } else {
        None
    };
    let files = match object_path {
        Some(path) if objects.is_some() || !source_pairs || root.join(path).exists() => {
            object_paths(&root.join(path), source_pairs && objects.is_none())?
        }
        _ if source_pairs => Vec::new(),
        _ => bail!("Set fpc.objects or use --objects"),
    };
    let built: Vec<_> = files
        .iter()
        .map(|path| Image::open(path))
        .collect::<Result<_>>()?;
    if let [image] = built.as_slice() {
        ensure!(
            image.relocatable || !image.functions.is_empty(),
            "Rebuilt ELF {} has no named, sized function symbols. Supply an unstripped link or its unit objects.",
            files[0].display()
        );
    }
    let display_files: Vec<_> = files
        .iter()
        .map(|p| p.strip_prefix(root).unwrap_or(p))
        .collect();
    let paths: Vec<_> = config
        .fpc
        .aliases
        .iter()
        .chain(extra_aliases)
        .map(|p| root.join(p))
        .collect();
    let linked = if objects.is_none() && built.iter().any(|image| image.relocatable) {
        config
            .fpc
            .linked
            .as_ref()
            .map(|path| root.join(path))
            .filter(|path| path.is_file())
            .map(|path| -> Result<Image> {
                let image = Image::open(&path)?;
                if let Some(path) = &config.fpc.linked_symbols {
                    let path = root.join(path);
                    if path.is_file() {
                        let symbols = Image::open(&path)?;
                        if image.same_allocated_image(&symbols) {
                            return Ok(symbols);
                        }
                    }
                }
                Ok(image)
            })
            .transpose()?
    } else {
        None
    };
    let mut bindings = Bindings::new(
        &native,
        read_aliases(&paths)?,
        &built,
        linked.as_ref().filter(|image| image.executable),
    )?;
    let mut candidates = discovery::NamedPairs::new();
    let mut disputed = BTreeSet::new();
    let mut rebuilt_only = Vec::new();
    for (index, image) in built.iter().enumerate() {
        for (&loc, &primary) in &image.functions {
            let targets: BTreeSet<_> = image
                .aliases(loc)
                .filter(|s| s.kind == sym::STT_FUNC || s.kind == sym::STT_NOTYPE)
                .filter_map(|s| bindings.named(&s.name))
                .filter(|n| native.functions.contains_key(n))
                .collect();
            if targets.len() > 1 {
                disputed.extend(targets.iter().copied());
            }
            if targets.is_empty() {
                let s = &image.symbols[primary];
                rebuilt_only.push(Rebuilt {
                    file: display_files[index],
                    symbol: &s.name,
                    bytes: s.size,
                });
            }
            for n in targets {
                candidates.entry(n).or_default().insert((index, loc));
            }
        }
    }
    let decoder = Decoder::new()?;
    graph::discover(&mut bindings, &built, &candidates, &decoder)?;
    // ET_REL inputs preserve every reference needed for name discovery.
    let suggestions =
        if selectors.is_empty() && !built.is_empty() && built.iter().all(|i| i.relocatable) {
            Some(discovery::discover(
                &native,
                &built,
                &display_files,
                &candidates,
                &bindings,
                &decoder,
            )?)
        } else {
            None
        };
    let selectors: Vec<_> = selectors.iter().map(|s| s.to_ascii_uppercase()).collect();
    let mut used = vec![false; selectors.len()];
    let mut rows = Vec::new();
    let mut total = Totals::default();
    let mut units = BTreeMap::<&str, Totals>::new();
    let mut project_total = Totals::default();
    let mut game_total = Totals::default();
    let (project_units, game_units) = if selectors.is_empty() {
        (
            project_units(root, &config.fpc)?,
            units_in_dirs(root, &config.fpc.game_unit_dirs)?,
        )
    } else {
        (BTreeSet::new(), BTreeSet::new())
    };
    for (&loc, &primary) in &native.functions {
        let n = &native.symbols[primary];
        let address = native.address(loc);
        let owner = unit(&n.name);
        let source = inventory.as_ref().and_then(|s| s.pairs.get(&loc));
        let mut selected = selectors.is_empty();
        for (key, used) in selectors.iter().zip(&mut used) {
            if hex_address(key) == Some(address)
                || owner.eq_ignore_ascii_case(key)
                || native
                    .aliases(loc)
                    .any(|s| s.name.eq_ignore_ascii_case(key))
                || bindings
                    .aliases
                    .get(key)
                    .copied()
                    .flatten()
                    .is_some_and(|alias| alias.location == loc)
                || source.is_some_and(|s| s.routine.eq_ignore_ascii_case(key))
            {
                selected = true;
                *used = true;
            }
        }
        if !selected {
            continue;
        }
        let mut rebuilt = None;
        let outcome = match candidates.get(&loc) {
            None => Outcome {
                status: Status::Unpaired,
                detail: None,
                verified_references: 0,
            },
            Some(set) if set.len() > 1 || disputed.contains(&loc) => Outcome {
                status: Status::Ambiguous,
                detail: Some("conflicting function identities".into()),
                verified_references: 0,
            },
            Some(set) => {
                let &(i, b_loc) = set.first().unwrap();
                let image = &built[i];
                let b = &image.symbols[image.functions[&b_loc]];
                rebuilt = Some(Rebuilt {
                    file: display_files[i],
                    symbol: &b.name,
                    bytes: b.size,
                });
                Pair {
                    built: image,
                    b,
                    native: &native,
                    n,
                    bindings: &bindings,
                }
                .compare(&decoder)?
            }
        };
        let row = Row {
            source,
            native: &n.name,
            address,
            native_bytes: n.size,
            rebuilt,
            rename_suggestion: suggestions.as_ref().and_then(|s| s.bodies.get(&loc)),
            caller_rename_suggestion: suggestions.as_ref().and_then(|s| s.calls.get(&loc)),
            outcome,
        };
        if details || !selectors.is_empty() {
            println!(
                "{address:08x} {:?} {} bytes  {}  {}",
                row.outcome.status,
                n.size,
                n.name,
                row.outcome.detail.as_deref().unwrap_or("")
            );
            if let Some(suggestion) = row.rename_suggestion {
                println!("  Suggested rebuild symbol {}", suggestion.rebuilt.symbol);
            }
            if let Some(s) = row.caller_rename_suggestion {
                println!(
                    "  {} distinct named callers suggest {}",
                    s.named_witness_count, s.rebuilt.symbol
                );
            }
            if let Some(source) = source {
                println!(
                    "  {}:{} {} ({})",
                    source.file, source.line, source.routine, source.basis
                );
            }
        }
        let unit_name = owner.to_ascii_uppercase();
        let project_row = project_units
            .contains(&unit_name)
            .then_some(&mut project_total);
        for tally in [
            Some(&mut total),
            Some(units.entry(owner).or_default()),
            project_row,
            game_units.contains(&unit_name).then_some(&mut game_total),
        ]
        .into_iter()
        .flatten()
        {
            tally.add(&row);
            if suggestions.is_some() {
                *tally.caller_rename_suggestions.get_or_insert(0) +=
                    usize::from(row.caller_rename_suggestion.is_some());
                let count = usize::from(row.rename_suggestion.is_some());
                *tally.rename_suggestions.get_or_insert(0) += count;
                *tally.rename_suggestion_bytes.get_or_insert(0) += count * n.size as usize;
            }
            if source_pairs {
                *tally.source_pairs.get_or_insert(0) += usize::from(source.is_some());
                *tally.source_pair_bytes.get_or_insert(0) +=
                    if source.is_some() { n.size as usize } else { 0 };
            }
        }
        rows.push(row);
    }
    if let Some(i) = used.iter().position(|used| !used) {
        bail!(
            "No sized native function, address or unit matching {}",
            selectors[i]
        )
    }
    println!(
        "Native ELF: {} named function bodies, {} bytes. Paired: {} bodies, {} bytes. Unpaired: {}. Ambiguous: {}.",
        number(total.routines),
        number(total.native_bytes),
        number(total.paired),
        number(total.paired_bytes),
        number(total.unpaired),
        number(total.ambiguous)
    );
    println!(
        "Raw exact: {} ({} bytes). Relocation-verified exact: {} ({} bytes, {} references). Different: {}. Unverified: {}.",
        number(total.raw),
        number(total.raw_bytes),
        number(total.relocated),
        number(total.relocated_bytes),
        number(total.verified_references),
        number(total.different),
        number(total.unverified)
    );
    if selectors.is_empty() {
        let verified = total.raw + total.relocated;
        println!(
            "Whole ELF function match: {} of {} native routines ({}).",
            number(verified),
            number(total.routines),
            percent(verified, total.routines),
        );
    }
    if let Some(count) = total.rename_suggestions {
        println!(
            "Suggested renames: {} unpaired native bodies, {} bytes with unique verified object matches.",
            number(count),
            number(total.rename_suggestion_bytes.unwrap_or_default())
        );
    }
    if !project_units.is_empty() {
        let verified = project_total.raw + project_total.relocated;
        let verified_bytes = project_total.raw_bytes + project_total.relocated_bytes;
        println!(
            "Project units: {} of {} routines paired. {} complete routines verified ({}), {} of {} paired bytes ({}). Total project code: {} bytes.",
            number(project_total.paired),
            number(project_total.routines),
            number(verified),
            percent(verified, project_total.routines),
            number(verified_bytes),
            number(project_total.paired_bytes),
            percent(verified_bytes, project_total.paired_bytes),
            number(project_total.native_bytes),
        );
    }
    if !game_units.is_empty() {
        let verified = game_total.raw_bytes + game_total.relocated_bytes;
        println!(
            "Game code: {} of {} native bytes verified ({}) in {} complete routines.",
            number(verified),
            number(game_total.native_bytes),
            percent(verified, game_total.native_bytes),
            number(game_total.raw + game_total.relocated),
        );
    }
    if let Some(count) = total.caller_rename_suggestions {
        println!(
            "Caller-supported renames: {} unpaired native bodies with at least two named witnesses.",
            number(count)
        );
    }
    if let Some(inventory) = &inventory {
        println!(
            "Source identities: {} native routines, {} native bytes. Parsed {} Pascal definitions in the project.",
            number(total.source_pairs.unwrap_or_default()),
            number(total.source_pair_bytes.unwrap_or_default()),
            number(inventory.definitions)
        );
    }
    if selectors.is_empty() {
        let cache = config
            .project
            .cache
            .as_deref()
            .unwrap_or(Path::new(".local"));
        let path = root.join(cache).join("fpc/report.json");
        let temp = path.with_extension(format!("{}.tmp", std::process::id()));
        fs::create_dir_all(path.parent().unwrap())?;
        let mut report = serde_json::json!({"native":native_path,"objects":object_path.filter(|_| !files.is_empty()),"total":total,
            "units":units,"functions":rows,"rebuilt_only":rebuilt_only});
        if !project_units.is_empty() {
            report["project_units"] = serde_json::to_value(&project_total)?;
        }
        if !game_units.is_empty() {
            report["game_units"] = serde_json::to_value(&game_total)?;
        }
        if let Some(inventory) = &inventory {
            report["source_definitions"] = serde_json::json!(inventory.definitions);
            report["unpaired_source"] = serde_json::to_value(&inventory.unpaired)?;
        }
        fs::write(&temp, serde_json::to_vec(&report)?)?;
        fs::rename(&temp, &path)?;
        println!(
            "Rebuilt only: {} bodies. Report: {}",
            number(rebuilt_only.len()),
            path.display()
        );
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn symbol(name: &str, kind: u8, location: Option<Location>, size: u32) -> Symbol {
        Symbol {
            name: name.into(),
            kind,
            undefined: location.is_none(),
            location,
            size,
        }
    }

    #[test]
    fn pc_relative_relocations_need_the_named_target_and_the_addend() -> Result<()> {
        let decoder = Decoder::new()?;
        let mut built = Image::fixture(&[0xe8, 0xfc, 0xff, 0xff, 0xff, 0xc3], &[], 0);
        built
            .symbols
            .push(symbol("OTHER", sym::STT_NOTYPE, None, 0));
        built.relocations.insert(
            (1, 1),
            Reloc {
                r_offset: 1,
                r_sym: 0,
                r_type: R_386_PC32,
                r_addend: None,
            },
        );
        let mut native = Image::fixture(&[0xe8, 0x0b, 0, 0, 0, 0xc3], &[], 0x1000);
        let b = symbol("F", sym::STT_FUNC, Some((1, 0)), 6);
        let compare = |built: &Image, native: &Image| -> Result<Status> {
            let bindings = Bindings::new(native, BTreeMap::new(), &[], None)?;
            Ok(Pair {
                built,
                b: &b,
                native,
                n: &b,
                bindings: &bindings,
            }
            .compare(&decoder)?
            .status)
        };
        assert_eq!(compare(&built, &native)?, Status::Unverified); // unresolved
        let changed = Image::fixture(&[0xe8, 0x0b, 0, 0, 0, 0x90], &[], 0x1000);
        assert_eq!(compare(&built, &changed)?, Status::Different);
        native.names.insert("OTHER".into(), Some((1, 16)));
        assert_eq!(compare(&built, &native)?, Status::Relocated);
        native.names.insert("OTHER".into(), Some((1, 17)));
        assert_eq!(compare(&built, &native)?, Status::Different);
        built.relocations.get_mut(&(1, 1)).unwrap().r_addend = Some(-5);
        assert_eq!(compare(&built, &native)?, Status::Relocated);
        built.relocations.get_mut(&(1, 1)).unwrap().r_type = 7;
        assert_eq!(compare(&built, &native)?, Status::Unverified);
        Ok(())
    }

    #[test]
    fn calls_to_plt_stubs_require_the_exact_import_name() -> Result<()> {
        let decoder = Decoder::new()?;
        let mut object = Image::fixture(&[0xe8, 0xfc, 0xff, 0xff, 0xff], &[], 0);
        object
            .symbols
            .push(symbol("Draw", sym::STT_NOTYPE, None, 0));
        object.relocations.insert(
            (1, 1),
            Reloc {
                r_offset: 1,
                r_sym: 0,
                r_type: R_386_PLT32,
                r_addend: None,
            },
        );
        let code = [0xe8, 0, 0, 0, 0, 0xc3];
        let mut linked = Image::fixture(&code, &[], 0x1000);
        linked.plt_imports.insert(0x1005, "Draw".into());
        let mut native = Image::fixture(&code, &[], 0x1000);
        let f = symbol("Caller", sym::STT_FUNC, Some((1, 0)), 5);
        for (import, object_status, linked_status) in [
            ("Draw", Status::Relocated, Status::Raw),
            ("draw", Status::Different, Status::Different),
            ("Draw@LIB_1", Status::Unverified, Status::Different),
        ] {
            native.plt_imports.insert(0x1005, import.into());
            let bindings = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            for (built, expected) in [(&object, object_status), (&linked, linked_status)] {
                let outcome = Pair {
                    built,
                    b: &f,
                    native: &native,
                    n: &f,
                    bindings: &bindings,
                }
                .compare(&decoder)?;
                assert_eq!(outcome.status, expected);
            }
        }
        Ok(())
    }

    #[test]
    fn linked_caller_supplies_version_for_an_unversioned_object_import() -> Result<()> {
        let decoder = Decoder::new()?;
        let mut object = Image::fixture(&[0xe8, 0xfc, 0xff, 0xff, 0xff, 0xc3], &[], 0);
        object
            .symbols
            .push(symbol("Draw", sym::STT_NOTYPE, None, 0));
        object.relocations.insert(
            (1, 1),
            Reloc {
                r_offset: 1,
                r_sym: 0,
                r_type: R_386_PC32,
                r_addend: None,
            },
        );
        let f = symbol("Caller", sym::STT_FUNC, Some((1, 0)), 6);
        let mut native = Image::fixture(&[0xe8, 0, 0, 0, 0, 0xc3], &[], 0x1000);
        native.plt_imports.insert(0x1005, "Draw@LIB_2".into());
        for (last, selected, expected) in [
            (0xc3, "Draw@LIB_2", Status::Relocated),
            (0xc3, "Draw@LIB_1", Status::Different),
            (0xc3, "Other@LIB_2", Status::Unverified),
            (0x90, "Draw@LIB_2", Status::Unverified),
        ] {
            let mut linked = Image::fixture(&[0xe8, 0x20, 0, 0, 0, last], &[], 0x2000);
            linked.fixture_symbol("Caller", sym::STT_FUNC, (1, 0), 6);
            linked.plt_imports.insert(0x2025, selected.into());
            let mut bindings = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            bindings.linked = Some(&linked);
            let pair = Pair {
                built: &object,
                b: &f,
                native: &native,
                n: &f,
                bindings: &bindings,
            };
            assert_eq!(pair.compare(&decoder)?.status, expected);
        }
        Ok(())
    }

    #[test]
    fn absolute_callbacks_bind_only_to_the_named_plt_entry() -> Result<()> {
        let decoder = Decoder::new()?;
        let check = |built: &Image, native: &Image| -> Result<Status> {
            let size = built.section((1, 0)).1;
            let f = symbol("Callback", sym::STT_FUNC, Some((1, 0)), size);
            let bindings = Bindings::new(native, BTreeMap::new(), &[], None)?;
            Ok(Pair {
                built,
                b: &f,
                native,
                n: &f,
                bindings: &bindings,
            }
            .compare(&decoder)?
            .status)
        };
        for (opcode, target, import, addend, status) in [
            (0xb8, 0x2100_u32, "Draw", 0, Status::Relocated), // mov eax, imm32
            (0x68, 0x2100, "Draw", 0, Status::Relocated),     // push imm32
            (0xb8, 0x2100, "draw", 0, Status::Different),
            (0xb8, 0x2100, "Draw@LIB_1", 0, Status::Unverified),
            (0xb8, 0x2101, "Draw", 1, Status::Unverified),
            (0xb8, 0x2101, "Draw", 0, Status::Unverified),
            (0xa1, 0x2100, "Draw", 0, Status::Unverified), // mov eax, [imm32]
        ] {
            let mut object = Image::fixture(&[opcode, addend, 0, 0, 0], &[], 0);
            object
                .symbols
                .push(symbol("Draw", sym::STT_NOTYPE, None, 0));
            object.relocations.insert(
                (1, 1),
                Reloc {
                    r_offset: 1,
                    r_sym: 0,
                    r_type: R_386_32,
                    r_addend: None,
                },
            );
            let mut bytes = [opcode, 0, 0, 0, 0];
            bytes[1..].copy_from_slice(&target.to_le_bytes());
            let mut native = Image::fixture(&bytes, &[], 0x1000);
            native.plt_imports.insert(0x2100, import.into());
            assert_eq!(
                check(&object, &native)?,
                status,
                "{opcode:x} {import} {target:x} {addend}"
            );
        }
        let mut linked = Image::fixture(&[0x68, 0x00, 0x20, 0, 0], &[], 0x1000);
        linked.plt_imports.insert(0x2000, "Draw@LIB_1".into());
        for (addr, import, status) in [
            (0x2000_u32, Some("Draw@LIB_1"), Status::Raw),
            (0x2100, Some("Draw@LIB_1"), Status::Relocated),
            (0x2000, Some("Draw@LIB_2"), Status::Different),
            (0x2000, None, Status::Unverified),
        ] {
            let mut bytes = [0x68, 0, 0, 0, 0];
            bytes[1..].copy_from_slice(&addr.to_le_bytes());
            let mut native = Image::fixture(&bytes, &[], 0x1000);
            if let Some(import) = import {
                native.plt_imports.insert(addr, import.into());
            }
            assert_eq!(check(&linked, &native)?, status);
        }
        Ok(())
    }

    #[test]
    fn identical_linked_calls_at_different_addresses_require_the_same_destination() -> Result<()> {
        let decoder = Decoder::new()?;
        let bytes = [0xe8, 1, 0, 0, 0, 0xc3, 0xc3, 0xc3];
        let mut built = Image::fixture(&bytes, &[], 0x2000);
        let mut native = Image::fixture(&bytes, &[], 0x4000);
        let caller = symbol("caller", sym::STT_FUNC, Some((1, 0)), 6);
        built
            .symbols
            .push(symbol("Foo", sym::STT_FUNC, Some((1, 6)), 1));
        built.at.insert((1, 6), vec![0]);
        native.names.insert("foo".into(), Some((1, 6)));
        for (target, status) in [
            (None, Status::Unverified),
            (Some((1, 7)), Status::Different),
            (Some((1, 6)), Status::Raw),
        ] {
            if let Some(target) = target {
                native.names.insert("Foo".into(), Some(target));
            }
            let bindings = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            let outcome = Pair {
                built: &built,
                b: &caller,
                native: &native,
                n: &caller,
                bindings: &bindings,
            }
            .compare(&decoder)?;
            assert_eq!(outcome.status, status);
        }
        Ok(())
    }

    #[test]
    fn reviewed_c_string_initializer_requires_the_companion_and_complete_literal() -> Result<()> {
        const TABLE: &str = "TC_$U_$$_TABLE";
        const TEXT: &str = "_$U$_Ld1";
        let mut input = Image::fixture(&[], &[0; 4], 0);
        input.fixture_storage(&format!(".data.n_{TABLE}"), false);
        input.fixture_symbol(TABLE, sym::STT_OBJECT, (2, 0), 4);
        let section = input.fixture_data_section(&format!(".data.n_{TEXT}"), 0, b"tag\0");
        let target = input.fixture_symbol(TEXT, sym::STT_OBJECT, (section, 0), 0);
        input.relocations.insert(
            (2, 0),
            Reloc {
                r_type: R_386_32,
                r_sym: target,
                ..Default::default()
            },
        );
        let make = |base: u32, duplicate: bool, wrong: bool| {
            let mut bytes = [0; 32];
            bytes[8..12].copy_from_slice(b"tag\0");
            if duplicate {
                bytes[4..8].copy_from_slice(b"tag\0");
            }
            bytes[24..28].copy_from_slice(&(base + 0x1008 + u32::from(wrong)).to_le_bytes());
            let mut image = Image::fixture(&[], &bytes, base);
            image.fixture_storage(".data", false);
            image.fixture_symbol("LEFT", sym::STT_OBJECT, (2, 0), 4);
            image.fixture_symbol("RIGHT", sym::STT_OBJECT, (2, 16), 4);
            image.fixture_symbol(TEXT, sym::STT_OBJECT, (2, 8), 0);
            image.fixture_symbol(TABLE, sym::STT_OBJECT, (2, 24), 4);
            image
        };
        for change in ["", "missing companion", "duplicate", "wrong linked pointer"] {
            let native = make(0x9000, change == "duplicate", false);
            let linked = make(
                0x1000,
                change == "duplicate",
                change == "wrong linked pointer",
            );
            let bindings = Bindings::new(
                &native,
                BTreeMap::from([(TABLE.into(), "0xa018".into())]),
                std::slice::from_ref(&input),
                (change != "missing companion").then_some(&linked),
            )?;
            assert_eq!(
                bindings.named(TABLE),
                matches!(change, "" | "duplicate").then_some((2, 24)),
                "{change}"
            );
        }
        Ok(())
    }

    #[test]
    fn reviewed_roots_preserve_mutable_literal_sharing_across_all_fields_and_roots() -> Result<()> {
        const FIRST: &str = "TC_$U_$$_FIRST";
        const SECOND: &str = "TC_$U_$$_SECOND";
        const TEXT: [&str; 2] = ["_$U$_Ld1", "_$U$_Ld2"];
        for change in [
            "",
            "distinct become shared",
            "shared become distinct",
            "conflicting root",
            "changed bytes",
            "interior boundary",
            "changed binding",
        ] {
            let mut input = Image::fixture(&[], &[0; 8], 0);
            input.fixture_storage(&format!(".data.n_{FIRST}"), false);
            input.fixture_symbol(FIRST, sym::STT_OBJECT, (2, 0), 8);
            let second = input.fixture_data_section(&format!(".data.n_{SECOND}"), 0, &[0; 4]);
            input.fixture_symbol(SECOND, sym::STT_OBJECT, (second, 0), 4);
            let mut symbols = Vec::new();
            for name in TEXT {
                let sec = input.fixture_data_section(&format!(".data.n_{name}"), 0, b"tag\0");
                symbols.push(input.fixture_symbol(name, sym::STT_OBJECT, (sec, 0), 0));
            }
            for (loc, sym) in [
                ((2, 0), symbols[0]),
                (
                    (2, 4),
                    symbols[usize::from(change != "shared become distinct")],
                ),
                ((second, 0), symbols[0]),
            ] {
                input.relocations.insert(
                    loc,
                    Reloc {
                        r_type: R_386_32,
                        r_sym: sym,
                        ..Default::default()
                    },
                );
            }
            let make = |base: u32, original: bool| {
                let mut bytes = [0; 40];
                bytes[8..12].copy_from_slice(b"tag\0");
                bytes[12..16].copy_from_slice(b"tag\0");
                let other = if original && change == "distinct become shared"
                    || !original && change == "shared become distinct"
                {
                    8
                } else {
                    12
                };
                for (off, target) in [
                    (24, 8),
                    (28, other),
                    (
                        32,
                        if original && change == "conflicting root" {
                            12
                        } else {
                            8
                        },
                    ),
                ] {
                    bytes[off..off + 4].copy_from_slice(&(base + 0x1000 + target).to_le_bytes());
                }
                if original && change == "changed bytes" {
                    bytes[8] = b'X';
                }
                let mut image = Image::fixture(&[], &bytes, base);
                image.fixture_storage(".data", false);
                image.fixture_symbol(FIRST, sym::STT_OBJECT, (2, 24), 8);
                image.fixture_symbol(SECOND, sym::STT_OBJECT, (2, 32), 4);
                for (i, name) in TEXT.into_iter().enumerate() {
                    image.fixture_symbol(name, sym::STT_OBJECT, (2, 8 + i as u32 * 4), 0);
                }
                if original && change == "interior boundary" {
                    image.fixture_symbol("OTHER", sym::STT_OBJECT, (2, 10), 0);
                }
                image
            };
            let native = make(0x9000, true);
            let linked = make(0x1000, false);
            let bindings = Bindings::new(
                &native,
                BTreeMap::from([
                    (
                        FIRST.into(),
                        if change == "changed binding" {
                            "0xa019"
                        } else {
                            "0xa018"
                        }
                        .into(),
                    ),
                    (SECOND.into(), "0xa020".into()),
                ]),
                &[input],
                Some(&linked),
            )?;
            assert_eq!(
                bindings.named(FIRST),
                matches!(change, "" | "conflicting root").then_some((2, 24)),
                "{change}"
            );
            if change == "conflicting root" {
                assert_eq!(bindings.named(SECOND), None);
            } else if matches!(
                change,
                "" | "distinct become shared" | "shared become distinct" | "changed binding"
            ) {
                assert_eq!(bindings.named(SECOND), Some((2, 32)), "{change}");
            }
        }
        Ok(())
    }

    #[test]
    fn reviewed_string_binding_checks_every_definition_and_native_relocation() -> Result<()> {
        const NAME: &str = "TC_$U_$$_TEXT";
        let record = [0, 0, 1, 0, 255, 255, 255, 255, 2, 0, 0, 0, b'O', b'K', 0];
        let object = |changed: bool, callback: bool| {
            let mut image = Image::fixture(&[0xc3], &[0; 4], 0);
            image.fixture_storage(&format!(".data.n_{NAME}"), false);
            image.fixture_symbol(NAME, sym::STT_OBJECT, (2, 0), 4);
            let mut value = record;
            if changed {
                value[13] = b'X';
            }
            let section = image.fixture_data_section(".rodata.n__$U$_Ld1", 0, &value);
            let symbol = if callback {
                image.fixture_symbol("CALLBACK", sym::STT_FUNC, (1, 0), 1)
            } else {
                image.fixture_symbol("_$U$_Ld1", sym::STT_OBJECT, (section, 12), 0)
            };
            image.relocations.insert(
                (2, 0),
                Reloc {
                    r_type: R_386_32,
                    r_sym: symbol,
                    ..Default::default()
                },
            );
            image
        };
        for change in [
            "",
            "payload",
            "header",
            "loader",
            "second input",
            "callback",
        ] {
            let mut native = Image::fixture(&[], &0x400cu32.to_le_bytes(), 0x1000);
            let mut value = record;
            if change == "payload" {
                value[13] = b'X';
            }
            if change == "header" {
                value[0] = 1;
            }
            native.fixture_data_section(".rodata", 0x4000, &value);
            if change == "loader" {
                native.relocations.insert((2, 0), Reloc::default());
            }
            let mut inputs = vec![object(false, change == "callback")];
            if change == "second input" {
                inputs.push(object(true, false));
            }
            let bindings = Bindings::new(
                &native,
                BTreeMap::from([(NAME.into(), "0x2000".into())]),
                &inputs,
                None,
            )?;
            assert_eq!(
                bindings.named(NAME),
                (change.is_empty()).then_some((2, 0)),
                "{change}"
            );
        }
        Ok(())
    }

    #[test]
    fn private_constant_binding_checks_the_whole_object_at_the_bound_address() -> Result<()> {
        let decoder = Decoder::new()?;
        let mut built = Image::fixture(&[0xa1, 0, 0, 0, 0], &[1, 2, 3, 4, 5], 0);
        built
            .symbols
            .push(symbol("CONST", sym::STT_OBJECT, Some((2, 0)), 5));
        built.at.insert((2, 0), vec![0]);
        built.names.insert("CONST".into(), Some((2, 0)));
        built.relocations.insert(
            (1, 1),
            Reloc {
                r_offset: 1,
                r_sym: 0,
                r_type: R_386_32,
                r_addend: None,
            },
        );
        let b = symbol("LOAD", sym::STT_FUNC, Some((1, 0)), 5);
        for (data, alias, status) in [
            ([1, 2, 3, 4, 5, 0], "0X2000", Status::Relocated),
            ([1, 2, 3, 4, 9, 0], "0X2000", Status::Unverified),
            ([0, 1, 2, 3, 4, 5], "0X2001", Status::Different),
        ] {
            let native = Image::fixture(&[0xa1, 0, 0x20, 0, 0], &data, 0x1000);
            let bindings = Bindings::new(
                &native,
                BTreeMap::from([("CONST".into(), alias.into())]),
                std::slice::from_ref(&built),
                None,
            )?;
            let expected = if status == Status::Unverified {
                None
            } else {
                Some(hex_address(alias).unwrap() + 4)
            };
            assert_eq!(bindings.at(&built, (2, 4)), expected);
            assert_eq!(bindings.at(&built, (2, 5)), None);
            assert_eq!(
                Pair {
                    built: &built,
                    b: &b,
                    native: &native,
                    n: &b,
                    bindings: &bindings
                }
                .compare(&decoder)?
                .status,
                status
            );
        }
        Ok(())
    }
}
