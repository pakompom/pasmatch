//! Compiler-owned initialization/finalization selected explicitly for matching.
use crate::{
    matching::{Identity, symbols::Symbols, value::ResourceString},
    native::dccmap::Symbol,
    native::image::Image,
    native::x86::Decoder,
    project::Project,
};
use anyhow::{Context, Result, bail, ensure};
use capstone::arch::x86::{X86OperandType::*, X86Reg::*};
use std::{collections::BTreeSet, path::PathBuf};
#[derive(Clone)]
pub struct Entry {
    pub address: u32,
    pub unit: String,
    pub section: String,
    pub source: PathBuf,
    pub linked_unit: Option<String>,
}
impl Entry {
    pub fn name(&self) -> String {
        format!("{}.{}", self.unit, self.section)
    }
}
pub fn entries(project: &Project) -> Result<Vec<Entry>> {
    let pattern = regex::Regex::new(
        r"(?im)^\s*// @unit-(initialization|finalization) (\$[0-9a-f]+|0x[0-9a-f]+|@unbound)\s*$",
    )?;
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for doc in project.documents.iter().chain(project.program.iter()) {
        let mut kinds = BTreeSet::new();
        let linked_unit = if doc.tree.kind == "program" {
            let tokens = crate::pascal::lexer::scan(&doc.text, &doc.path.to_string_lossy())?;
            let header = tokens
                .windows(2)
                .find(|p| p[0].value.eq_ignore_ascii_case("program"))
                .context("missing program heading")?;
            Some(header[1].value.clone())
        } else {
            None
        };
        for capture in pattern.captures_iter(&doc.text) {
            let section = capture[1].to_lowercase();
            let unit = doc.path.file_stem().unwrap().to_string_lossy();
            let value = &capture[2];
            let address = if value.eq_ignore_ascii_case("@unbound") {
                project
                    .target_bindings
                    .as_ref()
                    .and_then(|bindings| bindings.symbol(&unit, &section))
            } else {
                let address = u32::from_str_radix(
                    value.trim_start_matches('$').trim_start_matches("0x"),
                    16,
                )?;
                project.native_address(address)?
            };
            let Some(address) = address else {
                continue;
            };
            ensure!(
                kinds.insert(section.clone()) && seen.insert(address),
                "Duplicate unit entry in {}",
                doc.path.display()
            );
            out.push(Entry {
                address,
                unit: unit.into(),
                section,
                source: doc.path.clone(),
                linked_unit: linked_unit.clone(),
            });
        }
    }
    Ok(out)
}
#[derive(Debug, serde::Serialize)]
pub struct StartupTable {
    pub address: u32,
    pub table: u32,
    pub pairs: Vec<(u32, u32)>,
}
pub fn startup_table(image: &Image, linked: &[Symbol], decoder: &Decoder) -> Result<StartupTable> {
    startup_table_at(image, image.entry, linked, decoder)
}

pub fn startup_table_at(
    image: &Image,
    entry: u32,
    linked: &[Symbol],
    decoder: &Decoder,
) -> Result<StartupTable> {
    let targets = linked
        .iter()
        .filter(|s| s.name.eq_ignore_ascii_case("sysinit.@initexe"))
        .map(|s| s.address)
        .collect::<BTreeSet<_>>();
    ensure!(
        !targets.is_empty() && !image.dll,
        "Unit initialization matching requires a Delphi executable with SysInit.@InitExe"
    );
    let mut argument = None;
    for ins in decoder.decode_prefix(entry, image.read(entry, 128))? {
        if ins.mnemonic == "mov"
            && ins.operands.len() == 2
            && matches!(ins.operands[0].op_type,Reg(r) if r.0 as u32==X86_REG_EAX)
        {
            argument = if let Imm(a) = ins.operands[1].op_type {
                Some(a as u32)
            } else {
                None
            };
        }
        if ins.mnemonic == "call" {
            if matches!(ins.operands[0].op_type,Imm(a) if targets.contains(&(a as u32)))
                && let Some(a) = argument
            {
                let count = image.u32(a).context("startup count")?;
                let table = image.u32(a + 4).context("startup table")?;
                ensure!(
                    count > 0 && count <= 4096,
                    "Invalid compiled startup count: {count}"
                );
                let raw = image.read_exact(table, count as usize * 8)?;
                let pairs = raw
                    .as_chunks::<8>()
                    .0
                    .iter()
                    .map(|r| {
                        (
                            u32::from_le_bytes(r[..4].try_into().unwrap()),
                            u32::from_le_bytes(r[4..].try_into().unwrap()),
                        )
                    })
                    .collect();
                return Ok(StartupTable {
                    address: a,
                    table,
                    pairs,
                });
            }
            argument = None;
        }
    }
    bail!("Cannot locate the InitExe table argument in the compiled entry")
}
pub fn startup_pairs(
    image: &Image,
    linked: &[Symbol],
    decoder: &Decoder,
) -> Result<Vec<(u32, u32)>> {
    Ok(startup_table(image, linked, decoder)?.pairs)
}

pub fn candidates(entry: &Entry, linked: &[Symbol], pairs: &[(u32, u32)]) -> Vec<u32> {
    let name = format!(
        "{}.finalization",
        entry.linked_unit.as_ref().unwrap_or(&entry.unit)
    );
    let finalizers = linked
        .iter()
        .filter(|s| s.name.eq_ignore_ascii_case(&name))
        .map(|s| s.address)
        .collect::<BTreeSet<_>>();
    if entry.section == "finalization" {
        finalizers.into_iter().collect()
    } else {
        pairs
            .iter()
            .filter(|(i, f)| *i != 0 && finalizers.contains(f))
            .map(|(i, _)| *i)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
}
pub fn reference_counter(
    image: &Image,
    address: u32,
    section: &str,
    decoder: &Decoder,
) -> Result<Option<u32>> {
    let instructions = decoder.decode_prefix(address, image.read(address, 256))?;
    let init = section == "initialization";
    for (index, ins) in instructions.iter().enumerate() {
        if ins.mnemonic == "call" || ins.mnemonic == "ret" {
            break;
        }
        let subtract_one = init
            && ins.mnemonic == "sub"
            && ins.operands.len() == 2
            && matches!(ins.operands[1].op_type, Imm(1));
        if !subtract_one
            && (ins.mnemonic != if init { "dec" } else { "inc" } || ins.operands.len() != 1)
        {
            continue;
        }
        if let Mem(m) = ins.operands[0].op_type
            && ins.operands[0].size == 4
            && m.base().0 == 0
            && m.index().0 == 0
            && instructions.get(index + 1).is_some_and(|i| {
                if init {
                    ["jne", "je", "jae", "ret"].contains(&i.mnemonic.as_str())
                } else {
                    ["jne", "je"].contains(&i.mnemonic.as_str())
                }
            })
        {
            return Ok(Some(m.disp() as u32));
        }
    }
    Ok(None)
}
pub fn unindexed_chunks(image: &Image, address: u32, decoder: &Decoder) -> Result<Vec<(u32, u32)>> {
    let mut branches = Vec::new();
    let mut end = None;
    for ins in decoder.decode_prefix(address, image.read(address, 4096))? {
        if ins.mnemonic.starts_with('j') {
            if let Some(Imm(a)) = ins.operands.first().map(|o| o.op_type.clone()) {
                if ins.operands.len() != 1 {
                    break;
                }
                branches.push(a as u32);
            } else {
                break;
            }
        }
        if ins.mnemonic == "ret" {
            end = Some(ins.end());
            break;
        }
        if ["int3", "ud2"].contains(&ins.mnemonic.as_str()) {
            break;
        }
    }
    let end = end
        .filter(|e| branches.iter().all(|a| (address..*e).contains(a)))
        .with_context(|| format!("Unit entry {address:#x} needs a native range index"))?;
    Ok(vec![(address, end)])
}
fn descriptors(
    image: &Image,
    address: u32,
    helpers: &BTreeSet<u32>,
    decoder: &Decoder,
) -> Result<Vec<u32>> {
    let decoded = decoder.decode_prefix(address, image.read(address, 4096))?;
    let mut out = Vec::new();
    for (i, ins) in decoded.iter().enumerate() {
        if i > 0
            && ins.mnemonic == "call"
            && matches!(ins.operands[0].op_type,Imm(a) if helpers.contains(&(a as u32)))
        {
            let prev = &decoded[i - 1];
            if prev.mnemonic == "mov"
                && prev.operands.len() == 2
                && matches!(prev.operands[0].op_type,Reg(r) if r.0 as u32==X86_REG_EAX)
                && let Imm(a) = prev.operands[1].op_type
            {
                out.push(a as u32);
            }
        }
        if ins.mnemonic == "ret" {
            break;
        }
    }
    Ok(out)
}
fn descriptor_identity(
    symbols: &Symbols,
    image: usize,
    table: u32,
) -> Option<Vec<(Identity, Vec<u8>)>> {
    let img = symbols.images[image];
    let count = img.u32(table)?;
    if count == 0 || count > 65536 {
        return None;
    }
    img.read_exact(table + 4, count as usize * 8).ok()?;
    let mut out = Vec::new();
    for index in 0..count {
        let entry = table + 4 + index * 8;
        let dest = img.u32(entry)?;
        let source = img.u32(entry + 4)?;
        // The known InitWideStrings call establishes the table's use. A complete
        // memory dump may lack relocations; absolute_pointer permits candidates
        // only there, and every destination and full string must still agree.
        if !img.absolute_pointer(entry)
            || !img.absolute_pointer(entry + 4)
            || img.u32(dest) != Some(0)
        {
            return None;
        }
        let identity = symbols.identity(image, dest, 0, false, 0)?;
        let size = img.u32(source.checked_sub(4)?)? as usize;
        if !size.is_multiple_of(2) || size > 1 << 24 {
            return None;
        }
        let value = img.read_exact(source, size + 2).ok()?;
        if value[size..] != [0, 0] {
            return None;
        }
        out.push((identity, value.to_vec()));
    }
    Some(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ImportInitializer {
    Resources,
    ResourceImports,
    Imports,
}
impl ImportInitializer {
    fn helper(self) -> &'static str {
        match self {
            Self::Resources => "System.@InitResStrings",
            Self::ResourceImports => "System.@InitResStringImports",
            Self::Imports => "System.@InitImports",
        }
    }
    fn stride(self) -> u32 {
        if self == Self::Imports { 12 } else { 8 }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum ImportSource {
    Resource(ResourceString),
    // The canonical native address, after independently proving any offset.
    Address(u32),
}

#[derive(Debug, PartialEq, Eq)]
struct ImportRecord {
    // The reviewed native storage base and offset, not a table-order alias.
    destination: (u32, u32),
    source: ImportSource,
    addend: i32,
    initialized: bool,
}

fn pointer_field(image: &Image, address: u32) -> Option<u32> {
    if !image.absolute_pointer(address) || image.has_relocation(address.checked_add(1)?, 3) {
        return None;
    }
    image.u32(address)
}

fn destination_identity(symbols: &Symbols, image: usize, address: u32) -> Option<(u32, u32)> {
    let img = symbols.images[image];
    let section = img.section(address)?;
    if section.flags & 0x80000000 == 0
        || u64::from(address) + 4
            > u64::from(section.address) + u64::from(section.virtual_size.max(section.raw_size))
    {
        return None;
    }
    img.read_exact(address, 4).ok()?;
    let candidates = symbols
        .storage_regions(image, address, 4)
        .collect::<BTreeSet<_>>();
    if candidates.len() != 1 {
        return None;
    }
    let identity = *candidates.first()?;
    symbols.evidence.names.get(&identity.0)?;
    Some(identity)
}

fn imported_address_identity(symbols: &Symbols, image: usize, address: u32) -> Option<u32> {
    let direct = symbols.native_address(image, address);
    if let Some(target) = direct
        && symbols.evidence.names.contains_key(&target)
    {
        return Some(symbols.evidence.canonical(target));
    }
    // Display names are not identities: separate overloads can share a name.
    // Interior pointers require a declared region and a unique projection onto
    // its native address; a nearby code symbol alone never proves an offset.
    let candidates = symbols
        .storage_regions(image, address, 1)
        .filter(|(target, _)| symbols.evidence.names.contains_key(target))
        .filter_map(|(target, offset)| symbols.evidence.canonical(target).checked_add(offset))
        .collect::<BTreeSet<_>>();
    (candidates.len() == 1).then(|| *candidates.first().unwrap())
}

fn import_source_identity(
    symbols: &Symbols,
    image: usize,
    source: u32,
    kind: ImportInitializer,
) -> Option<ImportSource> {
    if kind != ImportInitializer::Imports {
        // These two helpers specifically consume TResStringRec pointers.
        return symbols
            .resource_string_signature(image, source)
            .map(ImportSource::Resource);
    }
    let native = symbols.native_address(image, source);
    if native.is_some_and(|a| symbols.evidence.resource_string_descriptors.contains(&a)) {
        return symbols
            .resource_string_signature(image, source)
            .map(ImportSource::Resource);
    }
    // InitImports accepts arbitrary pointers. Prefer a proven general referent
    // over a resource-looking header (even code bytes can resemble that record).
    if let Some(target) = imported_address_identity(symbols, image, source) {
        return Some(ImportSource::Address(target));
    }
    if image == 0 || native.is_some() {
        return None;
    }
    // Anonymous rebuilt resource records may lack MAP symbols. They qualify
    // only by complete value equality with an explicitly reviewed native record.
    let signature = symbols.resource_string_signature(image, source)?;
    symbols
        .evidence
        .resource_string_descriptors
        .iter()
        .any(|&address| symbols.resource_string_signature(0, address).as_ref() == Some(&signature))
        .then_some(ImportSource::Resource(signature))
}

fn import_table_identity(
    symbols: &Symbols,
    image: usize,
    table: u32,
    kind: ImportInitializer,
) -> Option<Vec<ImportRecord>> {
    let img = symbols.images[image];
    let count = img.u32(table)?;
    if count == 0 || count > 65536 || img.has_relocation(table, 4) {
        return None;
    }
    let bytes = count.checked_mul(kind.stride())?.checked_add(4)?;
    table.checked_add(bytes)?;
    img.read_exact(table, bytes as usize).ok()?;
    let mut out = Vec::new();
    let mut destinations = BTreeSet::new();
    // Stock System.pas _InitResStrings/_InitResStringImports/_InitImports
    // specify these 8/12-byte records. The known helper call establishes their
    // role; no byte-pattern scan or unproved neighboring storage is accepted.
    for index in 0..count {
        let entry = table + 4 + index * kind.stride();
        let dest = pointer_field(img, entry)?;
        let destination = destination_identity(symbols, image, dest)?;
        if !destinations.insert(destination) {
            return None;
        }
        let mut source = pointer_field(img, entry + 4)?;
        if kind != ImportInitializer::Resources {
            source = pointer_field(img, source)?;
        }
        let addend = if kind == ImportInitializer::Imports {
            if img.has_relocation(entry + 8, 4) {
                return None;
            }
            img.u32(entry + 8)? as i32
        } else {
            0
        };
        let value = source.checked_add_signed(addend)?;
        img.read_exact(value, 1).ok()?;
        let identity = import_source_identity(symbols, image, source, kind)?;
        let state = img.u32(dest)?;
        let initialized = if state == 0 && !img.has_relocation(dest, 4) {
            false
        } else if kind == ImportInitializer::Imports && pointer_field(img, dest)? == value {
            true
        } else {
            return None;
        };
        out.push(ImportRecord {
            destination,
            source: identity,
            addend,
            initialized,
        });
    }
    Some(out)
}

/// Pair descriptor arguments by call order, retaining the complete-table proof.
/// Missing or additional calls invalidate pairing for that helper family.
fn initializer_pairs(
    symbols: &Symbols,
    starts: [u32; 2],
    helpers: &BTreeSet<u32>,
    decoder: &Decoder,
) -> Result<impl Iterator<Item = (usize, u32, u32)> + use<>> {
    let mut old = descriptors(symbols.images[0], starts[0], helpers, decoder)?;
    let linked = symbols
        .linked
        .iter()
        .filter_map(|(&address, target)| helpers.contains(target).then_some(address))
        .collect();
    let new = descriptors(symbols.images[1], starts[1], &linked, decoder)?;
    if old.len() != new.len() {
        old.clear();
    }
    Ok(old
        .into_iter()
        .zip(new)
        .enumerate()
        .map(|(i, (a, b))| (i, a, b)))
}

fn bind_import_initializers(
    entry: &Entry,
    address: u32,
    symbols: &mut Symbols,
    decoder: &Decoder,
) -> Result<()> {
    for kind in [
        ImportInitializer::Resources,
        ImportInitializer::ResourceImports,
        ImportInitializer::Imports,
    ] {
        let helpers = symbols
            .evidence
            .aliases
            .get(&crate::matching::symbols::key(kind.helper()))
            .into_iter()
            .flatten()
            .filter(|a| {
                symbols.evidence.library_ends.contains_key(*a)
                    && symbols
                        .evidence
                        .library_owners
                        .get(*a)
                        .is_some_and(|unit| unit == "system")
            })
            .copied()
            .collect::<BTreeSet<_>>();
        if helpers.is_empty() {
            continue;
        }
        for (index, left, right) in
            initializer_pairs(symbols, [entry.address, address], &helpers, decoder)?
        {
            let expected = import_table_identity(symbols, 0, left, kind);
            if expected.is_some() && expected == import_table_identity(symbols, 1, right, kind) {
                symbols.bind(
                    right,
                    left,
                    Some(&format!(
                        "{}.{}Initializers{index}",
                        entry.unit,
                        kind.helper()
                    )),
                )?;
            }
        }
    }
    Ok(())
}

pub fn bind_initializers(
    entry: &Entry,
    address: u32,
    symbols: &mut Symbols,
    decoder: &Decoder,
) -> Result<()> {
    if entry.section != "initialization" {
        return Ok(());
    }
    bind_import_initializers(entry, address, symbols, decoder)?;
    if let Some(helper) = symbols.evidence.wide_initializer {
        for (index, left, right) in initializer_pairs(
            symbols,
            [entry.address, address],
            &BTreeSet::from([helper]),
            decoder,
        )? {
            let expected = descriptor_identity(symbols, 0, left);
            if expected.is_some() && expected == descriptor_identity(symbols, 1, right) {
                symbols.bind(
                    right,
                    left,
                    Some(&format!("{}.WideStringInitializers{index}", entry.unit)),
                )?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod startup_tests {
    use super::*;

    #[test]
    fn wrapped_main_requires_a_known_initexe_and_valid_table() -> Result<()> {
        let mut data = vec![0x90; 0x240];
        data[0] = 0xc3; // The distribution entry does not contain InitExe.
        data[0x100..0x10b].copy_from_slice(&[
            0xb8, 0x00, 0x12, 0x00, 0x00, // mov eax, startup info
            0xe8, 0x76, 0x00, 0x00, 0x00, // call SysInit.@InitExe at $1180
            0xc3,
        ]);
        data[0x200..0x204].copy_from_slice(&2u32.to_le_bytes());
        data[0x204..0x208].copy_from_slice(&0x1220u32.to_le_bytes());
        for (offset, value) in [
            (0x220, 0x1150u32),
            (0x224, 0x1160),
            (0x228, 0),
            (0x22c, 0x1170),
        ] {
            data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        }
        let linked = vec![Symbol {
            address: 0x1180,
            name: "SysInit.@InitExe".into(),
            section: 1,
        }];
        let decoder = Decoder::new()?;
        let image = Image::fixture(0x1000, data.clone(), vec![]);
        assert!(startup_table(&image, &linked, &decoder).is_err());
        let table = startup_table_at(&image, 0x1100, &linked, &decoder)?;
        assert_eq!((table.address, table.table), (0x1200, 0x1220));
        assert_eq!(table.pairs, [(0x1150, 0x1160), (0, 0x1170)]);
        assert!(startup_table_at(&image, 0x1100, &[], &decoder).is_err());
        for count in [0u32, 4097, 5] {
            // Five pairs extend past the mapped image; none may be truncated.
            data[0x200..0x204].copy_from_slice(&count.to_le_bytes());
            let invalid = Image::fixture(0x1000, data.clone(), vec![]);
            assert!(startup_table_at(&invalid, 0x1100, &linked, &decoder).is_err());
        }
        Ok(())
    }
}

#[cfg(test)]
mod import_initializer_tests {
    use super::*;
    use crate::matching::symbols::{Evidence, key};
    use std::collections::BTreeMap;

    fn put(data: &mut [u8], offset: usize, value: u32) {
        data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn image(
        base: u32,
        kind: ImportInitializer,
        initialized: bool,
        dump: bool,
        edit: impl FnOnce(&mut Vec<u8>, &mut Vec<u32>),
    ) -> Image {
        let mut data = vec![0; 0x400];
        data[0] = 0xb8;
        put(&mut data, 1, base + 0x100);
        data[5] = 0xe8;
        put(&mut data, 6, 0x76); // call independently known helper at base+$80
        data[10] = 0xc3;
        put(&mut data, 0x100, 2);
        let mut relocations = vec![base + 1];
        for i in 0..2u32 {
            let entry = 0x104 + i * kind.stride();
            let dest = 0x200 + i * 4;
            let descriptor = 0x300 + i * 16;
            let cell = 0x340 + i * 4;
            put(&mut data, entry as usize, base + dest);
            put(
                &mut data,
                entry as usize + 4,
                base + if kind == ImportInitializer::Resources {
                    descriptor
                } else {
                    cell
                },
            );
            put(&mut data, cell as usize, base + descriptor);
            put(&mut data, descriptor as usize, base + 0x380);
            put(&mut data, descriptor as usize + 4, base / 0x1000 * 10 + i);
            relocations.extend([
                base + entry,
                base + entry + 4,
                base + cell,
                base + descriptor,
            ]);
            if initialized {
                put(&mut data, dest as usize, base + descriptor);
                relocations.push(base + dest);
            }
        }
        edit(&mut data, &mut relocations);
        relocations.sort_unstable();
        let mut image = if dump {
            Image::fixture_memory_dump(base, data)
        } else {
            Image::fixture(base, data, relocations)
        };
        // A combined fixture section models writable destinations plus executable
        // descriptor storage; ordinary PE pointer fields still need relocations.
        image.sections[0].flags = 0xe0000020;
        for i in 0..2u32 {
            let id = base / 0x1000 * 10 + i;
            image
                .resource_strings
                .insert((id, 0), vec![b'A' + i as u8, 0]);
            image
                .resource_strings
                .insert((id, 1049), vec![0x10 + i as u8, 4]);
        }
        image
    }

    fn symbols<'a>(native: &'a Image, rebuilt: &'a Image, kind: ImportInitializer) -> Symbols<'a> {
        let mut evidence = Evidence::default();
        evidence
            .names
            .insert(native.base + 0x200, "Example.Destinations".into());
        evidence.sizes.insert(native.base + 0x200, 8);
        evidence
            .names
            .insert(native.base + 0x380, "SysInit.HInstance".into());
        evidence
            .names
            .insert(native.base + 0x80, kind.helper().into());
        evidence
            .aliases
            .insert(key(kind.helper()), BTreeSet::from([native.base + 0x80]));
        evidence
            .library_ends
            .insert(native.base + 0x80, native.base + 0x81);
        evidence
            .library_owners
            .insert(native.base + 0x80, "system".into());
        if kind == ImportInitializer::Imports {
            evidence
                .resource_string_descriptors
                .extend([native.base + 0x300, native.base + 0x310]);
        }
        Symbols {
            evidence,
            linked: BTreeMap::from([
                (rebuilt.base + 0x80, native.base + 0x80),
                (rebuilt.base + 0x200, native.base + 0x200),
                (rebuilt.base + 0x380, native.base + 0x380),
            ]),
            ..Symbols::fixture(native, rebuilt)
        }
    }

    fn entry(base: u32) -> Entry {
        Entry {
            address: base,
            unit: "Example".into(),
            section: "initialization".into(),
            source: "Example.pas".into(),
            linked_unit: None,
        }
    }

    #[test]
    fn known_helpers_bind_complete_tables_with_link_dependent_resource_ids() -> Result<()> {
        let decoder = Decoder::new()?;
        for kind in [
            ImportInitializer::Resources,
            ImportInitializer::ResourceImports,
            ImportInitializer::Imports,
        ] {
            for dump in [false, true] {
                for initialized in [false, true] {
                    if initialized && kind != ImportInitializer::Imports {
                        continue;
                    }
                    let native = image(0x1000, kind, initialized, dump, |_, _| {});
                    let rebuilt = image(0x2000, kind, initialized, false, |_, _| {});
                    let mut symbols = symbols(&native, &rebuilt, kind);
                    // Resource-only helpers prove the record role themselves;
                    // generic InitImports instead needs reviewed descriptors.
                    assert_eq!(
                        symbols.evidence.resource_string_descriptors.is_empty(),
                        kind != ImportInitializer::Imports
                    );
                    bind_initializers(&entry(0x1000), 0x2000, &mut symbols, &decoder)?;
                    assert_eq!(symbols.linked.get(&0x2100), Some(&0x1100));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn table_matching_rejects_missing_roles_destinations_and_changed_complete_values() -> Result<()>
    {
        let decoder = Decoder::new()?;
        for kind in [
            ImportInitializer::Resources,
            ImportInitializer::ResourceImports,
            ImportInitializer::Imports,
        ] {
            for case in [
                "zero_count",
                "overflow_count",
                "truncated",
                "missing_pointer",
                "ordinary_relocless",
                "interior_relocation",
                "unknown_destination",
                "duplicate_destination",
                "destination_state",
                "missing_module",
                "payload",
                "language",
                "unknown_helper",
                "unbound_helper",
                "unknown_storage",
                "wrong_kind",
                "not_adjacent",
                "finalization",
            ] {
                let native = image(0x1000, kind, false, false, |_, _| {});
                let mut rebuilt = image(0x2000, kind, false, false, |data, relocations| {
                    match case {
                        "zero_count" => put(data, 0x100, 0),
                        "overflow_count" => put(data, 0x100, u32::MAX),
                        "truncated" => data.truncate(0x104 + kind.stride() as usize),
                        "missing_pointer" => relocations.retain(|a| *a != 0x2108),
                        "ordinary_relocless" => relocations.clear(),
                        "interior_relocation" => relocations.push(0x2105),
                        "unknown_destination" => put(data, 0x104, 0x2208),
                        "duplicate_destination" => {
                            put(data, 0x104 + kind.stride() as usize, 0x2200)
                        }
                        "destination_state" => put(data, 0x204, 123),
                        "missing_module" => put(data, 0x310, 0x2384),
                        "wrong_kind" => {
                            // The record still fits, but a direct descriptor and
                            // an imported descriptor cell are different roles.
                            put(
                                data,
                                0x108,
                                if kind == ImportInitializer::Resources {
                                    0x2340
                                } else {
                                    0x2300
                                },
                            );
                        }
                        "not_adjacent" => {
                            data.copy_within(5..11, 6);
                            data[5] = 0x90;
                            put(data, 7, 0x75);
                        }
                        _ => {}
                    }
                });
                if case == "payload" {
                    rebuilt.resource_strings.insert((21, 1049), vec![0x12, 4]);
                }
                if case == "language" {
                    rebuilt.resource_strings.remove(&(21, 1049));
                }
                let mut symbols = symbols(&native, &rebuilt, kind);
                if case == "unknown_helper" {
                    symbols.evidence.library_ends.clear();
                }
                if case == "unbound_helper" {
                    symbols.linked.remove(&0x2080);
                }
                if case == "unknown_storage" {
                    symbols.evidence.sizes.clear();
                }
                let mut entry = entry(0x1000);
                if case == "finalization" {
                    entry.section = "finalization".into();
                }
                bind_initializers(&entry, 0x2000, &mut symbols, &decoder)?;
                assert!(!symbols.linked.contains_key(&0x2100), "{kind:?}: {case}");
            }
        }
        Ok(())
    }

    #[test]
    fn imported_addresses_preserve_addends_and_initialized_destination_state() -> Result<()> {
        let decoder = Decoder::new()?;
        let kind = ImportInitializer::Imports;
        for case in [
            "same",
            "different_addend",
            "last_addend",
            "different_state",
            "wrong_initial_pointer",
            "missing_cell_relocation",
        ] {
            // General imported addresses need not be resource descriptors.
            let native = image(0x1000, kind, true, false, |data, _| {
                put(data, 0x10c, 4);
                put(data, 0x200, 0x1304);
            });
            let rebuilt = image(0x2000, kind, true, false, |data, relocations| {
                put(data, 0x10c, 4);
                put(data, 0x200, 0x2304);
                match case {
                    "different_addend" => {
                        put(data, 0x10c, 8);
                        put(data, 0x200, 0x2308);
                    }
                    "last_addend" => {
                        put(data, 0x118, 4);
                        put(data, 0x204, 0x2314);
                    }
                    "different_state" => {
                        put(data, 0x200, 0);
                        relocations.retain(|a| *a != 0x2200);
                    }
                    "wrong_initial_pointer" => put(data, 0x200, 0x2310),
                    "missing_cell_relocation" => relocations.retain(|a| *a != 0x2340),
                    _ => {}
                }
            });
            let mut symbols = symbols(&native, &rebuilt, kind);
            // Remove resource-module proof, then supply an independently known
            // general referent. Addends remain part of the complete table value.
            symbols.evidence.names.remove(&0x1380);
            symbols.evidence.resource_string_descriptors.clear();
            for offset in [0x300, 0x310] {
                symbols
                    .evidence
                    .names
                    .insert(0x1000 + offset, format!("vmt:Example{offset}"));
                symbols.linked.insert(0x2000 + offset, 0x1000 + offset);
            }
            bind_initializers(&entry(0x1000), 0x2000, &mut symbols, &decoder)?;
            assert_eq!(
                symbols.linked.contains_key(&0x2100),
                case == "same",
                "{case}"
            );
        }
        Ok(())
    }

    #[test]
    fn imported_referents_use_native_targets_not_shared_overload_names() -> Result<()> {
        let decoder = Decoder::new()?;
        let kind = ImportInitializer::Imports;
        for case in [
            "same_target",
            "other_overload",
            "unproved_offset",
            "proved_offset",
            "ambiguous_region",
        ] {
            let offset = if case.ends_with("offset") || case == "ambiguous_region" {
                4
            } else {
                0
            };
            let native = image(0x1000, kind, false, false, |data, _| {
                put(data, 0x340, 0x1300 + offset);
            });
            let rebuilt = image(0x2000, kind, false, false, |data, _| {
                put(
                    data,
                    0x340,
                    if case == "other_overload" {
                        0x2310
                    } else {
                        0x2300 + offset
                    },
                );
            });
            let mut symbols = symbols(&native, &rebuilt, kind);
            symbols.evidence.names.remove(&0x1380);
            symbols.evidence.resource_string_descriptors.clear();
            for address in [0x1300, 0x1310] {
                // Both overloads have independent linked bindings, but their
                // equal display names must not make their addresses equivalent.
                symbols
                    .evidence
                    .names
                    .insert(address, "Variants.VarCastError".into());
                symbols.linked.insert(address + 0x1000, address);
            }
            if ["proved_offset", "ambiguous_region"].contains(&case) {
                symbols.evidence.sizes.insert(0x1300, 8);
            }
            if case == "ambiguous_region" {
                symbols.evidence.sizes.insert(0x1310, 8);
                symbols.linked.insert(0x2302, 0x1310);
            }
            bind_initializers(&entry(0x1000), 0x2000, &mut symbols, &decoder)?;
            assert_eq!(
                symbols.linked.contains_key(&0x2100),
                ["same_target", "proved_offset"].contains(&case),
                "{case}",
            );
        }
        Ok(())
    }

    #[test]
    fn generic_imports_require_reviewed_resource_roles_and_keep_known_code_identity() -> Result<()>
    {
        let decoder = Decoder::new()?;
        let kind = ImportInitializer::Imports;
        for case in ["reviewed", "unreviewed", "code_looks_like_resource"] {
            let native = image(0x1000, kind, false, false, |_, _| {});
            let rebuilt = image(0x2000, kind, false, false, |data, relocations| {
                if case == "code_looks_like_resource" {
                    // A separately identified code entry has the same first
                    // eight bytes as the desired resource record. Shape and
                    // payload equality must not override its actual identity.
                    data.copy_within(0x300..0x308, 0x320);
                    relocations.push(0x2320);
                    put(data, 0x340, 0x2320);
                }
            });
            let mut symbols = symbols(&native, &rebuilt, kind);
            if case == "unreviewed" {
                symbols.evidence.resource_string_descriptors.clear();
            }
            if case == "code_looks_like_resource" {
                symbols
                    .evidence
                    .names
                    .insert(0x1320, "Example.KnownCode".into());
                symbols.linked.insert(0x2320, 0x1320);
            }
            bind_initializers(&entry(0x1000), 0x2000, &mut symbols, &decoder)?;
            assert_eq!(
                symbols.linked.contains_key(&0x2100),
                case == "reviewed",
                "{case}"
            );
        }
        Ok(())
    }

    #[test]
    fn adding_import_tables_preserves_existing_wide_initializer_matching() -> Result<()> {
        let kind = ImportInitializer::Resources;
        let edit = |data: &mut Vec<u8>, _: &mut Vec<u32>| {
            for offset in [0x300, 0x310] {
                put(data, offset - 4, 2);
                data[offset..offset + 4].copy_from_slice(&[b'A', 0, 0, 0]);
            }
        };
        let native = image(0x1000, kind, false, false, edit);
        let rebuilt = image(0x2000, kind, false, false, edit);
        let mut symbols = symbols(&native, &rebuilt, kind);
        symbols.evidence.aliases.clear();
        symbols.evidence.wide_initializer = Some(0x1080);
        bind_initializers(&entry(0x1000), 0x2000, &mut symbols, &Decoder::new()?)?;
        assert_eq!(symbols.linked.get(&0x2100), Some(&0x1100));
        Ok(())
    }
}
