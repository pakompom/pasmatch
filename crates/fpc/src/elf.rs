//! Section-relative locations keep equal offsets in distinct FPC unit sections separate.
use anyhow::{Context, Result, ensure};
use goblin::elf::{
    Elf, dynamic, header,
    reloc::{R_386_JMP_SLOT, Reloc},
    section_header as sh, sym,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

pub(crate) type Location = (usize, u32);

pub(crate) struct Symbol {
    pub name: String,
    pub location: Option<Location>,
    pub size: u32,
    pub kind: u8,
    pub undefined: bool,
}

pub(crate) struct Image {
    bytes: Vec<u8>,
    sections: Vec<sh::SectionHeader>,
    section_names: Vec<String>,
    pub relocatable: bool,
    pub executable: bool,
    pub loader_references: BTreeSet<String>,
    pub plt_imports: BTreeMap<u32, String>,
    pub symbols: Vec<Symbol>,
    pub at: BTreeMap<Location, Vec<usize>>,
    pub functions: BTreeMap<Location, usize>,
    pub names: BTreeMap<String, Option<Location>>,
    pub relocations: BTreeMap<Location, Reloc>,
}

impl Image {
    #[cfg(test)]
    pub fn fixture(code: &[u8], data: &[u8], base: u32) -> Self {
        let make_section = |flags, offset, address, size| sh::SectionHeader {
            sh_type: sh::SHT_PROGBITS,
            sh_flags: u64::from(flags | sh::SHF_ALLOC),
            sh_offset: offset as u64,
            sh_addr: u64::from(address),
            sh_size: size as u64,
            ..Default::default()
        };
        Self {
            bytes: [code, data].concat(),
            sections: vec![
                Default::default(),
                make_section(sh::SHF_EXECINSTR, 0, base, code.len()),
                make_section(0, code.len(), base + 0x1000, data.len()),
            ],
            relocatable: base == 0,
            executable: base != 0,
            loader_references: BTreeSet::new(),
            plt_imports: BTreeMap::new(),
            section_names: vec!["".into(), ".text".into(), ".rodata".into()],
            at: BTreeMap::new(),
            functions: BTreeMap::new(),
            names: BTreeMap::new(),
            relocations: BTreeMap::new(),
            symbols: Vec::new(),
        }
    }

    #[cfg(test)]
    pub fn fixture_symbol(&mut self, name: &str, kind: u8, loc: Location, size: u32) -> usize {
        let index = self.symbols.len();
        self.names.insert(name.into(), Some(loc));
        self.at.entry(loc).or_default().push(index);
        if kind == sym::STT_FUNC {
            self.functions.insert(loc, index);
        }
        self.symbols.push(Symbol {
            name: name.into(),
            kind,
            location: Some(loc),
            size,
            undefined: false,
        });
        index
    }

    pub fn open(path: &Path) -> Result<Self> {
        let bytes = fs::read(path).with_context(|| format!("Read {}", path.display()))?;
        Self::parse(bytes).with_context(|| format!("Parse {}", path.display()))
    }

    fn parse(bytes: Vec<u8>) -> Result<Self> {
        let elf = Elf::parse(&bytes)?;
        ensure!(
            !elf.is_64 && elf.little_endian && elf.header.e_machine == header::EM_386,
            "Expected a little-endian i386 ELF"
        );
        let relocatable = elf.header.e_type == header::ET_REL;
        ensure!(
            relocatable || matches!(elf.header.e_type, header::ET_EXEC | header::ET_DYN),
            "Expected a relocatable object or linked ELF image"
        );
        let mut symbols = Vec::new();
        let mut at = BTreeMap::<Location, Vec<usize>>::new();
        let mut names = BTreeMap::<String, Option<Location>>::new();
        let mut functions = BTreeMap::<Location, usize>::new();
        for (table, strings) in [(&elf.syms, &elf.strtab), (&elf.dynsyms, &elf.dynstrtab)] {
            for s in table.iter() {
                let name = strings
                    .get_at(s.st_name)
                    .context("Invalid symbol name")?
                    .to_owned();
                let section = elf
                    .section_headers
                    .get(s.st_shndx)
                    .filter(|h| h.sh_flags & u64::from(sh::SHF_ALLOC) != 0);
                let location = section.and_then(|h| {
                    let base = if relocatable { 0 } else { h.sh_addr };
                    let off = s.st_value.checked_sub(base)?;
                    (off <= h.sh_size).then_some((s.st_shndx, off as u32))
                });
                let index = symbols.len();
                let kind = s.st_type();
                let size = u32::try_from(s.st_size)?;
                if let Some(loc) = location
                    && !name.is_empty()
                {
                    at.entry(loc).or_default().push(index);
                    names
                        .entry(name.clone())
                        .and_modify(|old| {
                            if *old != Some(loc) {
                                *old = None
                            }
                        })
                        .or_insert(Some(loc));
                    if kind == sym::STT_FUNC && size > 0 && section.unwrap().is_executable() {
                        ensure!(
                            u64::from(loc.1) + s.st_size <= section.unwrap().sh_size,
                            "Function {name} extends beyond its section"
                        );
                        let primary = functions.entry(loc).or_insert(index);
                        if *primary != index
                            && symbols
                                .get(*primary)
                                .is_some_and(|old: &Symbol| old.size < size)
                        {
                            *primary = index;
                        }
                    }
                }
                symbols.push(Symbol {
                    name,
                    location,
                    size,
                    kind,
                    undefined: s.st_shndx == sh::SHN_UNDEF as usize,
                });
            }
        }
        let mut relocations = BTreeMap::new();
        let mut loader_references = BTreeSet::new();
        for (idx, entries) in &elf.shdr_relocs {
            let header = &elf.section_headers[*idx];
            let section = header.sh_info as usize;
            if !relocatable
                || !elf
                    .section_headers
                    .get(section)
                    .is_some_and(|s| s.sh_flags & u64::from(sh::SHF_ALLOC) != 0)
            {
                continue;
            }
            ensure!(
                elf.section_headers
                    .get(header.sh_link as usize)
                    .is_some_and(|s| s.sh_type == sh::SHT_SYMTAB),
                "Unsupported relocation symbol table"
            );
            for r in entries.iter() {
                ensure!(r.r_sym < elf.syms.len(), "Invalid relocation symbol index");
                ensure!(
                    relocations
                        .insert((section, r.r_offset.try_into()?), r)
                        .is_none(),
                    "Multiple relocations at one section offset"
                );
            }
        }
        // Pending loader fixups in a linked image still need a symbol binding.
        // Retain them so placeholder bytes cannot qualify as code or literal evidence.
        if !relocatable {
            for r in elf
                .dynrels
                .iter()
                .chain(elf.dynrelas.iter())
                .chain(elf.pltrelocs.iter())
            {
                if r.r_type == 0 {
                    continue;
                }
                if let Some(s) = elf.dynsyms.get(r.r_sym)
                    && let Some(name) = elf.dynstrtab.get_at(s.st_name).filter(|s| !s.is_empty())
                {
                    loader_references.insert(name.to_owned());
                }
                if let Some((s, h)) = elf.section_headers.iter().enumerate().find(|(_, h)| {
                    h.sh_flags & u64::from(sh::SHF_ALLOC) != 0
                        && r.r_offset >= h.sh_addr
                        && r.r_offset - h.sh_addr < h.sh_size
                }) {
                    relocations.insert((s, (r.r_offset - h.sh_addr) as u32), r);
                }
            }
        }
        let section_names = elf
            .section_headers
            .iter()
            .map(|h| elf.shdr_strtab.get_at(h.sh_name).unwrap_or("").to_owned())
            .collect();
        let plt_imports = plt_imports(&elf, &bytes);
        let executable = elf.header.e_type == header::ET_EXEC;
        let sections = elf.section_headers;
        Ok(Self {
            bytes,
            sections,
            plt_imports,
            section_names,
            symbols,
            at,
            functions,
            names,
            relocations,
            relocatable,
            executable,
            loader_references,
        })
    }

    pub fn read(&self, (section, off): Location, size: u32) -> Option<&[u8]> {
        let h = self.sections.get(section)?;
        if h.sh_type == sh::SHT_NOBITS || u64::from(off) + u64::from(size) > h.sh_size {
            return None;
        }
        let start = usize::try_from(h.sh_offset + u64::from(off)).ok()?;
        self.bytes.get(start..start.checked_add(size as usize)?)
    }

    pub fn location(&self, address: u32) -> Option<Location> {
        self.sections.iter().enumerate().find_map(|(s, h)| {
            let offset = u64::from(address).checked_sub(h.sh_addr)?;
            (h.sh_flags & u64::from(sh::SHF_ALLOC) != 0 && offset < h.sh_size)
                .then_some((s, offset as u32))
        })
    }

    pub fn address(&self, (section, offset): Location) -> u32 {
        (self.sections[section].sh_addr as u32).wrapping_add(offset)
    }

    pub fn readonly_data(&self, (section, _): Location) -> bool {
        self.sections[section].sh_flags & u64::from(sh::SHF_WRITE | sh::SHF_EXECINSTR) == 0
    }

    /// A symbol-bearing companion may replace the stripped link only when
    /// every loaded section, including the dynamic linker tables, is identical.
    pub fn same_allocated_image(&self, other: &Image) -> bool {
        fn allocated(image: &Image) -> impl Iterator<Item = usize> + '_ {
            image
                .sections
                .iter()
                .enumerate()
                .filter_map(|(i, h)| (h.sh_flags & u64::from(sh::SHF_ALLOC) != 0).then_some(i))
        }
        let mut right = allocated(other);
        self.executable
            && other.executable
            && allocated(self).all(|i| {
                let Some(j) = right.next() else { return false };
                let a = &self.sections[i];
                let b = &other.sections[j];
                self.section_names[i] == other.section_names[j]
                    && a.sh_type == b.sh_type
                    && a.sh_flags == b.sh_flags
                    && a.sh_addr == b.sh_addr
                    && a.sh_size == b.sh_size
                    && a.sh_addralign == b.sh_addralign
                    && (a.sh_type == sh::SHT_NOBITS
                        || u32::try_from(a.sh_size).ok().is_some_and(|size| {
                            self.read((i, 0), size)
                                .is_some_and(|data| other.read((j, 0), size) == Some(data))
                        }))
            })
            && right.next().is_none()
    }

    pub fn program_bytes(&self) -> impl Iterator<Item = (usize, &[u8])> {
        self.sections.iter().enumerate().filter_map(|(i, h)| {
            if h.sh_flags & u64::from(sh::SHF_ALLOC) == 0
                || !matches!(
                    h.sh_type,
                    sh::SHT_PROGBITS
                        | sh::SHT_INIT_ARRAY
                        | sh::SHT_FINI_ARRAY
                        | sh::SHT_PREINIT_ARRAY
                )
            {
                return None;
            }
            Some((i, self.read((i, 0), h.sh_size.try_into().ok()?)?))
        })
    }

    pub fn containing_function(&self, loc: Location) -> Option<&Symbol> {
        let (start, primary) = self.functions.range((loc.0, 0)..=loc).next_back()?;
        let owner = &self.symbols[*primary];
        (loc.1 - start.1 < owner.size).then_some(owner)
    }

    pub fn writable_storage(&self, loc: Location, bss: bool) -> bool {
        let h = &self.sections[loc.0];
        h.sh_flags & u64::from(sh::SHF_WRITE) != 0
            && h.sh_type
                == if bss {
                    sh::SHT_NOBITS
                } else {
                    sh::SHT_PROGBITS
                }
    }

    #[cfg(test)]
    pub fn fixture_bss_section(&mut self, name: &str, size: usize, alignment: u64) -> usize {
        let index = self.fixture_data_section(name, 0, &vec![0; size]);
        self.sections[index].sh_type = sh::SHT_NOBITS;
        self.sections[index].sh_addralign = alignment;
        index
    }

    #[cfg(test)]
    pub fn fixture_alignment(&mut self, section: usize, alignment: u64) {
        self.sections[section].sh_addralign = alignment;
    }

    #[cfg(test)]
    pub fn fixture_data_section(&mut self, name: &str, address: u32, data: &[u8]) -> usize {
        let index = self.sections.len();
        let flags = if name.starts_with(".rodata") {
            sh::SHF_ALLOC
        } else {
            sh::SHF_ALLOC | sh::SHF_WRITE
        };
        self.sections.push(sh::SectionHeader {
            sh_type: sh::SHT_PROGBITS,
            sh_flags: u64::from(flags),
            sh_addr: address.into(),
            sh_offset: self.bytes.len() as u64,
            sh_size: data.len() as u64,
            ..Default::default()
        });
        self.section_names.push(name.into());
        self.bytes.extend(data);
        index
    }

    #[cfg(test)]
    pub fn fixture_storage(&mut self, name: &str, bss: bool) {
        self.section_names[2] = name.into();
        self.sections[2].sh_flags |= u64::from(sh::SHF_WRITE);
        self.sections[2].sh_type = if bss {
            sh::SHT_NOBITS
        } else {
            sh::SHT_PROGBITS
        };
    }

    pub fn alignment(&self, (section, _): Location) -> u64 {
        self.sections[section].sh_addralign
    }

    pub fn data(&self, (section, _): Location) -> bool {
        !self.sections[section].is_executable()
    }

    pub fn section(&self, (section, _): Location) -> (&str, u32) {
        (
            &self.section_names[section],
            self.sections[section].sh_size as u32,
        )
    }

    pub fn has_fixup(&self, (section, off): Location, size: u32) -> bool {
        let start = (section, off.saturating_sub(3));
        self.relocations
            .range(start..(section, off.saturating_add(size)))
            .next()
            .is_some()
    }

    pub fn aliases(&self, loc: Location) -> impl Iterator<Item = &Symbol> {
        self.at
            .get(&loc)
            .into_iter()
            .flatten()
            .map(|i| &self.symbols[*i])
    }
}

/// A classic i386 PLT entry both jumps through a GOT slot and pushes the byte
/// offset of that slot's loader relocation before branching back to PLT0.
fn plt_entry(
    entry: &[u8],
    address: u32,
    plt0: u32,
    got_base: Option<u32>,
    reloc: impl FnOnce(usize) -> Option<Reloc>,
) -> Option<usize> {
    if entry.len() != 16 || entry[0] != 0xff || entry[6] != 0x68 || entry[11] != 0xe9 {
        return None;
    }
    let field = |offset: usize| u32::from_le_bytes(entry[offset..offset + 4].try_into().unwrap());
    let slot = match entry[1] {
        0x25 => field(2),                         // jmp [absolute]
        0xa3 => got_base?.wrapping_add(field(2)), // jmp [ebx+offset] in PIC
        _ => return None,
    };
    let offset = field(7);
    if offset % 8 != 0 || address.wrapping_add(16).wrapping_add(field(12)) != plt0 {
        return None;
    }
    let r = reloc((offset / 8) as usize)?;
    (r.r_type == R_386_JMP_SLOT && r.r_offset == u64::from(slot)).then_some(r.r_sym)
}

fn plt_imports(elf: &Elf<'_>, bytes: &[u8]) -> BTreeMap<u32, String> {
    let mut imports = BTreeMap::new();
    let Some(dynamic) = &elf.dynamic else {
        return imports;
    };
    let tag = |tag| {
        dynamic
            .dyns
            .iter()
            .find(|d| d.d_tag == tag)
            .map(|d| d.d_val)
    };
    if tag(dynamic::DT_PLTREL) != Some(dynamic::DT_REL) {
        return imports;
    }
    let got_base = tag(dynamic::DT_PLTGOT).and_then(|a| a.try_into().ok());
    let mut versions = BTreeMap::new();
    for file in elf.verneed.iter().flat_map(|v| v.iter()) {
        for v in file.iter() {
            if let Some(name) = elf.dynstrtab.get_at(v.vna_name) {
                versions.insert(v.vna_other, name);
            }
        }
    }
    for h in &elf.section_headers {
        if !h.is_executable() || elf.shdr_strtab.get_at(h.sh_name) != Some(".plt") {
            continue;
        }
        let Some(section) = h.file_range().and_then(|r| bytes.get(r)) else {
            continue;
        };
        for (i, entry) in section.as_chunks::<16>().0.iter().enumerate().skip(1) {
            let Some(address) = u32::try_from(h.sh_addr + (i * 16) as u64).ok() else {
                continue;
            };
            let Some(index) = plt_entry(entry, address, h.sh_addr as u32, got_base, |i| {
                elf.pltrelocs.get(i)
            }) else {
                continue;
            };
            let Some(s) = elf.dynsyms.get(index) else {
                continue;
            };
            if s.st_shndx != sh::SHN_UNDEF as usize
                || !matches!(s.st_type(), sym::STT_FUNC | sym::STT_NOTYPE)
            {
                continue;
            }
            let Some(name) = elf
                .dynstrtab
                .get_at(s.st_name)
                .filter(|name| !name.is_empty())
            else {
                continue;
            };
            let mut name = name.to_owned();
            if let Some(v) = &elf.versym {
                let Some(version) = v.get_at(index) else {
                    continue;
                };
                if version.version() > 1 {
                    let Some(required) = versions.get(&version.version()) else {
                        continue;
                    };
                    name.push('@');
                    name.push_str(required);
                }
            }
            imports.insert(address, name);
        }
    }
    imports
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbol_companion_must_describe_the_entire_loaded_image() {
        let mut stripped = Image::fixture(&[0xc3], &[2, 3], 0x1000);
        let make = || Image::fixture(&[0xc3], &[2, 3], 0x1000);
        let mut symbols = make();
        symbols.fixture_symbol("LOCAL", sym::STT_OBJECT, (2, 0), 2);
        assert!(stripped.same_allocated_image(&symbols));
        assert!(!stripped.same_allocated_image(&Image::fixture(&[0xc3], &[2, 4], 0x1000)));
        assert!(!stripped.same_allocated_image(&Image::fixture(&[0xc3], &[2, 3], 0x1100)));
        stripped.fixture_bss_section(".bss", 4, 4);
        assert!(!stripped.same_allocated_image(&symbols));
        symbols.fixture_bss_section(".bss", 8, 4);
        assert!(!stripped.same_allocated_image(&symbols));
    }

    #[test]
    fn plt_stub_must_address_its_own_jump_slot_and_return_to_plt0() {
        let mut stub = [
            0xff, 0x25, 0x18, 0x80, 0, 0, 0x68, 8, 0, 0, 0, 0xe9, 0xd0, 0xff, 0xff, 0xff,
        ];
        let slot = Reloc {
            r_offset: 0x8018,
            r_sym: 92,
            r_type: R_386_JMP_SLOT,
            r_addend: None,
        };
        let bind =
            |stub: &[u8], got, r| plt_entry(stub, 0x4020, 0x4000, got, |i| (i == 1).then_some(r));
        assert_eq!(bind(&stub, None, slot), Some(92));
        assert_eq!(
            bind(
                &stub,
                None,
                Reloc {
                    r_offset: 0x801c,
                    ..slot
                }
            ),
            None
        );
        assert_eq!(bind(&stub, None, Reloc { r_type: 1, ..slot }), None);
        stub[1] = 0xa3;
        stub[3] = 0;
        assert_eq!(bind(&stub, Some(0x8000), slot), Some(92));
        assert_eq!(bind(&stub, None, slot), None);
        stub[7] = 16;
        assert_eq!(bind(&stub, Some(0x8000), slot), None);
        stub[7] = 8;
        stub[12] = 0xd1;
        assert_eq!(bind(&stub, Some(0x8000), slot), None);
    }
}
