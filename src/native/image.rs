//! Owned Win32 image storage. All address arithmetic is bounds checked.

use anyhow::{Context, Result, bail, ensure};
use goblin::pe::PE;
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

/// Recognize a complete memory-layout PE dump without trusting stale section
/// sizes. Every byte still comes from the input file; partial dumps and ordinary
/// disk-layout images keep their section-bounded reads.
pub fn flat_image_size(data: &[u8]) -> Option<u32> {
    let word = |at: usize| {
        Some(u16::from_le_bytes(
            data.get(at..at.checked_add(2)?)?.try_into().ok()?,
        ))
    };
    let dword = |at: usize| {
        Some(u32::from_le_bytes(
            data.get(at..at.checked_add(4)?)?.try_into().ok()?,
        ))
    };
    if data.get(..2)? != b"MZ" {
        return None;
    }
    let pe = dword(0x3c)? as usize;
    if data.get(pe..pe.checked_add(4)?)? != b"PE\0\0" {
        return None;
    }
    let optional = pe.checked_add(24)?;
    if word(optional)? != 0x10b || word(pe + 20)? < 96 {
        return None;
    }
    let size = dword(optional + 56)?;
    let headers = dword(optional + 60)?;
    if size as usize != data.len() || dword(optional + 32)? < 0x1000 || headers > size {
        return None;
    }
    let count = usize::from(word(pe + 6)?);
    let table = optional.checked_add(usize::from(word(pe + 20)?))?;
    if count == 0 || table.checked_add(count.checked_mul(40)?)? > headers as usize {
        return None;
    }
    let mut backed = false;
    for i in 0..count {
        let at = table + i * 40;
        let virtual_size = dword(at + 8)?;
        let rva = dword(at + 12)?;
        let raw_size = dword(at + 16)?;
        let offset = dword(at + 20)?;
        if rva.checked_add(virtual_size.max(raw_size))? > size {
            return None;
        }
        if raw_size != 0 {
            if offset != rva || rva < headers {
                return None;
            }
            backed = true;
        }
    }
    backed.then_some(size)
}

#[derive(Debug, Clone, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct Import {
    pub dll: String,
    pub name: ImportName,
}

#[derive(Debug, Clone, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(untagged)]
pub enum ImportName {
    Name(String),
    Ordinal(u16),
}

#[derive(Debug, Clone, Serialize)]
pub struct Section {
    pub address: u32,
    pub virtual_size: u32,
    pub offset: u32,
    pub raw_size: u32,
    pub flags: u32,
}

#[derive(Debug)]
pub struct Image {
    data: Vec<u8>,
    pub base: u32,
    pub entry: u32,
    pub dll: bool,
    pub sections: Vec<Section>,
    pub imports: BTreeMap<u32, Import>,
    pub relocations: Vec<u32>,
    pub resource_strings: BTreeMap<(u32, u32), Vec<u8>>,
    headers_size: u32,
    flat_size: Option<u32>,
}

impl Image {
    pub fn file_sha256(&self) -> String {
        use sha2::{Digest, Sha256};
        format!("{:x}", Sha256::digest(&self.data))
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture(address: u32, data: Vec<u8>, relocations: Vec<u32>) -> Self {
        let size = data.len() as u32;
        Self {
            data,
            base: address,
            entry: address,
            dll: false,
            sections: vec![Section {
                address,
                virtual_size: size,
                offset: 0,
                raw_size: size,
                flags: 0x60000020,
            }],
            imports: BTreeMap::new(),
            relocations,
            resource_strings: BTreeMap::new(),
            headers_size: 0,
            flat_size: None,
        }
    }

    #[cfg(test)]
    pub(crate) fn fixture_memory_dump(address: u32, data: Vec<u8>) -> Self {
        let size = data.len() as u32;
        let mut image = Self::fixture(address, data, Vec::new());
        image.flat_size = Some(size);
        image
    }
    pub fn open(path: &Path) -> Result<Self> {
        Self::parse(fs::read(path).with_context(|| format!("Read {}", path.display()))?)
    }

    pub fn parse(data: Vec<u8>) -> Result<Self> {
        let flat_size = flat_image_size(&data);
        let pe = PE::parse(&data)?;
        ensure!(
            !pe.is_64 && pe.header.coff_header.machine == 0x14c,
            "Expected a Win32 x86 PE image"
        );
        let optional = pe
            .header
            .optional_header
            .context("Missing PE optional header")?;
        let base = u32::try_from(pe.image_base)?;
        let entry = base
            .checked_add(pe.entry as u32)
            .context("PE entry overflow")?;
        let sections = pe
            .sections
            .iter()
            .map(|s| {
                Ok(Section {
                    address: base
                        .checked_add(s.virtual_address)
                        .context("PE section address overflow")?,
                    virtual_size: s.virtual_size,
                    offset: s.pointer_to_raw_data,
                    raw_size: s.size_of_raw_data,
                    flags: s.characteristics,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let imports = pe
            .imports
            .iter()
            .map(|i| {
                Ok((
                    base.checked_add(i.offset as u32)
                        .context("Import address overflow")?,
                    Import {
                        dll: i.dll.to_lowercase(),
                        name: if i.rva == 0 {
                            ImportName::Ordinal(i.ordinal)
                        } else {
                            ImportName::Name(i.name.to_string())
                        },
                    },
                ))
            })
            .collect::<Result<_>>()?;
        let relocation_directory = optional
            .data_directories
            .get_base_relocation_table()
            .copied();
        let dll = pe.is_lib;
        let mut image = Self {
            data,
            base,
            entry,
            dll,
            sections,
            imports,
            relocations: Vec::new(),
            resource_strings: BTreeMap::new(),
            headers_size: optional.windows_fields.size_of_headers,
            flat_size,
        };
        if let Some(directory) = relocation_directory
            && directory.size != 0
        {
            let address = base
                .checked_add(directory.virtual_address)
                .context("Relocation directory overflow")?;
            image.relocations =
                read_relocations(base, image.read_exact(address, directory.size as usize)?)?;
        }
        // Malformed resources cannot prove an operand identity, but do not
        // prevent ordinary code inspection of an otherwise readable image.
        image.resource_strings =
            super::resources::string_tables(&image.data, &image).unwrap_or_default();
        Ok(image)
    }

    pub fn section(&self, address: u32) -> Option<&Section> {
        self.sections.iter().find(|s| {
            address >= s.address
                && u64::from(address)
                    < u64::from(s.address) + u64::from(s.virtual_size.max(s.raw_size))
        })
    }

    pub fn is_memory_dump(&self) -> bool {
        self.flat_size.is_some()
    }

    /// Return available file-backed bytes without fabricating zeroed storage.
    pub fn read(&self, address: u32, size: usize) -> &[u8] {
        if let Some(limit) = self.flat_size {
            let Some(rva) = address.checked_sub(self.base).filter(|&rva| rva < limit) else {
                return &[];
            };
            let offset = rva as usize;
            return &self.data[offset..offset + size.min(limit as usize - offset)];
        }
        let (offset, available) = if let Some(section) = self.section(address) {
            let displacement = (address - section.address) as usize;
            (
                section.offset as usize + displacement,
                (section.raw_size as usize).saturating_sub(displacement),
            )
        } else if address >= self.base && address - self.base < self.headers_size {
            (
                (address - self.base) as usize,
                (self.headers_size - (address - self.base)) as usize,
            )
        } else {
            return &[];
        };
        if offset >= self.data.len() {
            return &[];
        }
        &self.data[offset..offset + size.min(available).min(self.data.len() - offset)]
    }

    pub fn read_exact(&self, address: u32, size: usize) -> Result<&[u8]> {
        let data = self.read(address, size);
        ensure!(
            data.len() == size,
            "Truncated image read at {address:#x}: wanted {size}, found {}",
            data.len()
        );
        Ok(data)
    }

    pub fn u32(&self, address: u32) -> Option<u32> {
        self.read(address, 4)
            .try_into()
            .ok()
            .map(u32::from_le_bytes)
    }

    pub fn relocated(&self, address: u32) -> bool {
        self.relocations.binary_search(&address).is_ok()
    }

    /// A relocation proves a pointer field in ordinary images. Complete memory
    /// dumps can lose that table; an in-image value is only a pointer candidate
    /// there, and callers must still validate the surrounding record or use.
    pub fn absolute_pointer(&self, address: u32) -> bool {
        self.relocated(address)
            || self.is_memory_dump()
                && self.relocations.is_empty()
                && self
                    .u32(address)
                    .is_some_and(|target| !self.read(target, 1).is_empty())
    }

    pub fn fixups(&self, address: u32, size: usize) -> &[u32] {
        let start = self.relocations.partition_point(|a| *a < address);
        let end = self.relocations[start..]
            .partition_point(|a| u64::from(*a) < u64::from(address).saturating_add(size as u64));
        &self.relocations[start..start + end]
    }

    pub fn has_relocation(&self, address: u32, size: usize) -> bool {
        !self.fixups(address, size).is_empty()
    }

    pub fn constant_storage(&self, address: u32, executable: bool) -> bool {
        self.section(address)
            .is_some_and(|s| s.flags & 0x80000000 == 0 || executable && s.flags & 0x20000000 != 0)
    }

    pub fn imported_target(&self, address: u32) -> Option<&Import> {
        let raw = self.read(address, 6);
        if raw.len() == 6 && raw[..2] == [0xff, 0x25] {
            self.imports
                .get(&u32::from_le_bytes(raw[2..].try_into().unwrap()))
        } else {
            None
        }
    }

    pub fn classes(&self) -> BTreeMap<u32, Class> {
        let mut classes = BTreeMap::new();
        let mut candidates: BTreeSet<u32> = self.relocations.iter().copied().collect();
        // Delphi VMTs identify themselves at offset -76. This is independent
        // evidence when a NoCD dump has discarded its relocation directory.
        let ranges = if let Some(size) = self.flat_size {
            vec![(self.base, size)]
        } else {
            self.sections
                .iter()
                .map(|s| (s.address, s.raw_size))
                .collect()
        };
        for (address, size) in ranges {
            let bytes = self.read(address, size as usize);
            let first = ((4 - address % 4) % 4) as usize;
            for offset in (first..bytes.len().saturating_sub(75)).step_by(4) {
                let Some(cell) = address.checked_add(offset as u32) else {
                    continue;
                };
                if u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
                    == cell.saturating_add(76)
                {
                    candidates.insert(cell);
                }
            }
        }
        for cell in candidates {
            let Some(vmt) = cell.checked_add(76) else {
                continue;
            };
            if cell % 4 != 0 || self.u32(cell) != Some(vmt) {
                continue;
            }
            let Some(size) = self.u32(cell + 36).filter(|s| (4..0x80000000).contains(s)) else {
                continue;
            };
            let Some(name_address) = self.u32(cell + 32) else {
                continue;
            };
            let Some(&length) = self.read(name_address, 1).first() else {
                continue;
            };
            let name = self.read(name_address.saturating_add(1), length as usize);
            if name.len() != length as usize
                || name.is_empty()
                || !(name[0].is_ascii_alphabetic() || name[0] == b'_')
                || !name.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
            {
                continue;
            }
            let parent = self
                .u32(cell + 40)
                .filter(|p| *p != 0)
                .and_then(|p| self.u32(p));
            classes.insert(
                vmt,
                Class {
                    vmt,
                    name: String::from_utf8(name.to_vec()).unwrap(),
                    size,
                    parent,
                },
            );
        }
        classes
    }
}

#[derive(Debug, Serialize)]
pub struct Class {
    pub vmt: u32,
    pub name: String,
    pub size: u32,
    pub parent: Option<u32>,
}

fn read_relocations(base: u32, data: &[u8]) -> Result<Vec<u32>> {
    let mut result = Vec::new();
    let mut offset = 0;
    while offset + 8 <= data.len() {
        let page = u32::from_le_bytes(data[offset..offset + 4].try_into()?);
        let size = u32::from_le_bytes(data[offset + 4..offset + 8].try_into()?) as usize;
        if size == 0 {
            break;
        }
        if size < 8 || !size.is_multiple_of(2) || size > data.len() - offset {
            bail!("Malformed PE relocation block")
        }
        for entry in data[offset + 8..offset + size]
            .as_chunks::<2>()
            .0
            .iter()
            .map(|b| u16::from_le_bytes(*b))
        {
            if entry >> 12 == 3 {
                result.push(
                    base.checked_add(page)
                        .and_then(|a| a.checked_add(u32::from(entry & 0xfff)))
                        .context("Relocation address overflow")?,
                );
            }
        }
        offset += size;
    }
    result.sort_unstable();
    result.dedup();
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn flat_pe() -> Vec<u8> {
        let mut data = vec![0; 0x4000];
        data[..2].copy_from_slice(b"MZ");
        data[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        data[0x84..0x86].copy_from_slice(&0x14cu16.to_le_bytes());
        data[0x86..0x88].copy_from_slice(&2u16.to_le_bytes());
        data[0x94..0x96].copy_from_slice(&224u16.to_le_bytes());
        let optional = 0x98;
        data[optional..optional + 2].copy_from_slice(&0x10bu16.to_le_bytes());
        for (offset, value) in [
            (16, 0x1000u32),
            (28, 0x400000),
            (32, 0x1000),
            (36, 0x200),
            (56, 0x4000),
            (60, 0x400),
            (92, 16),
        ] {
            data[optional + offset..optional + offset + 4].copy_from_slice(&value.to_le_bytes());
        }
        let table = optional + 224;
        for (index, rva, size) in [(0, 0x1000u32, 0x80u32), (1, 0x3000, 0x100)] {
            let section = table + index * 40;
            data[section..section + 4].copy_from_slice(b"CODE");
            for (offset, value) in [
                (8, if index == 0 { size } else { 0x1000 }),
                (12, rva),
                (16, size),
                (20, rva),
                (36, 0x60000020),
            ] {
                data[section + offset..section + offset + 4].copy_from_slice(&value.to_le_bytes());
            }
        }
        data
    }

    #[test]
    fn complete_memory_dump_reads_existing_gap_and_tail_bytes() -> Result<()> {
        let mut data = flat_pe();
        data[0x107e..0x1084].copy_from_slice(&[1, 2, 3, 4, 5, 6]);
        data[0x3100..0x3103].copy_from_slice(&[0x31, 0xc0, 0xc3]);
        let image = Image::parse(data)?;
        assert!(image.is_memory_dump());
        assert_eq!(image.read_exact(0x40107e, 6)?, &[1, 2, 3, 4, 5, 6]);
        assert_eq!(image.read_exact(0x403100, 3)?, &[0x31, 0xc0, 0xc3]);
        assert_eq!(image.read(0x403fff, 8).len(), 1);
        assert!(image.read(0x3fffff, 1).is_empty());
        assert!(image.read(0x404000, 1).is_empty());
        // Backing bytes do not invent section membership or permissions.
        assert!(image.section(0x401080).is_none());
        assert!(!image.constant_storage(0x401080, true));
        Ok(())
    }

    #[test]
    fn partial_and_disk_layout_images_do_not_acquire_gap_backing() -> Result<()> {
        let mut data = flat_pe();
        data.pop();
        let image = Image::parse(data)?;
        assert!(!image.is_memory_dump());
        assert!(image.read(0x401080, 1).is_empty());
        assert!(image.read(0x403100, 1).is_empty());
        let mut data = flat_pe();
        data[0x98 + 224 + 20..0x98 + 224 + 24].copy_from_slice(&0x400u32.to_le_bytes());
        let image = Image::parse(data)?;
        assert!(!image.is_memory_dump());
        assert!(image.read(0x401080, 1).is_empty());
        Ok(())
    }

    #[test]
    fn vmt_self_pointer_recovers_class_without_relocations() {
        let mut data = vec![0; 256];
        data[..4].copy_from_slice(&0x40104cu32.to_le_bytes());
        data[32..36].copy_from_slice(&0x401080u32.to_le_bytes());
        data[36..40].copy_from_slice(&8u32.to_le_bytes());
        data[128..137].copy_from_slice(b"\x08TExample");
        let image = Image::fixture(0x401000, data.clone(), vec![]);
        assert_eq!(image.classes()[&0x40104c].name, "TExample");
        data[36..40].fill(0);
        assert!(Image::fixture(0x401000, data, vec![]).classes().is_empty());
    }

    #[test]
    fn memory_dump_pointer_candidates_remain_bounded_and_opt_in() {
        let mut data = vec![0; 16];
        data[..4].copy_from_slice(&0x40100fu32.to_le_bytes());
        data[4..8].copy_from_slice(&0x401010u32.to_le_bytes());
        data[8..12].copy_from_slice(&0x400fffu32.to_le_bytes());
        let image = Image::fixture_memory_dump(0x401000, data.clone());
        assert!(image.absolute_pointer(0x401000));
        for site in [0x401004, 0x401008, 0x40100c, 0x40100e] {
            assert!(!image.absolute_pointer(site));
        }
        assert!(!Image::fixture(0x401000, data, vec![]).absolute_pointer(0x401000));
    }

    #[test]
    fn relocation_validation() -> Result<()> {
        let mut block = Vec::new();
        block.extend(0x1000u32.to_le_bytes());
        block.extend(12u32.to_le_bytes());
        block.extend(0x3020u16.to_le_bytes());
        block.extend(0x0024u16.to_le_bytes());
        assert_eq!(read_relocations(0x400000, &block)?, vec![0x401020]);
        assert!(read_relocations(0x400000, &block[..10]).is_err());
        block[4] = 7;
        assert!(read_relocations(0x400000, &block).is_err());
        Ok(())
    }
}
