//! Published method names in classic Win32 Delphi VMTs.

use super::image::{Class, Image};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Method {
    /// Empty when the class has no tkClass type information.
    pub unit: String,
    pub class: String,
    pub name: String,
    pub address: u32,
}

fn short_string(bytes: &[u8]) -> Option<&str> {
    let (&length, text) = bytes.split_first()?;
    let name = text.get(..usize::from(length))?;
    std::str::from_utf8(name).ok().filter(|s| s.is_ascii())
}

fn unit_name(image: &Image, vmt: u32) -> Option<&str> {
    let info = image.u32(vmt.checked_sub(60)?)?;
    if info == 0 {
        return Some("");
    }
    let data = image.read(info, usize::MAX);
    if *data.first()? != 7 {
        return Some("");
    }
    // tkClass, type name, class pointer, parent type pointer, property count.
    let offset = 2 + usize::from(*data.get(1)?) + 4 + 4 + 2;
    short_string(data.get(offset..)?)
}

fn class_methods(image: &Image, class: &Class) -> Option<Vec<Method>> {
    let table = image.u32(class.vmt.checked_sub(52)?)?;
    if table == 0 {
        return None;
    }
    let unit = unit_name(image, class.vmt)?;
    let (count, mut rows) = image.read(table, usize::MAX).split_first_chunk::<2>()?;
    let mut methods = Vec::new();
    for _ in 0..u16::from_le_bytes(*count) {
        // The size includes its own word and any signature following the name.
        let size = u16::from_le_bytes(*rows.first_chunk::<2>()?);
        let (record, rest) = rows.split_at_checked(usize::from(size))?;
        let address = u32::from_le_bytes(record.get(2..6)?.try_into().ok()?);
        let name = short_string(record.get(6..)?)?;
        methods.push(Method {
            unit: unit.to_owned(),
            class: class.name.clone(),
            name: name.to_owned(),
            address,
        });
        rows = rest;
    }
    Some(methods)
}

/// Read each class's own entries in VMT and method-table order. A truncated
/// table invalidates only that class, including any prefix already decoded.
pub fn methods(image: &Image) -> Vec<Method> {
    let mut result = Vec::new();
    for class in image.classes().values() {
        if let Some(entries) = class_methods(image, class) {
            result.extend(entries);
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: u32 = 0x401000;

    fn fixture() -> Vec<u8> {
        let mut data = vec![0; 0xa0];
        data[..4].copy_from_slice(&(BASE + 76).to_le_bytes());
        data[16..20].copy_from_slice(&(BASE + 0x70).to_le_bytes());
        data[24..28].copy_from_slice(&(BASE + 0xa0).to_le_bytes());
        data[32..36].copy_from_slice(&(BASE + 0x71).to_le_bytes());
        data[36..40].copy_from_slice(&12u32.to_le_bytes());
        data[0x70..0x77].copy_from_slice(b"\x07\x05TView");
        data[0x81..0x86].copy_from_slice(b"\x04Main");
        data.extend_from_slice(&2u16.to_le_bytes());
        data.extend_from_slice(&14u16.to_le_bytes());
        data.extend_from_slice(&(BASE + 0x50).to_le_bytes());
        data.extend_from_slice(b"\x05Click\xaa\xbb");
        data.extend_from_slice(&11u16.to_le_bytes());
        data.extend_from_slice(&(BASE + 0x58).to_le_bytes());
        data.extend_from_slice(b"\x04Open");
        data
    }

    #[test]
    fn reads_class_unit_and_variable_length_method_records() {
        let image = Image::fixture(BASE, fixture(), vec![BASE]);
        let entries = methods(&image);
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[0].class, "TView");
        assert_eq!(entries[0].unit, "Main");
        assert_eq!(entries[0].name, "Click");
        assert_eq!(entries[0].address, BASE + 0x50);
        assert_eq!(entries[1].name, "Open");
        assert_eq!(entries[1].address, BASE + 0x58);
    }

    #[test]
    fn keeps_methods_without_class_type_info() {
        let mut data = fixture();
        data[16..20].fill(0);
        let entries = methods(&Image::fixture(BASE, data, vec![]));
        assert_eq!(entries.len(), 2);
        assert!(entries[0].unit.is_empty());
    }

    #[test]
    fn rejects_truncated_tables_and_names_that_cross_record_boundaries() {
        let mut data = fixture();
        data.pop();
        assert!(methods(&Image::fixture(BASE, data, vec![])).is_empty());

        let mut data = fixture();
        data[0xa2..0xa4].copy_from_slice(&10u16.to_le_bytes());
        assert!(methods(&Image::fixture(BASE, data, vec![])).is_empty());
    }
}
