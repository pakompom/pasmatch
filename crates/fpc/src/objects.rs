//! Smartlink object bounds and standalone typed-constant initializers.
use super::*;

pub(super) fn cell<'a>(image: &'a Image, symbol: &Symbol) -> Option<&'a Symbol> {
    let loc = symbol.location?;
    if loc.1 != 0 || !matches!(symbol.kind, sym::STT_SECTION | sym::STT_OBJECT) {
        return None;
    }
    let (section, _) = image.section(loc);
    let label = section
        .strip_prefix(".bss.n_")
        .or_else(|| section.strip_prefix(".data.n_"))?;
    let mut vars = image
        .aliases(loc)
        .filter(|s| s.kind == sym::STT_OBJECT && s.size != 0);
    let var = vars.next()?;
    (vars.next().is_none()
        && (var.name.starts_with("U_$") || var.name.starts_with("TC_$"))
        && var.name.eq_ignore_ascii_case(label))
    .then_some(var)
}

// FPC static string data starts with the code page, character width,
// reference count and character count. A terminator has the full element width.
pub(super) fn string_record(bytes: &[u8]) -> Option<&[u8]> {
    let header = bytes.get(..12)?;
    let width: usize = match header[..4] {
        [_, _, 1, 0] => 1,
        [0xb0, 4, 2, 0] => 2, // FPC's UTF-16 code page (1200).
        _ => return None,
    };
    if word(&header[4..]) != u32::MAX {
        return None;
    }
    let length = (word(&header[8..]) as usize).checked_mul(width)?;
    let payload_end = 12usize.checked_add(length)?;
    let record = bytes.get(..payload_end.checked_add(width)?)?;
    record[payload_end..]
        .iter()
        .all(|&b| b == 0)
        .then_some(record)
}

/// Read every relocation in an initializer. Recognize pointers to complete
/// smartlinked string literals. Other kinds of pointers need their own binding.
pub(super) fn string_fields(
    image: &Image,
    loc: Location,
    size: u32,
) -> Option<Vec<(usize, &[u8])>> {
    let mut fields = Vec::new();
    for field in relocations::Initializer::read(image, loc, size)?.fields {
        let (s, offset) = field.symbol.location?;
        let (section, total) = image.section((s, 0));
        if offset.checked_add(field.addend)? != 12
            || !image.readonly_data((s, 0))
            || !section.starts_with(".rodata.n_")
            || !numbered_literal(section)
        {
            return None;
        }
        let record = string_record(image.read((s, 0), total)?)?;
        if image.has_fixup((s, 0), record.len() as u32) {
            return None;
        }
        fields.push((field.offset, record));
    }
    Some(fields)
}

pub(super) fn equal_initializer(
    native: &Image,
    original: &[u8],
    input: &[u8],
    strings: &[(usize, &[u8])],
) -> bool {
    if original.len() != input.len() {
        return false;
    }
    let mut from = 0;
    for &(field, record) in strings {
        if input[from..field] != original[from..field] {
            return false;
        }
        let Some(head) = word(&original[field..])
            .checked_sub(12)
            .and_then(|a| native.location(a))
        else {
            return false;
        };
        if !native.readonly_data(head)
            || native.has_fixup(head, record.len() as u32)
            || native.read(head, record.len() as u32) != Some(record)
        {
            return false;
        }
        from = field + 4;
    }
    input[from..] == original[from..]
}

/// A typed constant in its own smartlink section retains its declared size.
/// Search for its entire initializer independently of the code that refers to it.
pub(super) fn constant_tables<'a>(
    native: &Image,
    defs: &graph::Definitions<'a>,
) -> graph::Candidates<'a> {
    struct Table<'a> {
        object: graph::Object<'a>,
        bytes: &'a [u8],
        strings: Vec<(usize, &'a [u8])>,
        key_offset: usize,
        found: Vec<u32>,
    }
    let mut tables = Vec::new();
    let mut keys = std::collections::HashMap::<u32, Vec<usize>>::new();
    let mut string_keys = std::collections::HashMap::<&[u8], Vec<usize>>::new();
    for (&name, &object) in defs {
        let graph::Object {
            image,
            symbol,
            start,
        } = object;
        if !name.starts_with("TC_$")
            || symbol.size < 16
            || !image.writable_storage(start, false)
            || cell(image, symbol).is_none()
        {
            continue;
        }
        let Some(bytes) = image.read(start, symbol.size) else {
            continue;
        };
        let Some(strings) = string_fields(image, start, symbol.size) else {
            continue;
        };
        let key_offset = if let Some(&(off, record)) = strings.first() {
            string_keys.entry(record).or_default().push(tables.len());
            off
        } else {
            // Uniform words occur throughout alignment and empty storage.
            let Some((off, key)) = bytes
                .windows(4)
                .enumerate()
                .find(|(_, w)| w[1..].iter().any(|b| *b != w[0]))
            else {
                continue;
            };
            keys.entry(word(key)).or_default().push(tables.len());
            off
        };
        tables.push(Table {
            object,
            bytes,
            strings,
            key_offset,
            found: Vec::new(),
        });
    }
    if !string_keys.is_empty() {
        for (s, data) in native
            .program_bytes()
            .filter(|(s, _)| native.readonly_data((*s, 0)))
        {
            for (off, w) in data.windows(8).enumerate() {
                if !matches!(w[2], 1 | 2) || w[3..8] != [0, 255, 255, 255, 255] {
                    continue;
                }
                let Some(record) = string_record(&data[off..]) else {
                    continue;
                };
                if let Some(indices) = string_keys.get(record)
                    && !native.has_fixup((s, off as u32), record.len() as u32)
                {
                    keys.entry(native.address((s, off as u32 + 12)))
                        .or_default()
                        .extend(indices);
                }
            }
        }
    }
    for (section, data) in native.program_bytes().filter(|(s, _)| {
        native.section((*s, 0)).0 == ".data" && native.writable_storage((*s, 0), false)
    }) {
        for (off, key) in data.windows(4).enumerate() {
            let Some(indices) = keys.get(&word(key)) else {
                continue;
            };
            for &i in indices {
                let t = &mut tables[i];
                let Some(start) = off.checked_sub(t.key_offset) else {
                    continue;
                };
                let address = native.address((section, start as u32));
                let Some(original) = data.get(start..start + t.bytes.len()) else {
                    continue;
                };
                let occurrences = &mut t.found;
                if occurrences.len() >= 2 {
                    continue;
                }
                if equal_initializer(native, original, t.bytes, &t.strings) {
                    occurrences.push(address);
                }
            }
        }
    }
    // Graph publication checks every proposed range for overlap together.
    tables
        .into_iter()
        .filter_map(|table| {
            let [address] = *table.found.as_slice() else {
                return None;
            };
            let obj = table.object;
            let loc = native.location(address)?;
            (obj.fits(native, loc)
                && !native.names.contains_key(&obj.symbol.name)
                && !overlaps_named_data(native, loc, obj.symbol.size))
            .then(|| (obj.symbol.name.as_str(), BTreeSet::from([loc])))
        })
        .collect()
}

pub(super) fn overlaps_named_data(image: &Image, loc: Location, size: u32) -> bool {
    let end = loc.1.saturating_add(size);
    image.at.range((loc.0, 0)..(loc.0, end)).any(|(&start, _)| {
        image.aliases(start).any(|s| {
            s.kind == sym::STT_OBJECT
                && (start.1 >= loc.1 || start.1.saturating_add(s.size) > loc.1)
        })
    })
}
