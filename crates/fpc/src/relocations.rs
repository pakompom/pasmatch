//! Validate an initialized object once, then use the same relocation fields for
//! literal, metadata, and linked-interval proofs.
use super::*;

pub(super) struct Field<'a> {
    pub offset: usize,
    pub symbol: &'a Symbol,
    pub addend: u32,
}

pub(super) struct Initializer<'a> {
    pub bytes: &'a [u8],
    pub fields: Vec<Field<'a>>,
}

impl<'a> Initializer<'a> {
    pub fn read(image: &'a Image, start: Location, size: u32) -> Option<Self> {
        let bytes = image.read(start, size)?;
        let end = start.1.checked_add(size)?;
        let mut previous = 0;
        let mut fields = Vec::new();
        for (&(_, at), relocation) in image
            .relocations
            .range((start.0, start.1.saturating_sub(3))..(start.0, end))
        {
            let offset = usize::try_from(at.checked_sub(start.1)?).ok()?;
            if relocation.r_type != R_386_32 || offset < previous {
                return None;
            }
            let value = word(bytes.get(offset..offset.checked_add(4)?)?);
            fields.push(Field {
                offset,
                symbol: image.symbols.get(relocation.r_sym)?,
                addend: relocation.r_addend.map_or(value, |a| a as u32),
            });
            previous = offset + 4;
        }
        Some(Self { bytes, fields })
    }

    pub fn verify_pair(
        &self,
        linked: &[u8],
        native: &[u8],
        mut pointer: impl FnMut(&Field<'_>, u32, u32) -> Option<()>,
    ) -> Option<()> {
        self.verify(linked, |_, _| Some(()))?;
        self.verify(native, |f, n| pointer(f, word(&linked[f.offset..]), n))
    }

    /// Every byte outside an explicit relocation must match the object. The
    /// caller supplies evidence for pointer identity, never a byte mask.
    pub fn verify(
        &self,
        original: &[u8],
        mut pointer: impl FnMut(&Field<'_>, u32) -> Option<()>,
    ) -> Option<()> {
        if original.len() != self.bytes.len() {
            return None;
        }
        let mut previous = 0;
        for field in &self.fields {
            if self.bytes[previous..field.offset] != original[previous..field.offset] {
                return None;
            }
            pointer(field, word(&original[field.offset..]))?;
            previous = field.offset + 4;
        }
        (self.bytes[previous..] == original[previous..]).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn initializer_rejects_crossing_overlapping_and_unsupported_relocations() {
        let mut image = Image::fixture(&[], &[1; 12], 0);
        let symbol = image.fixture_symbol("TARGET", sym::STT_OBJECT, (2, 0), 12);
        let relocation = Reloc {
            r_type: R_386_32,
            r_sym: symbol,
            ..Default::default()
        };
        for at in [1, 3, 9] {
            image.relocations.clear();
            image.relocations.insert((2, at), relocation);
            assert!(Initializer::read(&image, (2, 4), 8).is_none());
        }
        image.relocations.clear();
        image.relocations.insert((2, 4), relocation);
        image.relocations.insert((2, 7), relocation);
        assert!(Initializer::read(&image, (2, 4), 8).is_none());
        image.relocations.clear();
        image.relocations.insert(
            (2, 4),
            Reloc {
                r_type: R_386_PC32,
                ..relocation
            },
        );
        assert!(Initializer::read(&image, (2, 4), 8).is_none());
    }

    #[test]
    fn initializer_checks_all_bytes_and_requires_each_pointer() {
        let mut image = Image::fixture(&[], &[1, 2, 3, 4, 0, 0, 0, 0, 9], 0);
        let symbol = image.fixture_symbol("TARGET", sym::STT_OBJECT, (2, 0), 9);
        image.relocations.insert(
            (2, 4),
            Reloc {
                r_type: R_386_32,
                r_sym: symbol,
                r_addend: Some(2),
                ..Default::default()
            },
        );
        let input = Initializer::read(&image, (2, 0), 9).unwrap();
        let mut bytes = [1, 2, 3, 4, 12, 0, 0, 0, 9];
        let verify = |field: &Field<'_>, address| {
            (field.symbol.name == "TARGET" && field.addend == 2 && address == 12).then_some(())
        };
        assert!(input.verify(&bytes, verify).is_some());
        assert!(input.verify(&bytes, |_, _| None).is_none());
        for at in [0, 4, 8] {
            bytes[at] ^= 1;
            assert!(input.verify(&bytes, verify).is_none());
            bytes[at] ^= 1;
        }
    }
}
