use super::*;
use crate::matching::value::ResourceString;
use sha2::{Digest, Sha256};

#[cfg(test)]
mod constant_graph_tests {
    use super::*;

    fn image(base: u32, target: u32, byte: u8, relocate: bool) -> Image {
        let mut data = vec![0; 48];
        data[16..20].copy_from_slice(&(base + target).to_le_bytes());
        data[32] = byte;
        Image::fixture(
            base,
            data,
            if relocate {
                vec![base + 16]
            } else {
                Vec::new()
            },
        )
    }

    #[test]
    fn constant_graph_requires_bound_targets_and_checks_their_contents() {
        let native = image(0x1000, 32, 7, true);
        for (target, byte, relocate, expected) in [
            (32, 7, true, true),
            (32, 8, true, false),
            (36, 7, true, false),
            (32, 7, false, false),
            (16, 7, true, false),
        ] {
            let linked = image(0x2000, target, byte, relocate);
            let mut symbols = Symbols::fixture(&native, &linked);
            symbols
                .linked
                .extend([(0x2010, 0x1010), (0x2020, 0x1020), (0x2024, 0x1024)]);
            for (side, base) in [(0, 0x1000), (1, 0x2000)] {
                symbols.states[side].constants.extend([
                    (base + 16, 4),
                    (base + 32, 4),
                    (base + 36, 4),
                ]);
            }
            let original = symbols.constant_identity(0, 0x1010, 4, 0).unwrap();
            assert_eq!(
                symbols.constant_identity(1, 0x2010, 4, 0) == Some(original),
                expected
            );
        }
        let cycle = image(0x1000, 16, 0, true);
        let mut symbols = Symbols::fixture(&cycle, &cycle);
        symbols.states[0].constants.insert(0x1010, 4);
        assert_eq!(symbols.constant_identity(0, 0x1010, 4, 0), None);
    }
}

#[cfg(test)]
mod guid_pointer_tests {
    use super::*;
    use crate::{
        matching::{self, ExactBody, symbols::Evidence},
        native::{image::Image, x86::Decoder},
    };

    const GUID: [u8; 16] = [
        0x12, 0x34, 0x56, 0x78, 0x03, 0x04, 0xfa, 0xcd, 0x23, 0x45, 0x13, 0x37, 0x80, 0x2a, 0x80,
        0x7f,
    ];

    fn image(base: u32, target: u32, relocated: bool, changed: bool) -> Image {
        let mut bytes = vec![0xA1];
        bytes.extend((base + 0x10).to_le_bytes());
        bytes.push(0xc3);
        bytes.resize(0x10, 0);
        bytes.extend((base + target).to_le_bytes());
        bytes.resize(0x20, 0);
        bytes.extend(GUID);
        if changed {
            bytes[0x2f] ^= 0x80;
        }
        bytes.resize(0x40, 0);
        bytes.extend(GUID);
        let mut relocations = vec![base + 1];
        if relocated {
            relocations.push(base + 0x10);
        }
        Image::fixture(base, bytes, relocations)
    }

    #[test]
    fn guid_pointer_checks_relocation_declared_target_and_complete_payload() -> anyhow::Result<()> {
        let native = image(0x1000, 0x20, true, false);
        let decoder = Decoder::new()?;
        for (target, relocated, changed, expected) in [
            (0x20, true, false, true),
            (0x40, true, false, false),
            (0x20, false, false, false),
            (0x20, true, true, false),
        ] {
            let linked = image(0x2000, target, relocated, changed);
            let mut evidence = Evidence::default();
            evidence.constant_layouts.insert(
                0x1010,
                Some(BTreeMap::from([(
                    0,
                    ConstantPointer::Guid {
                        target: 0x1020,
                        bytes: GUID,
                    },
                )])),
            );
            let mut symbols = Symbols {
                evidence,
                linked: BTreeMap::from([(0x2010, 0x1010), (0x2020, 0x1020), (0x2040, 0x1040)]),
                ..Symbols::fixture(&native, &linked)
            };
            symbols.states[0].constants.insert(0x1010, 4);
            symbols.states[1].constants.insert(0x2010, 4);
            let body =
                matching::function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, false)?;
            let proof = ExactBody::from_function(&body)
                .expect("source type and address prove the original cell");
            assert_eq!(
                proof
                    .compare("GUID loader", 0x1000, 0x2000, 0x2006, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod record_constant_tests {
    use super::*;

    fn image(base: u32, flags: u8, text: &[u8; 5], dll: &str, relocations: &[u32]) -> Image {
        let mut raw = vec![0; 0x70];
        raw[0x10] = flags;
        raw[0x14..0x18].copy_from_slice(&(base + 0x40).to_le_bytes());
        raw[0x18..0x1c].copy_from_slice(&(base + 0x50).to_le_bytes());
        raw[0x40..0x42].copy_from_slice(&[0xff, 0x25]);
        raw[0x42..0x46].copy_from_slice(&(base + 0x60).to_le_bytes());
        raw[0x50..0x55].copy_from_slice(text);
        let mut image = Image::fixture(base, raw, relocations.iter().map(|r| base + r).collect());
        image.imports.insert(
            base + 0x60,
            Import {
                dll: dll.into(),
                name: ImportName::Name("DispatchA".into()),
            },
        );
        image
    }

    #[test]
    fn record_array_requires_the_declared_stride_and_every_row() {
        let fields = vec![crate::pascal::model::Field {
            name: "Semantic".into(),
            typ: "PAnsiChar".into(),
            offset: Some(4),
            ..Default::default()
        }];
        let initializer = "((Semantic: 'POSITION'), (Semantic: 'COLOR'))";
        let slots = record_pointer_fields(&fields, initializer, Some((2, 12))).unwrap();
        assert_eq!(
            slots.get(&4),
            Some(&ConstantPointer::AnsiLiteral(b"POSITION\0".into()))
        );
        assert_eq!(
            slots.get(&16),
            Some(&ConstantPointer::AnsiLiteral(b"COLOR\0".into()))
        );
        assert!(record_pointer_fields(&fields, initializer, Some((1, 12))).is_none());
        assert!(record_pointer_fields(&fields, initializer, Some((2, 4))).is_none());
        assert!(
            record_pointer_fields(&fields, "((Semantic: 'A'), (Other: 'B'))", Some((2, 12)))
                .is_none()
        );
    }

    #[test]
    fn record_initializer_verifies_all_relocations_literals_and_scalar_bytes() -> Result<()> {
        use serde_json::json;
        let layout: Vec<crate::pascal::model::Field> = serde_json::from_value(json!([
            {"name":"Flags","type":"Integer","offset":0},
            {"name":"Handler","type":"Pointer","offset":4},
            {"name":"Name","type":"PChar","offset":8}
        ]))?;
        let native = image(0x1000, 1, b"Name\0", "GUI", &[0x14, 0x18, 0x42]);
        let decoder = Decoder::new()?;
        for (flags, text, dll, relocations, expected) in [
            (1, b"Name\0", "GUI", &[0x14, 0x18, 0x42][..], true),
            (2, b"Name\0", "GUI", &[0x14, 0x18, 0x42], false),
            (1, b"NaMe\0", "GUI", &[0x14, 0x18, 0x42], false),
            (1, b"Name!", "GUI", &[0x14, 0x18, 0x42], false),
            (1, b"Name\0", "OTHER", &[0x14, 0x18, 0x42], false),
            (1, b"Name\0", "GUI", &[0x14, 0x18], false),
            (1, b"Name\0", "GUI", &[0x14, 0x42], false),
            (1, b"Name\0", "GUI", &[0x18, 0x42], false),
            (1, b"Name\0", "GUI", &[0x10, 0x14, 0x18, 0x42], false),
            (1, b"Name\0", "GUI", &[0x14, 0x18, 0x42, 0x51], false),
        ] {
            let linked = image(0x2000, flags, text, dll, relocations);
            let mut e = Evidence::default();
            e.sizes.insert(0x1010, 12);
            e.constants.insert(0x1010, 12);
            e.names.insert(0x1010, "Fixture.Settings".into());
            e.aliases.insert(key("Fixture.Settings"), [0x1010].into());
            let slots = record_pointer_fields(
                &layout,
                "(Flags: 1; Handler: @Dispatch; Name: 'Name')",
                None,
            )
            .unwrap();
            e.constant_layouts.insert(0x1010, Some(slots));
            let map = [
                Symbol {
                    address: 0x2010,
                    section: 2,
                    name: "Fixture.Settings".into(),
                },
                Symbol {
                    address: 0x2040,
                    section: 1,
                    name: "Dispatch".into(),
                },
            ];
            let mut symbols = Symbols::from_evidence(&native, &linked, &map, &decoder, e)?;
            for (field, width) in [(0, 0), (4, 4), (8, 4)] {
                let original = symbols
                    .identity(0, 0x1010 + field, width, true, 0)
                    .expect("complete native record");
                assert_eq!(
                    symbols.identity(1, 0x2010 + field, width, true, 0) == Some(original),
                    expected
                );
            }
            symbols.link_names.insert(0x2040, "AnotherAlias".into());
            assert!(symbols.identity(1, 0x2010, 0, true, 0).is_none());
        }
        Ok(())
    }
}

#[cfg(test)]
mod procedure_array_tests {
    use super::*;

    fn image(base: u32, parameter: &[u8; 6], flags: u8, convention: u8, relocate: bool) -> Image {
        let mut bytes = vec![0x8b, 0x15]; // mov edx, [array_type]
        bytes.extend((base + 0x20).to_le_bytes());
        bytes.push(0xc3);
        bytes.resize(0x20, 0);
        bytes.extend((base + 0x24).to_le_bytes());
        bytes.extend([17, 0]);
        bytes.extend(8u32.to_le_bytes());
        bytes.extend(0u32.to_le_bytes());
        bytes.extend(u32::MAX.to_le_bytes());
        bytes.extend((base + 0x60).to_le_bytes());
        bytes.resize(0x60, 0);
        bytes.extend((base + 0x64).to_le_bytes());
        bytes.extend(b"\x08\x08TOnEvent\0\x02");
        bytes.extend([flags, 6]);
        bytes.extend(parameter);
        bytes.extend(b"\x06Single\x11\x03RCI\x07TRecord");
        bytes.push(convention);
        let typed_argument = base + bytes.len() as u32;
        bytes.extend((base + 0xa0).to_le_bytes());
        bytes.extend(0u32.to_le_bytes()); // Record has no published type info.
        bytes.resize(0xa0, 0);
        bytes.extend((base + 0xa4).to_le_bytes());
        bytes.extend([4, 0, 0]); // Single
        let mut relocations = vec![base + 2, base + 0x20, base + 0x32, base + 0x60];
        if relocate {
            relocations.push(typed_argument);
        }
        relocations.push(base + 0xa0);
        Image::fixture(base, bytes, relocations)
    }

    #[test]
    fn procedure_array_identity_checks_flags_convention_and_parameter_types() -> Result<()> {
        use crate::matching::{ExactBody, function};
        let native = image(0x1000, b"Sender", 8, 0, true);
        let decoder = Decoder::new()?;
        for (parameter, flags, convention, relocation, expected) in [
            (b"sender", 8, 0, true, true),
            (b"reader", 8, 0, true, false),
            (b"sender", 9, 0, true, false),
            (b"sender", 8, 3, true, false),
            (b"sender", 8, 0, false, false),
        ] {
            let linked = image(0x2000, parameter, flags, convention, relocation);
            let symbols =
                Symbols::from_evidence(&native, &linked, &[], &decoder, Evidence::default())?;
            let original = function(0, 0x1000, &[(0x1000, 0x1007)], &symbols, &decoder, false)?;
            let exact = ExactBody::from_function(&original)
                .expect("a complete relocated method descriptor resolves");
            assert_eq!(
                exact
                    .compare("array type load", 0x1000, 0x2000, 0x2007, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }

    #[test]
    fn indexed_procedure_constants_preserve_every_ordered_code_pointer() -> Result<()> {
        use crate::matching::{ExactBody, function};

        let body = |base: u32, entries: [u32; 4], missing_relocation: Option<usize>| {
            let mut raw = vec![0x8d, 0x04, 0xd5]; // lea eax, [edx * 8 + Table]
            raw.extend((base + 0x20).to_le_bytes());
            raw.push(0xc3);
            raw.resize(0x20, 0);
            let mut relocations = vec![base + 3];
            for (index, address) in entries.into_iter().enumerate() {
                if address != 0 && missing_relocation != Some(index) {
                    relocations.push(base + raw.len() as u32);
                }
                raw.extend(if address == 0 { 0 } else { base + address }.to_le_bytes());
            }
            raw.resize(0x70, 0xc3);
            Image::fixture(base, raw, relocations)
        };
        let native = body(0x1000, [0x40, 0x50, 0, 0x60], None);
        let decoder = Decoder::new()?;
        for (entries, missing, expected) in [
            ([0x40, 0x50, 0, 0x60], None, true),
            ([0x50, 0x40, 0, 0x60], None, false),
            ([0x40, 0x50, 0, 0x60], Some(3), false),
            ([0x40, 0x50, 0, 0x62], None, false),
            ([0x40, 0x50, 0x60, 0x60], None, false),
        ] {
            let rebuilt = body(0x2000, entries, missing);
            let mut evidence = Evidence::default();
            evidence.constants.insert(0x1020, 16);
            evidence.constant_layouts.insert(
                0x1020,
                Some(
                    [0x1040, 0x1050, 0, 0x1060]
                        .into_iter()
                        .enumerate()
                        .map(|(index, _)| (index * 4, ConstantPointer::Procedure))
                        .collect(),
                ),
            );
            let mut map = Vec::new();
            for (address, section, name) in [
                (0x1020, 2, "Fixture.Table"),
                (0x1040, 1, "Fixture.First"),
                (0x1050, 1, "Fixture.Second"),
                (0x1060, 1, "Fixture.Third"),
            ] {
                evidence.names.insert(address, name.into());
                evidence
                    .aliases
                    .entry(key(name))
                    .or_default()
                    .insert(address);
                map.push(Symbol {
                    address: address + 0x1000,
                    name: name.into(),
                    section,
                });
            }
            let symbols = Symbols::from_evidence(&native, &rebuilt, &map, &decoder, evidence)?;
            let original = function(0, 0x1000, &[(0x1000, 0x1008)], &symbols, &decoder, false)?;
            let exact = ExactBody::from_function(&original)
                .expect("an indexed constant with complete procedure bindings resolves");
            assert_eq!(
                exact
                    .compare("procedure array", 0x1000, 0x2000, 0x2008, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod blob_tests {
    use super::*;

    #[test]
    fn wide_constants_distinguish_nil_initialized_values_and_invalid_initializers() {
        let native = Image::fixture(0x1000, vec![0; 4], Vec::new());
        let rebuilt = Image::fixture(0x2000, vec![0; 4], Vec::new());
        let mut symbols = Symbols::fixture(&native, &rebuilt);
        symbols.linked.insert(0x2000, 0x1000);
        symbols.states[0].constants.insert(0x1000, 4);
        symbols.states[1].constants.insert(0x2000, 4);
        symbols.evidence.constant_layouts.insert(
            0x1000,
            Some(BTreeMap::from([(
                0,
                ConstantPointer::Managed("widestring".into()),
            )])),
        );
        symbols.states[0].initializers = Some(BTreeMap::new());
        symbols.states[1].initializers = Some(BTreeMap::new());
        let nil = symbols.constant_identity(0, 0x1000, 4, 0);
        assert!(nil.is_some());
        assert_eq!(symbols.constant_identity(1, 0x2000, 4, 0), nil);

        for text in [Vec::new(), vec![b'A', 0]] {
            symbols.states[1].initializers = Some(BTreeMap::from([(0x2000, text.clone())]));
            let initialized = symbols.constant_identity(1, 0x2000, 4, 0);
            assert!(initialized.is_some());
            assert_ne!(initialized, nil);
            symbols.states[0].initializers = Some(BTreeMap::from([(0x1000, text)]));
            assert_eq!(symbols.constant_identity(0, 0x1000, 4, 0), initialized);
        }
        symbols.states[1].initializers = None;
        assert!(symbols.constant_identity(1, 0x2000, 4, 0).is_none());
    }

    #[test]
    fn structured_constants_reject_overlapping_out_of_bounds_and_unclassified_relocations() {
        let native = Image::fixture(0x1000, vec![0; 12], Vec::new());
        for (slots, relocs, expected) in [
            (vec![0, 8], vec![], true),
            (vec![0, 3], vec![], false),
            (vec![0, 10], vec![], false),
            (vec![0, 8], vec![0x2004], false),
            (vec![0, 8], vec![0x2009], false),
        ] {
            let rebuilt = Image::fixture(0x2000, vec![0; 12], relocs);
            let mut symbols = Symbols::fixture(&native, &rebuilt);
            symbols.linked.insert(0x2000, 0x1000);
            symbols.states[0].constants.insert(0x1000, 12);
            symbols.states[1].constants.insert(0x2000, 12);
            symbols.evidence.constant_layouts.insert(
                0x1000,
                Some(
                    slots
                        .into_iter()
                        .map(|offset| (offset, ConstantPointer::Managed("dynamic_array".into())))
                        .collect(),
                ),
            );
            assert_eq!(
                symbols.constant_identity(1, 0x2000, 4, 0).is_some(),
                expected
            );
        }
    }
}

impl Symbols<'_> {
    /// Delphi TResStringRec contains a module-handle cell and a numeric ID.
    /// The ID is link dependent: compare complete language/payload sets only
    /// for a proven module global. Callers must establish the record's role:
    /// ordinary operand identity requires an explicitly reviewed native record;
    /// resource-initializer tables instead require an independently known
    /// resource-specific RTL helper and the complete validated record layout.
    /// Generic InitImports retains the reviewed-native-record requirement.
    pub(in crate::matching) fn resource_string_signature(
        &self,
        image: usize,
        address: u32,
    ) -> Option<ResourceString> {
        let img = self.images[image];
        if !img.constant_storage(address, true)
            || !img.absolute_pointer(address)
            || img.has_relocation(address.checked_add(1)?, 7)
        {
            return None;
        }
        img.read_exact(address, 8).ok()?;
        let module = img.u32(address)?;
        if !self
            .identity(image, module, 4, false, 0)?
            .is_symbol("SysInit.HInstance")
        {
            return None;
        }
        let identifier = img.u32(address.checked_add(4)?)?;
        if identifier > u16::MAX as u32 {
            return None;
        }
        let strings = img
            .resource_strings
            .range((identifier, 0)..=(identifier, u32::MAX))
            .map(|(&(_, language), data)| (language, data.clone()))
            .collect::<Vec<_>>();
        (!strings.is_empty()).then_some(ResourceString(strings))
    }
    fn resource_string_identity(&self, image: usize, address: u32) -> Option<ResourceString> {
        if image == 0 && !self.evidence.resource_string_descriptors.contains(&address) {
            return None;
        }
        let signature = self.resource_string_signature(image, address)?;
        if image == 0
            || self
                .evidence
                .resource_string_descriptors
                .iter()
                .any(|&native| {
                    self.resource_string_signature(0, native).as_ref() == Some(&signature)
                })
        {
            Some(signature)
        } else {
            None
        }
    }
    /// A reviewed native operand selects the array independently of the linked
    /// image. Require its exact linked base and compare the complete constant.
    pub fn indexed_identity(
        &self,
        image: usize,
        address: u32,
        width: usize,
        scale: i64,
        native_site: u32,
        literal: bool,
    ) -> Option<Identity> {
        // The reviewed instruction owns the target; callers cannot combine a
        // site's stock shape with a different array identity.
        let target = *self.evidence.indexed_references.get(&native_site)?;
        let &(bias, stride) = self
            .evidence
            .stock_index_shapes
            .get(&native_site)
            .or_else(|| self.evidence.arrays.get(&target).map(|array| &array.outer))?;
        if scale != stride || i64::try_from(width.max(1)).ok()? > stride {
            return None;
        }
        let base = address.wrapping_add(bias as u32);
        if self.native_address(image, base) != Some(target) {
            return None;
        }
        let value = if literal && self.states[image].constants.contains_key(&base) {
            self.constant_identity(image, base, 0, 0)?
        } else {
            Identity::named(self.evidence.names.get(&target)?.clone())
        };
        Some(if bias == 0 {
            value
        } else {
            value.offset(bias.checked_neg()?)
        })
    }
    fn constant_pointer(
        &self,
        image: usize,
        slot: u32,
        native_slot: u32,
        field: &ConstantPointer,
    ) -> Option<Vec<u8>> {
        let img = self.images[image];
        let pointer = img.u32(slot)?;
        match field {
            ConstantPointer::AnsiLiteral(text) => (img.relocated(slot)
                && img.constant_storage(pointer, true)
                && !img.has_relocation(pointer.checked_sub(3)?, 3 + text.len())
                && img.read_exact(pointer, text.len()).ok()? == text)
                .then(|| text.clone()),
            ConstantPointer::ImportedProcedure(name) => {
                let import = |img: &Image, slot| {
                    let code = procedure_pointer(img, slot)?;
                    let operand = code.checked_add(2)?;
                    (img.relocated(operand) && !img.has_relocation(operand.checked_add(1)?, 3))
                        .then(|| img.imported_target(code).cloned())
                        .flatten()
                };
                let native = import(self.images[0], native_slot)?;
                // Distinct ANSI/Unicode aliases can have distinct linker thunks.
                if image == 1
                    && !self.link_names.get(&pointer).is_some_and(|symbol| {
                        symbol
                            .rsplit('.')
                            .next()
                            .is_some_and(|n| n.eq_ignore_ascii_case(name))
                    })
                    || import(img, slot)? != native
                {
                    return None;
                }
                Some(imported(&native).to_string().into_bytes())
            }
            ConstantPointer::Procedure => {
                let native = procedure_pointer(self.images[0], native_slot)?;
                let pointer = procedure_pointer(img, slot)?;
                let resolved = if image == 0 || pointer == 0 {
                    Some(pointer)
                } else if self.link_names.contains_key(&pointer) {
                    self.linked.get(&pointer).copied()
                } else {
                    None
                };
                (resolved == Some(native)).then(|| native.to_le_bytes().to_vec())
            }
            ConstantPointer::Guid { target, bytes } => (img.relocated(slot)
                && self.native_address(image, pointer) == Some(*target)
                && img.read_exact(pointer, bytes.len()).ok()? == bytes
                && !img.has_relocation(pointer, bytes.len()))
            .then(|| bytes.to_vec()),
            ConstantPointer::Managed(kind) => {
                if pointer == 0 {
                    if img.has_relocation(slot, 4) {
                        return None;
                    }
                    return match kind.as_str() {
                        "ansistring" | "dynamic_array" | "interface" => Some(Vec::new()),
                        "widestring" => {
                            let initializers = self.states[image].initializers.as_ref()?;
                            // A zero cell without an initializer remains nil. Keep it
                            // distinct from an explicitly initialized empty BSTR.
                            let text = initializers.get(&slot);
                            let mut payload = vec![u8::from(text.is_some())];
                            if let Some(text) = text {
                                payload.extend(text);
                            }
                            Some(payload)
                        }
                        _ => None,
                    };
                }
                if kind != "ansistring" || !img.absolute_pointer(slot) {
                    return None;
                }
                let header = img.read_exact(pointer.checked_sub(8)?, 8).ok()?;
                let length = u32::from_le_bytes(header[4..].try_into().ok()?) as usize;
                if !(1..65536).contains(&length) || header[..4] != [255; 4] {
                    return None;
                }
                let text = img.read_exact(pointer, length + 1).ok()?;
                (text[length] == 0 && !img.has_relocation(pointer - 8, length + 9))
                    .then(|| text[..length].to_vec())
            }
        }
    }

    pub fn constant_identity(
        &self,
        image: usize,
        base: u32,
        width: usize,
        offset: usize,
    ) -> Option<Identity> {
        let size = *self.states[image].constants.get(&base)?;
        if offset.checked_add(width.max(1))? > size {
            return None;
        }
        let value = self.constant_blob(image, base, &mut Vec::new())?;
        Some(if offset == 0 {
            value
        } else {
            value.offset(offset as i64)
        })
    }

    /// Normalize every HIGHLOW in a bounded declaration. A pointer to another
    /// declared constant verifies that whole object recursively; a pointer to
    /// code or mutable storage needs an independently bound symbol.
    fn constant_blob(&self, image: usize, base: u32, path: &mut Vec<u32>) -> Option<Identity> {
        let img = self.images[image];
        let size = *self.states[image].constants.get(&base)?;
        let native = self.native_address(image, base);
        if path.len() >= 32 || path.contains(&base) || img.has_relocation(base.checked_sub(3)?, 3) {
            return None;
        }
        let data = img.read_exact(base, size).ok()?;
        let fixups = img.fixups(base, size);
        let empty = BTreeMap::new();
        let fields = match native.and_then(|a| self.evidence.constant_layouts.get(&a)) {
            Some(fields) => fields.as_ref()?,
            None => &empty,
        };
        if fields.is_empty() && fixups.is_empty() {
            return Some(Identity::Literal(LiteralKind::Raw, data.to_vec()));
        }
        let owner = native?;
        path.push(base);
        let offsets: BTreeSet<_> = fixups
            .iter()
            .map(|s| (s - base) as usize)
            .chain(fields.keys().copied())
            .collect();
        let mut digest = Sha256::new();
        let mut cursor = 0;
        digest.update((offsets.len() as u64).to_le_bytes());
        for pos in offsets {
            if pos < cursor || pos.checked_add(4)? > size {
                return None;
            }
            let delta = u32::try_from(pos).ok()?;
            let slot = base.checked_add(delta)?;
            let native_slot = owner.checked_add(delta)?;
            let payload = if let Some(field) = fields.get(&pos) {
                self.constant_pointer(image, slot, native_slot, field)?
            } else {
                // Refuse untyped pointers when native relocation evidence is absent.
                if !self.images[0].relocated(native_slot) {
                    return None;
                }
                let target = img.u32(slot)?;
                let original = self.images[0].u32(native_slot)?;
                if self.native_address(image, target)? != original {
                    return None;
                }
                let mut bytes = original.to_le_bytes().to_vec();
                if self.states[image].constants.contains_key(&target) {
                    let child = self.constant_blob(image, target, path)?;
                    bytes.extend(serde_json::to_vec(&child).ok()?);
                } else if !self.evidence.names.contains_key(&original) {
                    return None;
                }
                bytes
            };
            digest.update(delta.to_le_bytes());
            digest.update(&data[cursor..pos]);
            digest.update((payload.len() as u64).to_le_bytes());
            digest.update(payload);
            cursor = pos + 4;
        }
        digest.update(&data[cursor..]);
        path.pop();
        Some(Identity::Constant {
            native: owner,
            size,
            digest: digest.finalize().into(),
        })
    }
    pub fn identity(
        &self,
        image: usize,
        address: u32,
        width: usize,
        literal: bool,
        index_scale: i64,
    ) -> Option<Identity> {
        let img = self.images[image];
        let state = &self.states[image];
        if let Some(target) = state.raising_stubs.get(&address) {
            return Some(Identity::Symbol(format!(
                "MissingImplementation({target:#x})"
            )));
        }
        if index_scale != 0 {
            let mut candidates = state.arrays.candidates(address, width, index_scale);
            if let Some((base, target, offset)) = candidates.next() {
                if candidates.next().is_some() {
                    return None;
                }
                let value = if literal && state.constants.contains_key(&base) {
                    self.constant_identity(image, base, 0, 0)?
                } else {
                    Identity::named(self.evidence.names.get(&target)?.clone())
                };
                return Some(value.offset(offset));
            }
        }
        if literal && state.constants.contains_key(&address) {
            return self.constant_identity(image, address, width, 0);
        }
        if let Some(i) = img
            .imports
            .get(&address)
            .or_else(|| img.imported_target(address))
        {
            return Some(imported(i));
        }
        let target = if image == 0 {
            (self.evidence.names.contains_key(&address)
                || self
                    .evidence
                    .verified_stock_overloads
                    .contains_key(&address))
            .then_some(address)
        } else {
            self.linked.get(&address).copied()
        };
        if let Some(target) = target {
            if let Some(i) = self.images[0]
                .imports
                .get(&target)
                .or_else(|| self.images[0].imported_target(target))
            {
                return Some(imported(i));
            }
            if let Some(name) = self.evidence.verified_stock_overloads.get(&target) {
                return Some(Identity::StockOverload {
                    name: name.clone(),
                    native: target,
                });
            }
            return self
                .evidence
                .names
                .get(&target)
                .cloned()
                .map(Identity::named);
        }
        let containing = if image == 0 {
            self.evidence
                .sizes
                .range(..=address)
                .next_back()
                .map(|(&a, &n)| (a, a, n))
        } else {
            self.linked
                .range(..=address)
                .next_back()
                .map(|(&a, &t)| (a, t, self.evidence.sizes.get(&t).copied().unwrap_or(0)))
        };
        if let Some((base, target, size)) = containing
            && (address - base) as usize + width.max(1) <= size
        {
            if literal && state.constants.contains_key(&base) {
                return self.constant_identity(image, base, width, (address - base) as usize);
            }
            return Some(
                Identity::named(self.evidence.names.get(&target)?.clone())
                    .offset(i64::from(address - base)),
            );
        }
        if literal && width == 4 && img.absolute_pointer(address) {
            let target = img.u32(address)?;
            if !img.has_relocation(address.checked_add(1)?, 3)
                && let Some(value) = self.resource_string_identity(image, target)
            {
                return Some(Identity::Reference(Box::new(Identity::ResourceString(
                    value,
                ))));
            }
            if let Some(&(base, offset)) = state.globals.get(&address) {
                if self.states[0].constants.contains_key(&base) {
                    return self
                        .constant_identity(image, target.checked_sub(offset)?, 0, offset as usize)
                        .map(|v| Identity::Reference(Box::new(v)));
                }
                return Some(
                    Identity::Reference(Box::new(Identity::named(
                        self.evidence.names.get(&base)?.clone(),
                    )))
                    .offset(i64::from(offset)),
                );
            }
            if Some(target) == address.checked_add(4)
                && let Some(rtti) = self.rtti(image, target, &[])
            {
                return Some(Identity::Reference(Box::new(Identity::Rtti(rtti))));
            }
        }
        if literal && width == 0 {
            if let Some(value) = self.resource_string_identity(image, address) {
                return Some(Identity::ResourceString(value));
            }
            // A PTypeInfo passed in a register can reference the descriptor's
            // own relocated cell rather than its public address.
            if img.relocated(address)
                && !img.has_relocation(address.checked_add(1)?, 3)
                && let Some(data) = address.checked_add(4)
                && img.u32(address) == Some(data)
                && let Some(rtti) = self.rtti(image, data, &[])
            {
                return Some(Identity::Reference(Box::new(Identity::Rtti(rtti))));
            }
            // Unpacked memory images commonly mark every section writable.
            // There, a declared complete C-string payload still proves its
            // value; section permissions cannot recover the original layout.
            if img.constant_storage(address, false) || img.is_memory_dump() {
                for data in &self.evidence.c_strings {
                    if img.read_exact(address, data.len()).ok() == Some(data.as_slice())
                        && !img.has_relocation(address, data.len())
                    {
                        return Some(Identity::Literal(LiteralKind::CString, data.clone()));
                    }
                }
            }
            if !self.evidence.guids.is_empty() && img.constant_storage(address, true) {
                let guid = img.read(address, 16);
                if self.evidence.guids.contains(guid) && !img.has_relocation(address, 16) {
                    return Some(Identity::Literal(LiteralKind::Guid, guid.to_vec()));
                }
            }
            if let Some(rtti) = self.rtti(image, address, &[]) {
                return Some(Identity::Rtti(rtti));
            }
            let header = img.read(address.wrapping_sub(8), 8);
            if header.len() == 8 {
                let length = u32::from_le_bytes(header[4..].try_into().ok()?) as usize;
                if (1..65536).contains(&length) {
                    if header[..4] == [255; 4] {
                        let payload = img.read(address, length + 1);
                        if payload.len() == length + 1 && payload[length] == 0 {
                            return Some(Identity::Literal(
                                LiteralKind::AnsiString,
                                payload.to_vec(),
                            ));
                        }
                    }
                    let payload = img.read(address, length + 2);
                    if (img.constant_storage(address, false) || img.is_memory_dump())
                        && length.is_multiple_of(2)
                        && payload.len() == length + 2
                        && payload[length..] == [0, 0]
                    {
                        return Some(Identity::Literal(LiteralKind::WideString, payload.to_vec()));
                    }
                }
            }
        }
        if literal && width > 0 && img.constant_storage(address, true) {
            let data = img.read(address, width);
            if data.len() == width && !img.has_relocation(address, width) {
                return Some(Identity::Literal(LiteralKind::Raw, data.to_vec()));
            }
        }
        None
    }
    fn procedure_method_rtti(&self, image: usize, address: u32, active: &[u32]) -> Option<String> {
        let img = self.images[image];
        let cell = address.checked_sub(4)?;
        if active.contains(&address)
            || active.len() >= 7
            || !img.relocated(cell)
            || img.u32(cell) != Some(address)
            || !img.constant_storage(address, false)
            || img.read(address, 1) != [8]
        {
            return None;
        }

        let identifier = |cursor: &mut u32| -> Option<String> {
            let length = *img.read_exact(*cursor, 1).ok()?.first()? as u32;
            let start = cursor.checked_add(1)?;
            let text = std::str::from_utf8(img.read_exact(start, length as usize).ok()?).ok()?;
            *cursor = start.checked_add(length)?;
            if text.split('.').all(|part| {
                part.as_bytes()
                    .first()
                    .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
                    && part.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            }) {
                Some(text.to_ascii_lowercase())
            } else {
                None
            }
        };
        let mut cursor = address.checked_add(1)?;
        let name = identifier(&mut cursor)?;
        // D7 tkMethod procedures have no result type. Each parameter contains
        // its flags and two short strings, followed by the ABI and PPTypeInfo table.
        let [0, count @ 0..=32] = img.read_exact(cursor, 2).ok()? else {
            return None;
        };
        cursor = cursor.checked_add(2)?;
        let mut parameters = Vec::new();
        for _ in 0..*count {
            let [flags @ 0..=0x3f] = img.read_exact(cursor, 1).ok()? else {
                return None;
            };
            cursor = cursor.checked_add(1)?;
            let parameter = identifier(&mut cursor)?;
            let kind = identifier(&mut cursor)?;
            parameters.push(format!("{flags:02x}:{parameter}:{kind}"));
        }
        let [convention @ 0..=4] = img.read_exact(cursor, 1).ok()? else {
            return None;
        };
        cursor = cursor.checked_add(1)?;
        if img.has_relocation(address, (cursor - address) as usize) {
            return None;
        }

        let mut active = active.to_vec();
        active.push(address);
        for parameter in &mut parameters {
            let pointer = img.u32(cursor)?;
            let identity = if pointer == 0 && !img.has_relocation(cursor, 4) {
                "nil".into()
            } else if img.relocated(cursor)
                && !img.has_relocation(cursor.checked_add(1)?, 3)
                && img.relocated(pointer)
            {
                self.rtti(image, img.u32(pointer)?, &active)?
            } else {
                return None;
            };
            parameter.push(':');
            parameter.push_str(&identity);
            cursor = cursor.checked_add(4)?;
        }
        Some(format!(
            "rtti:method:{name}:{convention}:[{}]",
            parameters.join(",")
        ))
    }

    pub fn rtti(&self, image: usize, address: u32, active: &[u32]) -> Option<String> {
        let img = self.images[image];
        if active.contains(&address)
            || active.len() >= 8
            || !img.absolute_pointer(address.checked_sub(4)?)
            || img.u32(address - 4) != Some(address)
        {
            return None;
        }
        let header = img.read_exact(address, 2).ok()?;
        let kind = header[0];
        let length = header[1] as u32;
        let data = address + 2 + length;
        img.read_exact(address + 2, length as usize).ok()?;
        let mut active = active.to_vec();
        active.push(address);
        let scalar = match kind {
            1 | 2 | 9 => Some(9),
            4 | 5 => Some(1),
            10..=12 => Some(0),
            16 => Some(16),
            _ => None,
        };
        if let Some(size) = scalar {
            let raw = img.read_exact(data, size).ok()?;
            return (!img.has_relocation(data, size)).then(|| format!("rtti:{kind}:{}", hex(raw)));
        }
        match kind {
            3 if active.len() == 1 => {
                let base = data.checked_add(9)?;
                (img.read(address + 2, length as usize) == b"Boolean"
                    && img.read(data, 9) == [1, 0, 0, 0, 0, 1, 0, 0, 0]
                    && img.read(base.checked_add(4)?, 11) == b"\x05False\x04True"
                    && img.relocated(base)
                    && img.u32(base) == address.checked_sub(4)
                    && !img.has_relocation(address, (base - address) as usize)
                    && !img.has_relocation(base.checked_add(1)?, 14))
                .then(|| String::from("rtti:enum:Boolean"))
            }
            7 => {
                if !img.absolute_pointer(data) {
                    return None;
                }
                let vmt = img.u32(data)?;
                let cell = vmt.checked_sub(76)?;
                if !img.absolute_pointer(cell) || img.u32(cell) != Some(vmt) {
                    return None;
                }
                let name = self.identity(image, cell, 0, false, 0)?;
                matches!(name, Identity::Class(_)).then(|| format!("rtti:{name}"))
            }
            13 => {
                img.read_exact(data, 12).ok()?;
                if img.has_relocation(data, 8) || !img.absolute_pointer(data + 8) {
                    return None;
                }
                let (size, count, pointer) =
                    (img.u32(data)?, img.u32(data + 4)?, img.u32(data + 8)?);
                if count == 0
                    || count > size
                    || size > 0x100000
                    || size % count != 0
                    || !img.absolute_pointer(pointer)
                {
                    return None;
                }
                Some(format!(
                    "rtti:static-array:{size}:{count}:{}",
                    self.rtti(image, img.u32(pointer)?, &active)?
                ))
            }
            14 => {
                img.read_exact(data, 8).ok()?;
                if img.has_relocation(data, 8) {
                    return None;
                }
                let (size, count) = (img.u32(data)?, img.u32(data + 4)?);
                if size == 0 || size > 0x100000 || count > 4096 {
                    return None;
                }
                let mut fields = Vec::new();
                for index in 0..count {
                    let entry = data + 8 + index * 8;
                    let (pointer, offset) = (img.u32(entry)?, img.u32(entry + 4)?);
                    if !img.absolute_pointer(entry)
                        || img.has_relocation(entry + 4, 4)
                        || !img.absolute_pointer(pointer)
                        || offset >= size
                    {
                        return None;
                    }
                    fields.push(format!(
                        "({offset}, '{}')",
                        self.rtti(image, img.u32(pointer)?, &active)?
                    ));
                }
                Some(format!("rtti:record:{size}:[{}]", fields.join(", ")))
            }
            15 => {
                let raw = img.read_exact(data, 22).ok()?;
                if raw[4] & !7 != 0 {
                    return None;
                }
                let parent = img.u32(data)?;
                let tail = img.read_exact(data + 22, raw[21] as usize + 4).ok()?;
                if tail[tail.len() - 2..] != [255, 255]
                    || img.has_relocation(data + 4, 18 + tail.len())
                {
                    return None;
                }
                let ancestor = if parent == 0 {
                    if img.absolute_pointer(data) {
                        return None;
                    }
                    "root".into()
                } else {
                    if !img.absolute_pointer(data) || !img.absolute_pointer(parent) {
                        return None;
                    }
                    let descriptor = img.u32(parent)?;
                    if img.read(descriptor, 1) != [15] {
                        return None;
                    }
                    self.rtti(image, descriptor, &active)?
                };
                Some(format!(
                    "rtti:interface:{}:{}:{ancestor}",
                    hex(&raw[4..21]),
                    hex(&tail[tail.len() - 4..tail.len() - 2])
                ))
            }
            17 => {
                // Delphi 5's System.TDynArrayTypeInfo stops at varType. Later
                // TypInfo adds elType2; the image's configured compiler profile
                // selects the layout without consuming adjacent VMT storage.
                let extended =
                    self.evidence.dynamic_array_rtti[image] == DynamicArrayRtti::Extended;
                img.read_exact(data, if extended { 16 } else { 12 }).ok()?;
                let (width, managed, variant) =
                    (img.u32(data)?, img.u32(data + 4)?, img.u32(data + 8)?);
                let element = if extended { img.u32(data + 12)? } else { 0 };
                // For a nested array, elSize describes an array reference and
                // elType points to the descriptor that cleans up that reference.
                let nested_element = if extended
                    && width == 4
                    && variant == u32::MAX
                    && managed != 0
                    && img.absolute_pointer(data + 4)
                    && img.absolute_pointer(managed)
                {
                    let child = img.u32(managed)?;
                    match img.read(child, 2) {
                        [17, length] => img.u32(child.checked_add(2 + u32::from(*length) + 12)?),
                        _ => None,
                    }
                } else {
                    None
                };
                if width == 0
                    || width > 65536
                    || img.has_relocation(data, 4)
                    || img.has_relocation(data + 8, 4)
                    || extended
                        && element == 0
                        && (variant != u32::MAX || managed != 0 && nested_element.is_none())
                {
                    return None;
                }
                let mut types = Vec::new();
                for (offset, pointer) in [(4, managed), (12, element)] {
                    if !extended && offset == 12 {
                        break;
                    }
                    if pointer == 0 {
                        if img.absolute_pointer(data + offset) {
                            return None;
                        }
                        types.push("unmanaged".into());
                        continue;
                    }
                    if !img.absolute_pointer(data + offset) || !img.absolute_pointer(pointer) {
                        return None;
                    }
                    let target = img.u32(pointer)?;
                    let mut identity = self.rtti(image, target, &active);
                    if identity.is_none()
                        && offset == 12
                        && width == 8
                        && managed == 0
                        && variant == u32::MAX
                    {
                        identity = self.procedure_method_rtti(image, target, &active);
                    }
                    if identity.is_none()
                        && offset == 12
                        && nested_element == Some(pointer)
                        && img.read(target, 1) == [3]
                    {
                        // D7 repeats System.Boolean's cell in both dimensions.
                        // The row verified its width; the outer element is a pointer.
                        identity = self.rtti(image, target, &[]);
                    }
                    if identity.is_none() && offset == 12 && managed == 0 && variant == u32::MAX {
                        let header = img.read(target, 2);
                        if header.len() == 2 && header[0] == 3 {
                            let payload = target + 2 + header[1] as u32;
                            let raw = img.read(payload, 13);
                            if raw.len() == 13
                                && img.absolute_pointer(target.wrapping_sub(4))
                                && img.u32(target - 4) == Some(target)
                                && img.absolute_pointer(payload + 9)
                                && img.u32(payload + 9) == Some(target - 4)
                                && !img.has_relocation(payload, 9)
                            {
                                let storage = match raw[0] {
                                    0 | 1 => 1,
                                    2 | 3 => 2,
                                    4 | 5 => 4,
                                    _ => 0,
                                };
                                let signed = raw[0].is_multiple_of(2);
                                let value = |i| {
                                    let n = u32::from_le_bytes(raw[i..i + 4].try_into().unwrap());
                                    if signed { n as i32 as i64 } else { n as i64 }
                                };
                                if storage == width && value(1) <= value(5) {
                                    identity =
                                        Some(format!("rtti:enum-array-element:{}", hex(&raw[..9])));
                                }
                            }
                        }
                    }
                    types.push(identity?);
                }
                Some(format!(
                    "rtti:array:{width}:{variant}:[{}]",
                    types
                        .iter()
                        .map(|t| format!("'{t}'"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ))
            }
            _ => None,
        }
    }
}
