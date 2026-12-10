//! Recover source initializers from declared native storage and Pascal types.
use super::*;
use anyhow::bail;
use pasmatch::pascal::model::DeclKind;
use pasmatch::pascal::types::{Compiler, FixedArray, Range, TypeExpr};

#[derive(Serialize)]
pub(super) struct Initializer {
    pub name: String,
    pub source: String,
    pub native: u32,
    pub size: usize,
    pub insertion_offset: Option<usize>,
    pub value: Option<String>,
    pub issue: Option<String>,
}

fn ordinal(bytes: &[u8], signed: bool) -> Result<String> {
    ensure!(bytes.len() <= 8, "Oversized ordinal");
    let mut value = [0u8; 8];
    value[..bytes.len()].copy_from_slice(bytes);
    if signed && bytes.last().is_some_and(|b| b & 128 != 0) {
        value[bytes.len()..].fill(255);
    }
    Ok(if signed {
        i64::from_le_bytes(value).to_string()
    } else {
        u64::from_le_bytes(value).to_string()
    })
}

fn wide_literal(bytes: &[u8]) -> Result<String> {
    ensure!(bytes.len().is_multiple_of(2), "Odd WideString byte length");
    let units = bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|b| u16::from_le_bytes(*b))
        .collect::<Vec<_>>();
    let text = String::from_utf16(&units).context("Invalid UTF-16 initializer")?;
    let mut out = String::from("'");
    for ch in text.chars() {
        if ch.is_control() {
            ensure!(
                ch.is_ascii(),
                "Non-ASCII control needs an explicit Unicode source encoding"
            );
            out.push_str(&format!("'#{}'", ch as u32));
        } else {
            out.push(ch);
            if ch == '\'' {
                out.push(ch);
            }
        }
    }
    out.push('\'');
    Ok(out)
}

fn value(
    compiler: &mut Compiler,
    typ: &TypeExpr,
    bytes: &[u8],
    native: u32,
    wide: &BTreeMap<u32, Vec<u8>>,
    consumed: &mut BTreeSet<u32>,
) -> Result<String> {
    let nil = || -> Result<String> {
        ensure!(
            bytes.iter().all(|b| *b == 0),
            "Nonzero reference needs a symbolic initializer"
        );
        Ok("nil".into())
    };
    if let Some(name) = typ.named() {
        match name.to_ascii_lowercase().as_str() {
            "boolean" => {
                return Ok(match bytes {
                    [0] => "False",
                    [1] => "True",
                    _ => bail!("Noncanonical Boolean"),
                }
                .into());
            }
            "byte" | "word" | "cardinal" | "longword" | "dword" | "uint64" => {
                return ordinal(bytes, false);
            }
            "shortint" | "smallint" | "integer" | "longint" | "int64" | "longbool" => {
                return ordinal(bytes, true);
            }
            "char" | "ansichar" | "widechar" => return Ok(format!("#{}", ordinal(bytes, false)?)),
            "single" => {
                let v = f32::from_le_bytes(bytes.try_into()?);
                ensure!(v.is_finite(), "Non-finite Single");
                return Ok(format!("{v:?}"));
            }
            "double" => {
                let v = f64::from_le_bytes(bytes.try_into()?);
                ensure!(v.is_finite(), "Non-finite Double");
                return Ok(format!("{v:?}"));
            }
            "pointer" => return nil(),
            "widestring" if wide.contains_key(&native) => {
                ensure!(bytes.len() == 4, "WideString storage must be four bytes");
                nil()?;
                consumed.insert(native);
                return wide_literal(&wide[&native]);
            }
            "ansistring" | "widestring" => {
                nil()?;
                return Ok("''".into());
            }
            _ => (),
        }
        let d = compiler.lookup(name)?;
        if let TypeExpr::Set(set) = &d.data.typ {
            let members = compiler.set_members(set, i64::try_from(bytes.len())?)?;
            let mut values = Vec::new();
            for (i, byte) in bytes.iter().enumerate() {
                for bit in 0..8 {
                    if byte & (1 << bit) != 0 {
                        let n = (i * 8 + bit) as i64;
                        let (_, name) = members
                            .iter()
                            .rev()
                            .find(|m| m.0 == n)
                            .context("Set bit outside declared domain")?;
                        values.push(name.clone().unwrap_or_else(|| n.to_string()));
                    }
                }
            }
            return Ok(format!("[{}]", values.join(", ")));
        }
        match d.kind {
            DeclKind::Class | DeclKind::Interface => return nil(),
            DeclKind::Alias => return value(compiler, &d.data.typ, bytes, native, wide, consumed),
            DeclKind::Enum => {
                let n: u64 = ordinal(bytes, false)?.parse()?;
                return d
                    .data
                    .members
                    .as_slice()
                    .iter()
                    .find(|m| u64::try_from(m.1).ok() == Some(n))
                    .map(|m| m.0.clone())
                    .context("Unknown enum ordinal");
            }
            DeclKind::Record => {
                let layout = compiler.layout(&d)?;
                let mut covered = vec![false; bytes.len()];
                let mut fields = Vec::new();
                for f in layout.fields() {
                    let start = usize::try_from(f.offset.context("missing field offset")?)?;
                    let end = start + compiler.size(&f.typ)? as usize;
                    ensure!(
                        start <= end && end <= bytes.len(),
                        "Field exceeds initialized storage"
                    );
                    covered[start..end].fill(true);
                    let decoded = value(
                        compiler,
                        &f.typ,
                        &bytes[start..end],
                        native
                            .checked_add(start as u32)
                            .context("Initializer address overflow")?,
                        wide,
                        consumed,
                    )
                    .with_context(|| format!("{}.{}", d.name, f.name))?;
                    fields.push(format!("{}: {decoded}", f.name));
                }
                if let Some(offset) = bytes
                    .iter()
                    .zip(covered)
                    .position(|(b, covered)| !covered && *b != 0)
                {
                    bail!("{} has nonzero undeclared storage at +${offset:X}", d.name);
                }
                return Ok(format!("({})", fields.join("; ")));
            }
            _ => bail!("Unsupported initializer type {}", d.name),
        }
    }
    if let TypeExpr::Array(FixedArray { array: element, .. }) = typ {
        let size = compiler.size(element)? as usize;
        ensure!(
            size > 0 && bytes.len().is_multiple_of(size),
            "Incomplete array initializer storage"
        );
        let values = bytes
            .chunks_exact(size)
            .enumerate()
            .map(|(i, b)| {
                value(
                    compiler,
                    element,
                    b,
                    native
                        .checked_add((i * size) as u32)
                        .context("Initializer address overflow")?,
                    wide,
                    consumed,
                )
            })
            .collect::<Result<Vec<_>>>()?;
        return Ok(format!("({})", values.join(", ")));
    }
    if let TypeExpr::Range(range) = typ {
        return ordinal(bytes, matches!(range,Range::Ordinals(b) if b.lower < 0));
    }
    if matches!(
        typ,
        TypeExpr::Pointer(_)
            | TypeExpr::ClassRef(_)
            | TypeExpr::Callable(_)
            | TypeExpr::DynamicArray(_)
    ) {
        return nil();
    }
    bail!("Unsupported initializer type {typ}")
}

pub(super) fn missing(
    project: &mut Project,
    image: &Image,
    layout: &PeLayout,
) -> Result<Vec<Initializer>> {
    let helpers = project
        .library
        .routines(false)
        .filter(|r| r.symbol == "System.@InitWideStrings")
        .map(|r| r.address)
        .collect();
    let wide = image
        .wide_string_initializers(&helpers)
        .context("Cannot decode native WideString initializer tables")?;
    let mut rows = Vec::new();
    for d in project.compiler.decls.clone() {
        if d.kind != DeclKind::Global
            || d.data.initializer.is_some()
            || d.source.contains("/runtime/")
        {
            continue;
        }
        let Some(address) = d.meta.addr else {
            continue;
        };
        if !layout.sections.iter().any(|s| {
            matches!(s.name.as_str(), "DATA" | ".data")
                && s.address <= address
                && address < s.address + s.virtual_size
        }) {
            continue;
        }
        let size = project.compiler.size(&d.data.typ)? as usize;
        let decoded = (|| {
            ensure!(
                !image.has_relocation(address, size),
                "Relocated storage needs symbolic recovery"
            );
            let mut consumed = BTreeSet::new();
            let result = value(
                &mut project.compiler,
                &d.data.typ,
                image.read_exact(address, size)?,
                address,
                &wide,
                &mut consumed,
            )?;
            ensure!(
                wide.range(
                    address
                        ..address
                            .checked_add(size as u32)
                            .context("Initializer address overflow")?
                )
                .all(|(a, _)| consumed.contains(a)),
                "WideString initializer does not name declared WideString storage"
            );
            Ok(result)
        })();
        rows.push(Initializer {
            name: d.name,
            source: d.source,
            native: address,
            size,
            insertion_offset: d.type_span.map(|(_, end)| end),
            value: decoded.as_ref().ok().cloned(),
            issue: decoded.err().map(|e| format!("{e:#}")),
        });
    }
    rows.sort_by_key(|r| r.native);
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use pasmatch::pascal::parser::Parser;

    #[test]
    fn missing_initializers_skip_unbound_globals() -> Result<()> {
        let text = "unit A; interface var Bound: Integer; // @addr $401000\n Unlinked: Integer; // @unbound\n implementation end.";
        let root =
            std::env::temp_dir().join(format!("delphi-layout-globals-{}", std::process::id()));
        fs::create_dir_all(root.join("source"))?;
        fs::write(
            root.join("project.toml"),
            "[project]\nsource='source'\ncache='cache'\n",
        )?;
        fs::write(root.join("source/A.pas"), text)?;
        let mut project = Project::open(&root)?;
        fs::remove_dir_all(&root)?;
        let image = Image::fixture(0x401000, 42i32.to_le_bytes().to_vec(), Vec::new());
        let layout = PeLayout {
            file_bytes: 4,
            image_base: 0x400000,
            entry: 0,
            timestamp: 0,
            image_size: 0x2000,
            section_alignment: 0x1000,
            file_alignment: 0x200,
            subsystem: 0,
            sections: vec![Section {
                name: ".data".into(),
                address: 0x401000,
                virtual_size: 4,
                file_offset: 0,
                file_size: 4,
                flags: 0xC0000040,
            }],
            import_slots: 0,
            exports: 0,
            relocation_slots: 0,
        };
        let initializers = missing(&mut project, &image, &layout)?;
        assert_eq!(initializers.len(), 1);
        assert_eq!(initializers[0].name, "Bound");
        assert_eq!(initializers[0].value.as_deref(), Some("42"));
        assert!(initializers[0].issue.is_none());
        Ok(())
    }

    #[test]
    fn wide_initializer_literals_preserve_utf16_quotes_and_controls() -> Result<()> {
        let encode = |s: &str| {
            s.encode_utf16()
                .flat_map(u16::to_le_bytes)
                .collect::<Vec<_>>()
        };
        assert_eq!(wide_literal(&encode("Тест's\r\n"))?, "'Тест''s'#13''#10''");
        assert_eq!(wide_literal(&[])?, "''");
        assert!(wide_literal(&[0]).is_err());
        assert!(wide_literal(&[0, 0xd8]).is_err());
        Ok(())
    }

    #[test]
    fn set_initializers_follow_ordinal_aliases_and_reject_undeclared_bits() -> Result<()> {
        let text = "unit A; interface type TIndex = 0..3; TFlags = set of TIndex; // @size 1\n TChoice = (First, Middle=2, Last); // @size 1\n TAlias = TChoice; TChoices = set of TAlias; // @size 1\n TBand = Middle..Last; TBands = set of TBand; // @size 1\n implementation end.";
        let declarations = Parser::new(text, "A.pas", true, None)?
            .document(false)?
            .children
            .into_iter()
            .filter_map(|n| n.declaration)
            .collect();
        let mut compiler = Compiler::new(declarations)?;
        let mut decode = |typ: &str, bits: u8| {
            value(
                &mut compiler,
                &typ.into(),
                &[bits],
                0,
                &BTreeMap::new(),
                &mut BTreeSet::new(),
            )
        };
        assert_eq!(decode("TFlags", 0b1001)?, "[0, 3]");
        assert!(decode("TFlags", 0b1_0000).is_err());
        assert_eq!(decode("TChoices", 0b1001)?, "[First, Last]");
        assert!(decode("TChoices", 0b0010).is_err());
        assert_eq!(decode("TBands", 0b1100)?, "[Middle, Last]");
        assert!(decode("TBands", 0b0001).is_err());
        Ok(())
    }

    #[test]
    fn wide_initializers_follow_record_fields_in_array_storage() -> Result<()> {
        let text = "unit A; interface type TEntry = record // @size $8\n Name: WideString; // @offset 0\n Rate: Single; // @offset 4\n end; TEntries = array[1..2] of TEntry; implementation end.";
        let declarations = Parser::new(text, "A.pas", true, None)?
            .document(false)?
            .children
            .into_iter()
            .filter_map(|n| n.declaration)
            .collect();
        let mut compiler = Compiler::new(declarations)?;
        let mut bytes = vec![0; 16];
        bytes[4..8].copy_from_slice(&1.5f32.to_le_bytes());
        bytes[12..16].copy_from_slice(&2.5f32.to_le_bytes());
        let wide = BTreeMap::from([
            (
                0x401000,
                "Первый".encode_utf16().flat_map(u16::to_le_bytes).collect(),
            ),
            (
                0x401008,
                "Второй".encode_utf16().flat_map(u16::to_le_bytes).collect(),
            ),
        ]);
        let mut consumed = BTreeSet::new();
        assert_eq!(
            value(
                &mut compiler,
                &"TEntries".into(),
                &bytes,
                0x401000,
                &wide,
                &mut consumed
            )?,
            "((Name: 'Первый'; Rate: 1.5), (Name: 'Второй'; Rate: 2.5))"
        );
        assert_eq!(consumed, wide.keys().copied().collect());
        bytes[0] = 1;
        assert!(
            value(
                &mut compiler,
                &"TEntries".into(),
                &bytes,
                0x401000,
                &wide,
                &mut BTreeSet::new()
            )
            .is_err()
        );
        Ok(())
    }
}
