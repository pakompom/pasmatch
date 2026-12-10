//! Semantic identities used by relocation proofs. Display text is reserved for diagnostics.
use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TableKind {
    Targets,
    Indices,
    Assembler,
}
impl TableKind {
    pub(super) fn parse(value: &str) -> Option<Self> {
        Some(match value {
            "case_targets" => Self::Targets,
            "case_indices" => Self::Indices,
            "asm_data" => Self::Assembler,
            _ => return None,
        })
    }
    fn spelling(self) -> &'static str {
        match self {
            Self::Targets => "case_targets",
            Self::Indices => "case_indices",
            Self::Assembler => "asm_data",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LiteralKind {
    Raw,
    AnsiString,
    WideString,
    CString,
    Guid,
}
impl LiteralKind {
    fn spelling(self) -> &'static str {
        match self {
            Self::Raw => "literal",
            Self::AnsiString => "ansistring",
            Self::WideString => "widestring",
            Self::CString => "cstring",
            Self::Guid => "interface-guid",
        }
    }
}

/// Complete language-specific payloads of a Win32 string resource, in language order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceString(pub(super) Vec<(u32, Vec<u8>)>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Identity {
    Symbol(String),
    Class(String),
    Vmt(String),
    Import(String),
    Local(usize),
    BodyOffset(u32),
    Table(TableKind, usize),
    CatchAll,
    Literal(LiteralKind, Vec<u8>),
    Rtti(String),
    ResourceString(ResourceString),
    Reference(Box<Self>),
    StockOverload {
        name: String,
        native: u32,
    },
    TrailingLiteral {
        owner: u32,
        offset: u32,
    },
    Constant {
        native: u32,
        size: usize,
        digest: [u8; 32],
    },
    Offset(Box<Self>, i64),
    Unknown {
        image: Option<usize>,
        address: u32,
    },
}

impl Identity {
    pub(super) fn named(name: String) -> Self {
        if let Some(class) = name.strip_prefix("class:") {
            Self::Class(class.into())
        } else if let Some(class) = name.strip_prefix("vmt:") {
            Self::Vmt(class.into())
        } else {
            Self::Symbol(name)
        }
    }
    pub fn symbol_name(&self) -> Option<&str> {
        match self {
            Self::Symbol(name) => Some(name),
            _ => None,
        }
    }
    pub fn is_symbol(&self, name: &str) -> bool {
        self.symbol_name()
            .is_some_and(|s| s.eq_ignore_ascii_case(name))
    }
    pub fn is_resolved(&self) -> bool {
        match self {
            Self::Unknown { .. } => false,
            Self::Offset(base, _) | Self::Reference(base) => base.is_resolved(),
            _ => true,
        }
    }
    pub fn is_local(&self) -> bool {
        matches!(self, Self::Local(_))
    }
    pub fn is_internal(&self) -> bool {
        matches!(self, Self::Local(_) | Self::BodyOffset(_) | Self::Table(..))
    }
    pub fn is_import(&self) -> bool {
        matches!(self, Self::Import(_))
    }
    pub fn offset(self, offset: i64) -> Self {
        Self::Offset(Box::new(self), offset)
    }

    pub fn string_literal(&self) -> Option<String> {
        match self {
            Self::Literal(LiteralKind::WideString, bytes) if bytes.len().is_multiple_of(2) => {
                String::from_utf16(
                    &bytes
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .copied()
                        .map(u16::from_le_bytes)
                        .collect::<Vec<_>>(),
                )
                .ok()
            }
            Self::Literal(LiteralKind::AnsiString, bytes) if bytes.is_ascii() => {
                String::from_utf8(bytes.clone()).ok()
            }
            _ => None,
        }
    }
}

impl fmt::Display for Identity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Symbol(value) | Self::Rtti(value) => f.write_str(value),
            Self::ResourceString(strings) => {
                f.write_str("resourcestring:")?;
                for (i, (language, bytes)) in strings.0.iter().enumerate() {
                    if i > 0 {
                        f.write_str(";")?;
                    }
                    write!(f, "{language}:{}", super::symbols::hex(bytes))?;
                }
                Ok(())
            }
            Self::Reference(value) => {
                let kind = match value.as_ref() {
                    Self::Rtti(_) => "rtti",
                    Self::ResourceString(_) => "resource-string",
                    Self::Symbol(_) | Self::Vmt(_) | Self::Class(_) => "global",
                    _ => "constant",
                };
                write!(f, "{kind}-reference:{value}")
            }
            Self::StockOverload { name, native } => write!(f, "stock-overload:{name}@{native:#x}"),
            Self::TrailingLiteral { owner, offset } => {
                write!(f, "trailing-literal:{owner:#x}+{offset:#x}")
            }
            Self::Constant {
                native,
                size,
                digest,
            } => write!(
                f,
                "constant:{native:#x}:{size}:{}",
                super::symbols::hex(digest)
            ),
            Self::Class(name) => write!(f, "class:{name}"),
            Self::Vmt(name) => write!(f, "vmt:{name}"),
            Self::Import(name) => write!(f, "import:{name}"),
            Self::BodyOffset(offset) => write!(f, "body+{offset:#x}"),
            Self::Local(index) => write!(f, "local:{index}"),
            Self::Table(kind, index) => write!(f, "{}:{index}", kind.spelling()),
            Self::CatchAll => f.write_str("exception:catch-all"),
            Self::Literal(kind, bytes) => {
                write!(f, "{}:", kind.spelling())?;
                if *kind == LiteralKind::Raw {
                    write!(f, "{}:", bytes.len())?;
                }
                for byte in bytes {
                    write!(f, "{byte:02x}")?;
                }
                Ok(())
            }
            Self::Offset(base, offset) => write!(
                f,
                "{base}+{}{:#x}",
                if *offset < 0 { "-" } else { "" },
                offset.unsigned_abs()
            ),
            Self::Unknown { image, address } => write!(
                f,
                "unknown:{}{address:#x}",
                match image {
                    Some(0) => "native:",
                    Some(_) => "rebuilt:",
                    None => "",
                }
            ),
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn tagged_identities_round_trip_without_changing_proof_categories() {
        for identity in [
            Identity::Symbol("Unit.Entry".into()),
            Identity::Class("TObject".into()),
            Identity::Vmt("TObject".into()),
            Identity::Import("kernel32.dll!LoadLibraryA".into()),
            Identity::Local(4),
            Identity::Table(TableKind::Indices, 1),
            Identity::Table(TableKind::Assembler, 0),
            Identity::CatchAll,
            Identity::Literal(LiteralKind::AnsiString, b"Hello\0".to_vec()),
            Identity::Literal(LiteralKind::Raw, vec![1, 2, 3]),
            Identity::Rtti("rtti:record:4:[]".into()),
            Identity::Reference(Box::new(
                Identity::Literal(LiteralKind::Raw, vec![0; 4]).offset(1),
            )),
            Identity::TrailingLiteral {
                owner: 0x1000,
                offset: 0x20,
            },
            Identity::Symbol("Unit.Array".into()).offset(-4),
            Identity::Unknown {
                image: Some(1),
                address: 0x1234,
            },
        ] {
            let encoded = serde_json::to_string(&identity).unwrap();
            assert_eq!(
                serde_json::from_str::<Identity>(&encoded).unwrap(),
                identity
            );
        }
    }
    #[test]
    fn symbol_spelling_cannot_grant_a_local_or_import_proof() {
        assert!(
            !Identity::Unknown {
                image: None,
                address: 0x1234
            }
            .offset(4)
            .is_resolved()
        );
        assert!(!Identity::Symbol("local:1".into()).is_internal());
        assert!(!Identity::Symbol("import:kernel32.dll!ExitProcess".into()).is_import());
        assert!(Identity::Local(1).is_internal());
        for text in [
            "local:1",
            "import:kernel32.dll!ExitProcess",
            "class:TObject",
        ] {
            let identity = Identity::Symbol(text.into());
            let encoded = serde_json::to_string(&identity).unwrap();
            assert_eq!(
                serde_json::from_str::<Identity>(&encoded).unwrap(),
                identity
            );
        }
    }
}
