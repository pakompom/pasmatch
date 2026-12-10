//! Pascal declaration types. Serde retains the manifest representation used by adapters and caches.
use super::*;
use crate::pascal::model::DeclData;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Bounds<T> {
    pub lower: T,
    pub upper: T,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Range {
    #[serde(rename = "subrange")]
    Ordinals(Bounds<i64>),
    #[serde(rename = "enum_range")]
    Names(Bounds<String>),
}
impl Range {
    pub(super) fn bounds(&self, compiler: &Compiler) -> Result<(i64, i64)> {
        match self {
            Self::Ordinals(b) => Ok((b.lower, b.upper)),
            Self::Names(b) => compiler
                .resolve_ordinal_range(&b.lower, &b.upper)
                .map(|(_, lo, hi)| (lo, hi)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum ArrayIndex {
    Ordinals { lower: i64, count: i64 },
    Type { index: Box<TypeExpr> },
}
impl ArrayIndex {
    pub(crate) fn inclusive(lower: i64, upper: i64) -> Result<Self> {
        ensure!(upper >= lower, "empty/reversed array range");
        let count = upper
            .checked_sub(lower)
            .and_then(|n| n.checked_add(1))
            .context("array count overflow")?;
        Ok(Self::Ordinals { lower, count })
    }
    pub(super) fn bounds(&self, compiler: &Compiler) -> Result<(i64, i64)> {
        match self {
            Self::Type { index } => compiler.ordinal_bounds(index, &mut BTreeSet::new()),
            Self::Ordinals { lower, count } => Ok((*lower, Self::upper(*lower, *count)?)),
        }
    }
    pub(crate) fn upper(lower: i64, count: i64) -> Result<i64> {
        ensure!(count > 0, "empty/reversed array range");
        lower
            .checked_add(count - 1)
            .context("array bounds overflow")
    }
    pub(super) fn count(&self, compiler: &Compiler) -> Result<i64> {
        let (lo, hi) = self.bounds(compiler)?;
        hi.checked_sub(lo)
            .and_then(|n| n.checked_add(1))
            .context("array count overflow")
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(from = "ArraySpec")]
pub struct FixedArray {
    pub array: Box<TypeExpr>,
    #[serde(flatten)]
    pub bounds: ArrayIndex,
}

// Deserialize the two complete wire shapes separately. Flattening a map into an
// untagged enum would discard extra keys, including conflicting ordinal bounds.
#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum ArraySpec {
    Counted {
        array: Box<TypeExpr>,
        lower: i64,
        count: i64,
    },
    Indexed {
        array: Box<TypeExpr>,
        index: Box<TypeExpr>,
    },
}
impl From<ArraySpec> for FixedArray {
    fn from(spec: ArraySpec) -> Self {
        match spec {
            ArraySpec::Counted {
                array,
                lower,
                count,
            } => Self {
                array,
                bounds: ArrayIndex::Ordinals { lower, count },
            },
            ArraySpec::Indexed { array, index } => Self {
                array,
                bounds: ArrayIndex::Type { index },
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum SetDomain {
    Named(String),
    Ordinals(Bounds<i64>),
    Members {
        members: Vec<(String, i64)>,
        spelling: String,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Parameter {
    pub name: String,
    #[serde(rename = "type")]
    pub typ: TypeExpr,
    pub mode: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default: Option<String>,
}
fn same_spelling(left: &str, right: &str) -> bool {
    left.eq_ignore_ascii_case(right)
        || (!left.is_ascii() || !right.is_ascii()) && left.to_lowercase() == right.to_lowercase()
}
impl Parameter {
    pub(crate) fn same_signature(&self, other: &Self) -> bool {
        self.mode == other.mode
            && same_spelling(&self.name, &other.name)
            && self.typ.same_signature(&other.typ)
    }
    pub(super) fn implicit(name: &str, typ: TypeExpr, mode: &str) -> Self {
        Self {
            name: name.into(),
            typ,
            mode: mode.into(),
            default: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Callable {
    pub routine_kind: String,
    pub params: Vec<Parameter>,
    pub result: TypeExpr,
    pub abi: Option<String>,
    pub of_object: bool,
}
impl Callable {
    pub(super) fn procedure(&self, name: &str, source: &str, context: bool) -> Decl {
        let mut params = Vec::with_capacity(self.params.len() + usize::from(context));
        if context {
            params.push(Parameter::implicit("Context", "Pointer".into(), "value"));
        }
        params.extend_from_slice(&self.params);
        Decl {
            kind: DeclKind::Routine,
            name: name.into(),
            source: source.into(),
            data: Box::new(DeclData {
                abi: self.abi.clone(),
                routine_kind: Some(self.routine_kind.clone()),
                result: self.result.clone(),
                params,
                ..Default::default()
            }),
            meta: Default::default(),
            start: 0,
            end: 0,
            closing: None,
            type_span: None,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum TypeExpr {
    #[serde(rename = "source_type")]
    Source(String),
    Pointer(Box<Self>),
    #[serde(rename = "classref")]
    ClassRef(String),
    Vmt(String),
    OpenArray(Box<Self>),
    DynamicArray(Box<Self>),
    Set(SetDomain),
    File(Box<Self>),
    Callable(Box<Callable>),
    #[serde(untagged)]
    Range(Range),
    #[serde(untagged)]
    ShortString {
        shortstring: u8,
        #[serde(skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    #[serde(untagged)]
    Array(FixedArray),
    #[serde(untagged)]
    Named(String),
    #[default]
    #[serde(untagged)]
    Untyped,
}

impl TypeExpr {
    pub fn named(&self) -> Option<&str> {
        match self {
            Self::Named(name) => Some(name),
            _ => None,
        }
    }
    pub fn is_untyped(&self) -> bool {
        matches!(self, Self::Untyped)
    }
    pub fn callable(&self) -> Option<&Callable> {
        match self {
            Self::Callable(signature) => Some(signature),
            _ => None,
        }
    }
    pub fn pointee(&self) -> Option<&TypeExpr> {
        match self {
            Self::Pointer(target) => Some(target),
            _ => None,
        }
    }
    pub(crate) fn element(&self) -> Option<&TypeExpr> {
        match self {
            Self::Array(FixedArray { array, .. }) => Some(array),
            _ => None,
        }
    }
    pub(crate) fn contains_name(&self, predicate: &impl Fn(&str) -> bool) -> bool {
        match self {
            Self::Named(name) | Self::ClassRef(name) | Self::Set(SetDomain::Named(name)) => {
                predicate(name)
            }
            Self::Pointer(t) | Self::DynamicArray(t) | Self::OpenArray(t) | Self::File(t) => {
                t.contains_name(predicate)
            }
            Self::Array(FixedArray { array, bounds }) => {
                array.contains_name(predicate)
                    || matches!(bounds, ArrayIndex::Type {index} if index.contains_name(predicate))
            }
            Self::Callable(sig) => {
                sig.result.contains_name(predicate)
                    || sig.params.iter().any(|p| p.typ.contains_name(predicate))
            }
            _ => false,
        }
    }
    /// Delphi identifiers are case-insensitive, including those nested inside a procedural type.
    pub(crate) fn same_signature(&self, other: &Self) -> bool {
        if self == other {
            return true;
        }
        match (self, other) {
            (Self::Named(a), Self::Named(b))
            | (Self::Source(a), Self::Source(b))
            | (Self::Vmt(a), Self::Vmt(b))
            | (Self::ClassRef(a), Self::ClassRef(b)) => same_spelling(a, b),
            (Self::Pointer(a), Self::Pointer(b))
            | (Self::OpenArray(a), Self::OpenArray(b))
            | (Self::DynamicArray(a), Self::DynamicArray(b))
            | (Self::File(a), Self::File(b)) => a.same_signature(b),
            (Self::Range(Range::Names(a)), Self::Range(Range::Names(b))) => {
                same_spelling(&a.lower, &b.lower) && same_spelling(&a.upper, &b.upper)
            }
            (
                Self::Array(FixedArray {
                    array: a,
                    bounds: i,
                }),
                Self::Array(FixedArray {
                    array: b,
                    bounds: j,
                }),
            ) => {
                a.same_signature(b)
                    && (i == j
                        || matches!((i,j),(ArrayIndex::Type{index:a}, ArrayIndex::Type{index:b}) if a.same_signature(b)))
            }
            (Self::Set(SetDomain::Named(a)), Self::Set(SetDomain::Named(b))) => same_spelling(a, b),
            (
                Self::Set(SetDomain::Members {
                    members: a,
                    spelling: x,
                }),
                Self::Set(SetDomain::Members {
                    members: b,
                    spelling: y,
                }),
            ) => {
                same_spelling(x, y)
                    && a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|((n, v), (m, w))| v == w && same_spelling(n, m))
            }
            (Self::Callable(a), Self::Callable(b)) => {
                a.routine_kind == b.routine_kind
                    && a.of_object == b.of_object
                    && a.abi == b.abi
                    && a.result.same_signature(&b.result)
                    && a.params.len() == b.params.len()
                    && a.params
                        .iter()
                        .zip(&b.params)
                        .all(|(a, b)| a.same_signature(b) && a.default == b.default)
            }
            _ => false,
        }
    }
    pub(crate) fn resolve_names(
        &mut self,
        f: &mut impl FnMut(&mut String) -> Result<()>,
    ) -> Result<()> {
        match self {
            Self::Named(name) | Self::ClassRef(name) | Self::Set(SetDomain::Named(name)) => {
                f(name)?
            }
            Self::Pointer(t) | Self::DynamicArray(t) | Self::OpenArray(t) | Self::File(t) => {
                t.resolve_names(f)?
            }
            Self::Array(FixedArray { array, bounds }) => {
                array.resolve_names(f)?;
                if let ArrayIndex::Type { index } = bounds {
                    index.resolve_names(f)?;
                }
            }
            Self::Callable(sig) => {
                sig.result.resolve_names(f)?;
                for p in &mut sig.params {
                    p.typ.resolve_names(f)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}
impl From<&str> for TypeExpr {
    fn from(name: &str) -> Self {
        Self::Named(name.into())
    }
}
impl std::fmt::Display for TypeExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", json!(self))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signatures_keep_unicode_identifier_case_insensitivity() {
        let left = Parameter::implicit("Название", "ТИП".into(), "const");
        let right = Parameter::implicit("название", "тип".into(), "const");
        assert!(left.same_signature(&right));
    }

    #[test]
    fn recursive_pascal_types_round_trip_through_the_adapter_schema() -> Result<()> {
        for spec in [
            Value::Null,
            json!("Integer"),
            json!({"source_type":"record A: Byte end"}),
            json!({"pointer":{"array":"Byte","count":3,"lower":-1}}),
            json!({"array":{"dynamic_array":"AnsiString"},"index":{"enum_range":{"lower":"Red","upper":"Blue"}}}),
            json!({"open_array":{"shortstring":255,"source_type":"ShortString"}}),
            json!({"file":null}),
            json!({"set":{"members":[["First",0],["Last",2]],"spelling":"(First, Last = 2)"}}),
            json!({"set":"TFlag"}),
            json!({"set":{"lower":0,"upper":12}}),
            json!({"subrange":{"lower":-3,"upper":3}}),
            json!({"callable":{
                "routine_kind":"function","params":[{"name":"A","type":null,"mode":"const"}],
                "result":{"classref":"TObject"},"abi":null,"of_object":true
            }}),
            json!({"vmt":"TObject_VMT"}),
        ] {
            let typ: TypeExpr =
                serde_json::from_value(spec.clone()).with_context(|| spec.to_string())?;
            assert_eq!(json!(typ), spec);
        }
        for spec in [
            json!({"pointer":"Byte","dynamic_array":"Byte"}),
            json!({"array":"Byte","lower":0,"count":3,"index":"Other"}),
            json!({"array":"Byte","lower":0}),
            json!({"shortstring":256}),
            json!({"callable":{"result":"Integer"}}),
            json!({"unknown":"Byte"}),
        ] {
            assert!(
                serde_json::from_value::<TypeExpr>(spec.clone()).is_err(),
                "{spec}"
            );
        }
        Ok(())
    }
}
