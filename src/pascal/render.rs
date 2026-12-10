//! Pascal type spellings used by retained-routine anchors and diagnostics.
use super::types::{ArrayIndex, FixedArray, Range, SetDomain, TypeExpr};
use anyhow::{Result, bail};

pub fn spelling(spec: &TypeExpr) -> Result<String> {
    Ok(match spec {
        TypeExpr::Named(name) | TypeExpr::Source(name) => name.into(),
        TypeExpr::ShortString {
            source_type: Some(source),
            ..
        } => source.into(),
        TypeExpr::ShortString {
            shortstring: capacity,
            source_type: None,
        } => format!("string[{capacity}]"),
        TypeExpr::File(t) if t.is_untyped() => "file".into(),
        TypeExpr::File(t) => format!("file of {}", spelling(t)?),
        TypeExpr::Range(Range::Ordinals(b)) => format!("{}..{}", b.lower, b.upper),
        TypeExpr::Range(Range::Names(b)) => format!("{}..{}", b.lower, b.upper),
        TypeExpr::Pointer(t) => format!("^{}", spelling(t)?),
        TypeExpr::DynamicArray(t) | TypeExpr::OpenArray(t) => format!("array of {}", spelling(t)?),
        TypeExpr::ClassRef(name) => format!("class of {name}"),
        TypeExpr::Array(FixedArray {
            array: t,
            bounds: index,
        }) => {
            let bounds = match index {
                ArrayIndex::Type { index } => spelling(index)?,
                ArrayIndex::Ordinals { lower, count } => {
                    format!("{lower}..{}", ArrayIndex::upper(*lower, *count)?)
                }
            };
            format!("array[{bounds}] of {}", spelling(t)?)
        }
        TypeExpr::Set(t) => {
            let element = match t {
                SetDomain::Named(name) | SetDomain::Members { spelling: name, .. } => {
                    name.to_owned()
                }
                SetDomain::Ordinals(b) => format!("{}..{}", b.lower, b.upper),
            };
            format!("set of {element}")
        }
        TypeExpr::Callable(sig) => {
            let mut result = sig.routine_kind.clone();
            let mut params = Vec::new();
            for param in &sig.params {
                let mut text = String::new();
                let mode = param.mode.as_str();
                if mode != "value" {
                    text.push_str(mode);
                    text.push(' ');
                }
                text.push_str(&param.name);
                if !param.typ.is_untyped() {
                    text.push_str(": ");
                    text.push_str(&spelling(&param.typ)?);
                }
                if let Some(default) = param.default.as_deref() {
                    text.push_str(" = ");
                    text.push_str(default);
                }
                params.push(text);
            }
            if !params.is_empty() {
                result.push_str(&format!("({})", params.join("; ")));
            }
            if !sig.result.is_untyped() {
                result.push_str(": ");
                result.push_str(&spelling(&sig.result)?);
            }
            if sig.of_object {
                result.push_str(" of object");
            }
            if let Some(abi) = &sig.abi {
                result.push_str("; ");
                result.push_str(abi);
            }
            result
        }
        TypeExpr::Untyped | TypeExpr::Vmt(_) => bail!("No Pascal type spelling for {spec}"),
    })
}
