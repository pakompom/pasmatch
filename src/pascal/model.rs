//! Source tree and declaration interchange schema shared with the Python adapters.
use super::{
    lexer::Token,
    types::{Parameter, TypeExpr},
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
#[derive(Debug, Copy, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DeclKind {
    Routine,
    Alias,
    Class,
    Interface,
    Object,
    Record,
    Enum,
    Global,
    Constant,
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Annotations {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub addr: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub codeend: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub indirect: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub size: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub slot: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dmt: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stackpop: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ida: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub identity: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub methodorder: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub countedstack: Option<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub partial: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub nameonly: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub unbound: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub calls: Vec<u32>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub indexrefs: Vec<u32>,
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Field {
    pub name: String,
    #[serde(rename = "type")]
    pub typ: TypeExpr,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub visibility: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_position: Option<usize>,
    #[serde(skip_serializing_if = "std::ops::Not::not", default)]
    pub variant: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub variant_skip: Option<usize>,
}
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct Property {
    pub name: String,
    #[serde(rename = "type")]
    pub typ: TypeExpr,
    pub params: Vec<Parameter>,
    pub source_position: usize,
    pub visibility: String,
    #[serde(skip_serializing_if = "std::ops::Not::not", default)]
    pub nodefault: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not", default)]
    pub default_indexed: bool,
    #[serde(flatten)]
    pub accessors: std::collections::BTreeMap<String, String>,
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct DeclData {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub abi: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub routine_kind: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub method_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pascal_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub local_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub c_type_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parent: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initializer: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub absolute: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub external: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub guid: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub guid_value: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub visibility: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub binding_symbol: Option<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub class_method: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub of_object: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub interface_method: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub nested: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub implementation: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub packed: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub opaque: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub value_object: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub source_local: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub resourcestring: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub interfaces: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub directives: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<Field>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub params: Vec<Parameter>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub properties: Vec<Property>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub members: Vec<(String, i64)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub methods: Vec<Decl>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub binding_address: Option<u32>,
    #[serde(rename = "type", skip_serializing_if = "TypeExpr::is_untyped")]
    pub typ: TypeExpr,
    #[serde(skip_serializing_if = "TypeExpr::is_untyped")]
    pub result: TypeExpr,
    #[serde(skip_serializing_if = "Value::is_null")]
    pub constant_value: Value,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Decl {
    pub name: String,
    pub kind: DeclKind,
    pub source: String,
    pub meta: Annotations,
    pub data: Box<DeclData>,
    pub start: usize,
    pub end: usize,
    pub closing: Option<usize>,
    pub type_span: Option<(usize, usize)>,
}

pub fn source_unit(source: &str) -> &str {
    let path = source.rsplit_once(':').map_or(source, |p| p.0);
    std::path::Path::new(path)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
}

impl Decl {
    pub fn pascal_type_name(&self) -> &str {
        self.name
            .rsplit_once('.')
            .map_or(&self.name, |(_, local)| local)
    }

    pub fn c_type_name(&self) -> &str {
        self.data.c_type_name.as_deref().unwrap_or(&self.name)
    }

    pub fn source_unit(&self) -> &str {
        source_unit(&self.source)
    }

    /// A free routine can have a project-wide analysis name and a unit-local Delphi spelling.
    pub fn unit_routine_name(&self) -> Option<&str> {
        self.data
            .local_name
            .as_deref()
            .filter(|_| !self.data.nested)
    }

    pub fn source_routine_name(&self) -> &str {
        self.unit_routine_name().unwrap_or(&self.name)
    }

    pub fn is_storage(&self) -> bool {
        matches!(self.kind, DeclKind::Constant | DeclKind::Global)
    }

    pub fn can_share_type_layout(&self) -> bool {
        matches!(self.kind, DeclKind::Alias | DeclKind::Enum)
            || self.kind == DeclKind::Class
                && !self.data.opaque
                && self.data.fields.is_empty()
                && self.data.methods.is_empty()
                && self.data.properties.is_empty()
                && self.data.interfaces.is_empty()
    }

    pub fn pascal_method_name(&self) -> Option<&str> {
        self.data
            .pascal_name
            .as_deref()
            .or(self.data.method_name.as_deref())
    }

    pub fn is_overload(&self) -> bool {
        self.data.directives.iter().any(|d| d == "overload")
    }

    pub fn pascal_routine_name(&self) -> &str {
        self.pascal_method_name()
            .unwrap_or_else(|| self.source_routine_name())
    }

    pub fn is_direct_overload(&self) -> bool {
        self.is_overload()
            && self.meta.slot.is_none()
            && self.meta.dmt.is_none()
            && !self
                .data
                .directives
                .iter()
                .any(|d| matches!(d.as_str(), "virtual" | "override" | "dynamic" | "abstract"))
            && matches!(
                self.data.routine_kind.as_deref(),
                Some("function" | "procedure")
            )
    }

    pub fn virtual_overload_slot(&self) -> Option<u32> {
        let slot = u32::try_from(self.meta.slot?).ok()?;
        self.is_overload().then_some(slot)
    }

    pub fn is_inline_helper(&self) -> bool {
        self.kind == DeclKind::Routine
            && self.meta.addr.is_none()
            && self.data.owner.is_none()
            && self.data.external.is_none()
            && matches!(
                self.data.routine_kind.as_deref(),
                Some("function" | "procedure")
            )
            && self.data.directives.iter().any(|d| d == "inline")
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct Node {
    pub kind: String,
    pub first: Token,
    pub last: Token,
    pub children: Vec<Node>,
    pub declaration: Option<Decl>,
    pub value: Option<String>,
}

impl Node {
    pub fn visit(&self, visitor: &mut impl FnMut(&Node)) {
        visitor(self);
        for child in &self.children {
            child.visit(visitor);
        }
    }
}
