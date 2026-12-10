use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const INDEX_VERSION: u32 = 4;
pub const RESULT_VERSION: u32 = 1;

#[derive(Deserialize)]
pub struct Inventory {
    pub sha256: String,
    pub functions: Vec<Boundary>,
}

#[derive(Deserialize)]
pub struct Boundary {
    pub ea: u32,
    pub name: String,
    pub chunks: Vec<(u32, u32)>,
    pub instructions: Vec<(u32, u32)>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct CallSite {
    /// Index in the coarse/fine instruction sequences (NOPs are excluded).
    pub instruction: u32,
    pub target: u32,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct StringSite {
    /// Index in the coarse/fine instruction sequences (NOPs are excluded).
    pub instruction: u32,
    pub text: String,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Function {
    pub ea: u32,
    pub name: String,
    pub unit: String,
    pub category: String,
    pub original: Option<u32>,
    pub maintained: bool,
    pub bytes: u32,
    pub exact: String,
    pub coarse: Vec<u64>,
    pub fine: Vec<u64>,
    pub ops: Vec<u64>,
    pub calls: Vec<u32>,
    /// Direct calls and tail calls, in instruction order, retaining repetition.
    #[serde(default)]
    pub call_sites: Vec<CallSite>,
    /// Absolute code references, including callbacks, separate from direct calls.
    #[serde(default)]
    pub code_sites: Vec<CallSite>,
    pub strings: Vec<String>,
    /// Literal references in instruction order, retaining repetition.
    #[serde(default)]
    pub string_sites: Vec<StringSite>,
    pub imports: Vec<String>,
    pub classes: Vec<String>,
    pub cfg: [u32; 4],
}

#[derive(Serialize, Deserialize)]
pub struct Index {
    pub version: u32,
    pub sha256: String,
    pub recipe: String,
    pub binary: String,
    #[serde(default)]
    pub label: String,
    pub unavailable_directories: Vec<usize>,
    #[serde(default)]
    pub unavailable_functions: Vec<u32>,
    pub undecoded: Vec<(u32, u32)>,
    pub functions: Vec<Function>,
    pub vmts: BTreeMap<String, BTreeMap<i32, u32>>,
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize)]
pub struct Evidence {
    pub score: f32,
    pub coarse: f32,
    pub fine: f32,
    pub opcodes: f32,
    pub cfg: f32,
    pub references: f32,
    pub shared_references: u32,
    pub context: f32,
    pub shared_edges: u32,
    /// Independent matched parents supporting call or address-taken code sites.
    #[serde(default)]
    pub call_sites: u32,
    pub left_coverage: f32,
    pub right_coverage: f32,
    pub locality: f32,
    #[serde(default)]
    pub containment: f32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Exact,
    Near,
    Binding,
    Role,
    Order,
    Expanded,
    Likely,
    Lineage,
}

#[derive(Clone, Copy, Debug)]
pub struct Assignment {
    pub target: usize,
    pub kind: Kind,
    pub margin: f32,
}

#[derive(Serialize, Deserialize)]
pub struct Alternative {
    #[serde(with = "hex")]
    pub target: u32,
    pub score: f32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assigned_to: Option<String>,
}

#[derive(Serialize, Deserialize)]
pub struct Row {
    #[serde(with = "hex")]
    pub source: u32,
    pub name: String,
    pub unit: String,
    pub category: String,
    pub maintained: bool,
    pub original: Option<String>,
    pub instructions: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_name: Option<String>,
    pub target_instructions: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kind: Option<Kind>,
    pub margin: f32,
    pub evidence: Evidence,
    #[serde(skip_serializing_if = "Vec::is_empty", default)]
    pub shared_strings: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty", default)]
    pub roles: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty", default)]
    pub alternatives: Vec<Alternative>,
}

#[derive(Default, Serialize, Deserialize)]
pub struct Validation {
    pub total: usize,
    pub matched: usize,
    pub correct: usize,
    pub wrong: Vec<[String; 3]>,
}

#[derive(Serialize, Deserialize)]
pub struct Report {
    pub version: u32,
    #[serde(default)]
    pub settings: BTreeMap<String, usize>,
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub via: Option<[String; 2]>,
    pub binaries: [String; 2],
    #[serde(default)]
    pub labels: [String; 2],
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub via_label: Option<String>,
    pub sha256: [String; 2],
    pub functions: [usize; 2],
    pub matched: usize,
    pub by_kind: BTreeMap<Kind, usize>,
    pub seconds: f64,
    pub scored_pairs: usize,
    pub holdout: Validation,
    pub rows: Vec<Row>,
}

pub fn version_label(label: &str, binary: &str) -> String {
    if !label.is_empty() {
        return label.into();
    }
    std::path::Path::new(binary)
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned()
}

impl Index {
    pub fn display_name(&self) -> String {
        version_label(&self.label, &self.binary)
    }
}

impl Report {
    pub fn display_names(&self) -> [String; 2] {
        std::array::from_fn(|i| version_label(&self.labels[i], &self.binaries[i]))
    }
}

pub fn address(ea: u32) -> String {
    format!("0x{ea:08X}")
}

pub fn parse_address(value: &str) -> anyhow::Result<u32> {
    Ok(
        if let Some(h) = value.strip_prefix("0x").or_else(|| value.strip_prefix('$')) {
            u32::from_str_radix(h, 16)?
        } else {
            value.parse()?
        },
    )
}

mod hex {
    use serde::{Deserialize, Deserializer, Serializer};
    pub fn serialize<S: Serializer>(ea: &u32, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&super::address(*ea))
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(de: D) -> Result<u32, D::Error> {
        super::parse_address(&String::deserialize(de)?).map_err(serde::de::Error::custom)
    }
}
