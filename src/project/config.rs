//! The project manifest shared by source discovery, compiler hosts and matching.
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct ProjectConfig {
    pub project: Paths,
    pub compiler: CompilerSettings,
    pub target: Target,
    pub analysis: Analysis,
}

impl ProjectConfig {
    pub fn read(root: &Path) -> Result<Self> {
        let path = root.join("project.toml");
        toml::from_str(&fs::read_to_string(&path)?)
            .with_context(|| format!("Reading {}", path.display()))
    }
}

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Paths {
    pub source: Option<PathBuf>,
    pub binary: Option<PathBuf>,
    pub cache: Option<PathBuf>,
    pub database: Option<PathBuf>,
    pub bindings: Option<PathBuf>,
    pub toolchain: Option<PathBuf>,
    pub program: Option<String>,
    pub exclude_source_directories: Vec<PathBuf>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Target {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub build: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub size: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dynamic_array_rtti: Option<DynamicArrayRtti>,
}

#[derive(Debug, Copy, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DynamicArrayRtti {
    Legacy,
    #[default]
    Extended,
}

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Analysis {
    pub match_linked_image: bool,
    pub match_unit_entries: bool,
    pub match_stock_library: bool,
    pub match_import_thunks: bool,
    pub scaffold_layouts: bool,
}

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct CompilerVariant {
    pub executable: Option<String>,
    pub library: Option<String>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct CompilerSettings {
    #[serde(flatten)]
    pub variant: CompilerVariant,
    pub workers: BTreeMap<String, CompilerVariant>,
    pub wine: Option<String>,
    pub wibo: Option<String>,
    pub bottle: Option<String>,
    pub prefix: Option<String>,
    pub flags: Option<Vec<String>>,
    pub no_config: Option<bool>,
    pub source_encoding: Option<String>,
    pub source_crlf: bool,
    pub locale: Option<String>,
    pub vendor_sources: Vec<String>,
    pub raw_vendor_sources: Vec<String>,
    pub vendor_source_aliases: BTreeMap<String, String>,
    pub form_resources: Option<String>,
    pub metadata_units: Vec<String>,
    pub precompiled_units: Vec<String>,
    pub cached_units: Vec<String>,
    pub library_sources: Vec<PathBuf>,
    pub layout_worker: Option<String>,
    pub dynamic_array_rtti: DynamicArrayRtti,
    pub stock_match_sources: Vec<ReferenceInput>,
    pub stock_match_workers: Vec<String>,
    pub implementation_types: ImplementationTypes,
    pub source_method_order: bool,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum ReferenceInput {
    Distribution(PathBuf),
    Upstream {
        path: PathBuf,
        vendor_sources: Vec<PathBuf>,
        #[serde(default)]
        preserve_source_bytes: bool,
        #[serde(default)]
        source_aliases: BTreeMap<String, String>,
    },
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(untagged, expecting = "a boolean or an array of unit names")]
pub enum ImplementationTypes {
    All(bool),
    Units(Vec<String>),
}
impl Default for ImplementationTypes {
    fn default() -> Self {
        Self::All(false)
    }
}
impl ImplementationTypes {
    pub fn includes(&self, path: &Path) -> bool {
        match self {
            Self::All(enabled) => *enabled,
            Self::Units(units) => path
                .file_stem()
                .and_then(|s| s.to_str())
                .is_some_and(|stem| units.iter().any(|u| u.eq_ignore_ascii_case(stem))),
        }
    }
}
