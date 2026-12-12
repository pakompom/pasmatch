//! The project manifest shared by source discovery, compiler hosts and matching.
use anyhow::{Context, Result, ensure};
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
    #[serde(
        deserialize_with = "programs",
        skip_serializing_if = "BTreeMap::is_empty"
    )]
    pub programs: BTreeMap<String, Program>,
    pub compiler: CompilerSettings,
    pub target: Target,
    pub analysis: Analysis,
}

/// An additional Delphi program sharing the project's compiler and vendor units.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Program {
    pub entry: PathBuf,
    pub binary: PathBuf,
    pub worker: Option<String>,
    #[serde(default)]
    pub units: Vec<PathBuf>,
    #[serde(default)]
    pub defines: Vec<String>,
    pub forms_include: Option<PathBuf>,
}

fn program_name(name: &str) -> bool {
    name.as_bytes()
        .first()
        .is_some_and(u8::is_ascii_alphanumeric)
        && name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
}

impl Program {
    pub(crate) fn validate(&self) -> Result<()> {
        ensure!(
            self.entry
                .extension()
                .is_some_and(|s| s.eq_ignore_ascii_case("dpr"))
                && self
                    .entry
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .is_some_and(program_name),
            "Expected a named .dpr entry, got {}",
            self.entry.display()
        );
        for path in std::iter::once(&self.entry).chain(&self.units) {
            ensure!(
                !path.as_os_str().is_empty() && path.is_relative(),
                "Expected a project-relative source path, got {}",
                path.display()
            );
        }
        ensure!(
            !self.binary.as_os_str().is_empty(),
            "Missing program binary"
        );
        for symbol in &self.defines {
            ensure!(
                symbol
                    .as_bytes()
                    .first()
                    .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
                    && symbol
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || c == b'_'),
                "Invalid Pascal conditional symbol {symbol:?}"
            );
        }
        if let Some(name) = &self.forms_include {
            ensure!(
                name.file_name() == Some(name.as_os_str())
                    && name
                        .extension()
                        .is_some_and(|s| s.eq_ignore_ascii_case("inc"))
                    && name
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .is_some_and(program_name),
                "Expected a .inc filename for forms_include, got {}",
                name.display()
            );
        }
        Ok(())
    }
}

fn programs<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<BTreeMap<String, Program>, D::Error> {
    use serde::de::Error;
    let programs = BTreeMap::<String, Program>::deserialize(deserializer)?;
    for (name, program) in &programs {
        if !program_name(name) {
            return Err(D::Error::custom(format!("Invalid program name {name:?}")));
        }
        program.validate().map_err(D::Error::custom)?;
    }
    Ok(programs)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn named_programs_leave_the_primary_program_unchanged() -> Result<()> {
        let legacy = "[project]\nprogram = 'Main.dpr'\n";
        assert!(toml::from_str::<ProjectConfig>(legacy)?.programs.is_empty());
        let config: ProjectConfig = toml::from_str(&format!(
            "{legacy}
            [programs.test-tool]
            worker = 'tools'
            entry = 'tools/Utility.dpr'
            binary = 'game/Utility.exe'
        "
        ))?;
        assert_eq!(config.project.program.as_deref(), Some("Main.dpr"));
        let utility = &config.programs["test-tool"];
        assert_eq!(utility.worker.as_deref(), Some("tools"));
        assert_eq!(utility.entry, Path::new("tools/Utility.dpr"));
        assert!(utility.units.is_empty() && utility.defines.is_empty());
        assert!(utility.forms_include.is_none());
        Ok(())
    }

    #[test]
    fn rejects_invalid_program_names_and_compiler_inputs() {
        let valid = "[programs.tool]\nentry = 'Tool.dpr'\nbinary = 'Tool.exe'\n";
        for manifest in [
            valid.replace("programs.tool", "programs.'../other'"),
            valid.replace("Tool.dpr", "Tool.pas"),
            valid.replace("Tool.dpr", "/absolute/Tool.dpr"),
            format!("{valid}defines = ['NAME;EXTRA']"),
            format!("{valid}defines = ['1NAME']"),
            format!("{valid}forms_include = '../Outside.inc'"),
            format!("{valid}forms_include = 'Tool.dpr'"),
        ] {
            assert!(
                toml::from_str::<ProjectConfig>(&manifest).is_err(),
                "{manifest}"
            );
        }
    }
}
