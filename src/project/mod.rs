//! A fresh source snapshot for one invocation, with stable unit discovery order.
use crate::pascal::model::DeclKind;
use crate::{
    pascal::model::{Decl, Node},
    pascal::types::Compiler,
    project::library::Library,
};
use anyhow::{Context, Result, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

pub struct Document {
    pub path: PathBuf,
    pub text: String,
    pub tree: Node,
    pub(crate) owned_bodies: Vec<source::Body>,
    pub(crate) source_facts: source::Facts,
}
pub struct Project {
    pub root: PathBuf,
    pub settings: config::ProjectConfig,
    pub documents: Vec<Document>,
    pub program: Option<Document>,
    pub library: Library,
    pub target_bindings: Option<bindings::TargetBindings>,
    pub compiler: Compiler,
    pub(crate) routines_by_address: BTreeMap<u32, Vec<usize>>,
    pub(crate) routines_by_name: BTreeMap<String, Vec<usize>>,
}

fn implementation_declarations(document: &Document, include_types: bool) -> Vec<Decl> {
    document
        .tree
        .children
        .iter()
        .filter(|n| n.kind == "implementation")
        .flat_map(|n| &n.children)
        .filter_map(|n| n.declaration.clone())
        .filter(|d| {
            include_types
                && matches!(
                    d.kind,
                    DeclKind::Alias
                        | DeclKind::Record
                        | DeclKind::Enum
                        | DeclKind::Class
                        | DeclKind::Interface
                )
                || (d.is_storage() || d.kind == DeclKind::Routine && d.data.owner.is_none())
                    && (d.meta.addr.is_some() || d.meta.unbound)
        })
        .map(|mut d| {
            d.data.implementation = true;
            for method in &mut d.data.methods {
                method.data.implementation = true;
            }
            d
        })
        .collect()
}

pub fn pascal_paths(root: &Path) -> Result<Vec<PathBuf>> {
    pascal_paths_excluding(root, &[])
}

fn pascal_paths_excluding(root: &Path, excluded: &[PathBuf]) -> Result<Vec<PathBuf>> {
    fn walk(root: &Path, excluded: &[PathBuf], paths: &mut Vec<PathBuf>) -> Result<()> {
        for entry in fs::read_dir(root)? {
            let path = entry?.path();
            if path.is_dir() {
                if !excluded.contains(&path) {
                    walk(&path, excluded, paths)?;
                }
            } else if path.extension().is_some_and(|e| e == "pas") {
                paths.push(path);
            }
        }
        Ok(())
    }
    let mut paths = Vec::new();
    walk(root, excluded, &mut paths)?;
    paths.sort_by(|a, b| a.file_name().cmp(&b.file_name()));
    let mut names = BTreeSet::new();
    for path in &paths {
        ensure!(
            names.insert(path.file_stem().unwrap().to_string_lossy().to_lowercase()),
            "Duplicate Pascal unit {}",
            path.display()
        );
    }
    Ok(paths)
}
impl Project {
    pub fn open(root: &Path) -> Result<Self> {
        Self::with_source(root, None)
    }
    pub fn with_source(root: &Path, source: Option<&Path>) -> Result<Self> {
        let root = root.canonicalize()?;
        let mut settings = config::ProjectConfig::read(&root)?;
        if let Some(source) = source {
            settings.project.source = Some(source.canonicalize()?);
        }
        let directory = root.join(
            settings
                .project
                .source
                .as_ref()
                .context("project source directory missing")?,
        );
        if settings.project.program.is_none() {
            let mut programs = fs::read_dir(&directory)?
                .map(|entry| entry.map(|entry| entry.path()))
                .collect::<std::io::Result<Vec<_>>>()?;
            programs.retain(|path| {
                path.is_file()
                    && path
                        .extension()
                        .is_some_and(|ext| ext.eq_ignore_ascii_case("dpr"))
            });
            ensure!(
                programs.len() <= 1,
                "Multiple Pascal programs in {}; set project.program",
                directory.display()
            );
            settings.project.program = Some(
                programs
                    .first()
                    .and_then(|path| path.file_name())
                    .and_then(|name| name.to_str())
                    .unwrap_or("Recovered.dpr")
                    .to_owned(),
            );
        }
        let mut library = Library::open(&root.join("reference/library_matches.json"))?;
        let mut target_bindings = settings
            .project
            .bindings
            .as_ref()
            .map(|path| bindings::TargetBindings::open(&root.join(path)))
            .transpose()?;
        if let Some(bindings) = &target_bindings {
            bindings.validate_inputs(
                settings.target.sha256.as_deref(),
                library.input_sha256.as_deref(),
            )?;
        }
        let mut declarations = Vec::new();
        let mut documents = Vec::new();
        let mut excluded = Vec::new();
        for path in &settings.project.exclude_source_directories {
            ensure!(
                path.components()
                    .all(|c| matches!(c, std::path::Component::Normal(_))),
                "expected relative source directory: {}",
                path.display()
            );
            excluded.push(directory.join(path));
        }
        for path in pascal_paths_excluding(&directory, &excluded)? {
            let text = fs::read_to_string(&path)?
                .replace("\r\n", "\n")
                .replace('\r', "\n");
            let source = directory.file_name().unwrap().to_string_lossy().to_string()
                + "/"
                + &path.strip_prefix(&directory)?.to_string_lossy();
            let mut document = Document::parse(path, text, &source, &library)
                .with_context(|| format!("Parsing {source}"))?;
            if let Some(bindings) = &mut target_bindings {
                bindings
                    .document(&mut document)
                    .with_context(|| format!("Binding {source}"))?;
            }
            declarations.extend(
                document
                    .tree
                    .children
                    .iter()
                    .filter_map(|n| n.declaration.clone()),
            );
            declarations.extend(implementation_declarations(
                &document,
                settings
                    .compiler
                    .implementation_types
                    .includes(&document.path),
            ));
            declarations.extend(document.nested_declarations());
            declarations.extend(document.local_data_declarations());
            documents.push(document);
        }
        ensure!(
            !documents.is_empty(),
            "no .pas headers in {}",
            directory.display()
        );
        let program_name = settings
            .project
            .program
            .as_deref()
            .context("project.program must be a string")?;
        let path = directory.join(program_name);
        let mut program = if path.exists() {
            let text = fs::read_to_string(&path)?
                .replace("\r\n", "\n")
                .replace('\r', "\n");
            let source = format!(
                "{}/{}",
                directory.file_name().unwrap().to_string_lossy(),
                program_name
            );
            if crate::pascal::lexer::scan(&text, &source)?.iter().any(|t| {
                t.kind == crate::pascal::lexer::Kind::Comment
                    && matches!(
                        t.value.split_whitespace().next(),
                        Some("@routine" | "@scaffold")
                    )
            }) {
                let mut document = Document::parse(path, text, &source, &library)
                    .with_context(|| format!("Parsing {source}"))?;
                if let Some(bindings) = &mut target_bindings {
                    bindings
                        .document(&mut document)
                        .with_context(|| format!("Binding {source}"))?;
                }
                let tree = &document.tree;
                ensure!(
                    tree.kind == "program",
                    "An owned executable entry requires a program, not a library"
                );
                declarations.extend(
                    tree.children
                        .iter()
                        .filter_map(|n| n.declaration.clone())
                        // Optimized program variables may have only a register
                        // home. Preserve their source without inventing storage.
                        .filter(|d| {
                            d.kind != DeclKind::Global || d.meta.addr.is_some() || d.meta.unbound
                        })
                        .filter(|d|
                    // Program method bodies share the declarations already
                    // collected from their classes, just like unit methods.
                    d.kind != DeclKind::Routine || d.data.owner.is_none()),
                );
                declarations.extend(document.nested_declarations());
                Some(document)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(bindings) = &mut target_bindings {
            bindings.library(&mut library)?;
            library.input_sha256 = settings.target.sha256.clone();
        }
        let mut imports = BTreeMap::new();
        for doc in documents.iter().chain(program.iter()) {
            let mut scope = crate::pascal::types::UnitImports::default();
            let used_units = |node: &Node| {
                node.children
                    .iter()
                    .filter(|n| n.kind == "uses")
                    .flat_map(|n| n.children.iter())
                    .filter_map(|n| n.value.as_ref())
                    .map(|name| name.to_lowercase())
                    .collect()
            };
            scope.interface = used_units(&doc.tree);
            if let Some(section) = doc
                .tree
                .children
                .iter()
                .find(|n| n.kind == "implementation")
            {
                scope.implementation_start = Some(section.first.start);
                scope.implementation = used_units(section);
            }
            imports.insert(
                doc.path
                    .file_stem()
                    .unwrap()
                    .to_string_lossy()
                    .to_lowercase(),
                scope,
            );
        }
        let mut compiler = Compiler::with_imports(declarations, &imports)?;
        for doc in documents.iter_mut().chain(program.iter_mut()) {
            for body in &mut doc.owned_bodies {
                if let Some(signature) = &mut body.signature {
                    let scope = imports.get(&signature.source_unit().to_lowercase());
                    compiler.resolve_array_header(signature, scope)?;
                }
            }
        }
        compiler.source_member_order = settings.compiler.source_method_order;
        let mut routines_by_address = BTreeMap::<u32, Vec<usize>>::new();
        let mut routines_by_name = BTreeMap::<String, Vec<usize>>::new();
        for (index, d) in compiler.decls.iter().enumerate() {
            if d.kind == DeclKind::Routine && (d.meta.addr.is_some() || d.meta.unbound) {
                if let Some(a) = d.meta.addr.map(u64::from) {
                    routines_by_address.entry(a as u32).or_default().push(index);
                }
                routines_by_name
                    .entry(d.name.to_lowercase())
                    .or_default()
                    .push(index);
                if d.data.owner.is_none() && !d.data.nested {
                    let qualified = format!("{}.{}", d.source_unit(), d.source_routine_name());
                    routines_by_name
                        .entry(qualified.to_lowercase())
                        .or_default()
                        .push(index);
                }
                if let Some(local) = d.data.local_name.as_deref() {
                    routines_by_name
                        .entry(local.to_lowercase())
                        .or_default()
                        .push(index);
                }
            }
        }
        Ok(Self {
            routines_by_address,
            routines_by_name,
            root,
            settings,
            documents,
            program,
            library,
            target_bindings,
            compiler,
        })
    }
    pub fn path(&self, name: &str) -> Result<PathBuf> {
        let paths = &self.settings.project;
        let path = match name {
            "binary" => &paths.binary,
            "database" => &paths.database,
            "cache" => &paths.cache,
            "source" => &paths.source,
            _ => anyhow::bail!("unknown project path {name}"),
        };
        Ok(self.root.join(
            path.as_ref()
                .with_context(|| format!("missing project path {name}"))?,
        ))
    }
    /// Source annotations are baseline identities when a target overlay is selected.
    pub fn native_address(&self, baseline: u32) -> Result<Option<u32>> {
        match &self.target_bindings {
            Some(bindings) => bindings.resolve(baseline, false),
            None => Ok(Some(baseline)),
        }
    }
    pub fn program_path(&self) -> Result<PathBuf> {
        Ok(self.path("source")?.join(
            self.settings
                .project
                .program
                .as_deref()
                .context("project.program must be a string")?,
        ))
    }
}

pub mod bindings;
pub mod config;
pub mod library;
pub mod source;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::staging;

    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let serial = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let nonce = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let root = std::env::temp_dir().join(format!(
                "rangers-private-storage-{}-{nonce}-{serial}",
                std::process::id()
            ));
            fs::create_dir_all(root.join("source")).unwrap();
            Self(root)
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn target_only_symbol_bindings_preserve_scaffold_markers_and_identifiers() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\nbindings='bindings.json'\n",
        )?;
        let source = "unit Probe; interface\n\
            procedure NewRoutine; // @unbound\n\
            procedure StillDonor; // @unbound\n\
            implementation\n\
            { @scaffold NewRoutine }\nprocedure NewRoutine; begin end;\n{ @endscaffold NewRoutine }\n\
            { @scaffold StillDonor }\nprocedure StillDonor; begin end;\n{ @endscaffold StillDonor }\nend.\n";
        let path = fixture.0.join("source/Probe.pas");
        fs::write(&path, source)?;
        let bindings =
            serde_json::json!({"version":1,"addresses":{},"symbols":{"pRoBe.NewRoutine":0x501000}});
        fs::write(
            fixture.0.join("bindings.json"),
            serde_json::to_vec(&bindings)?,
        )?;
        let project = Project::open(&fixture.0)?;
        let body = &project.bodies()?[0];
        assert_eq!((body.address, body.recovered), (0x501000, true));
        assert_eq!(project.bodies()?[1].address, 0);
        let declaration = project.routine("501000")?;
        assert_eq!(
            declaration.data.binding_symbol.as_deref(),
            Some("Probe.NewRoutine")
        );
        assert!(declaration.data.binding_address.is_none());
        assert_eq!(fs::read_to_string(path)?, source);
        let mut duplicates = bindings;
        duplicates["symbols"]["Probe.NewRoutine"] = serde_json::json!(0x501100);
        fs::write(
            fixture.0.join("bindings.json"),
            serde_json::to_vec(&duplicates)?,
        )?;
        assert!(
            Project::open(&fixture.0)
                .err()
                .unwrap()
                .to_string()
                .contains("Duplicate target symbol")
        );
        Ok(())
    }

    #[test]
    fn target_bindings_change_native_identity_without_rewriting_source() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\nbindings='bindings.json'\n",
        )?;
        let source = "unit Probe; interface\n\
            var State: Integer; // @addr $402000 @indexrefs $401008\n\
            procedure Run; // @addr $401000 @codeend $401010\n\
            procedure Donor; // @addr $401100\n\
            implementation\n\
            { @routine $401000 Run }\nprocedure Run; begin State := 1; end;\n{ @end $401000 }\n\
            { @routine $401100 Donor }\nprocedure Donor; begin end;\n{ @end $401100 }\n\
            // @unit-initialization $401200\ninitialization State := 0;\nend.\n";
        let path = fixture.0.join("source/Probe.pas");
        fs::write(&path, source)?;
        fs::write(
            fixture.0.join("bindings.json"),
            serde_json::to_vec(&serde_json::json!({
                "version":1,
                "addresses":{"0x401000":0x501000,"0x401008":null,"0x401010":0x501020,"0x401100":null,"0x401200":0x501200,"0x402000":null},
                "ends":{"0x401010":0x501010},
            "overrides":{"0x401000":0x501000},
            "end_overrides":{"0x401010":0x501010},
                "owners":{"0x401008":0x401000}
            }))?,
        )?;
        let mut project = Project::open(&fixture.0)?;
        let run = project.routine("Run")?;
        assert_eq!(run.meta.addr, Some(0x501000));
        assert_eq!(run.meta.codeend, Some(0x501010));
        assert_eq!(run.data.binding_address, Some(0x401000));
        assert!(project.routine("401000").is_err());
        assert!(project.routine("Donor")?.meta.unbound);
        let bodies = project.bodies()?;
        assert_eq!((bodies[0].address, bodies[0].recovered), (0x501000, true));
        assert_eq!((bodies[1].address, bodies[1].recovered), (0, false));
        let state = project
            .compiler
            .decls
            .iter()
            .find(|d| d.name == "State")
            .unwrap();
        assert!(state.meta.unbound);
        assert!(state.meta.indexrefs.is_empty());
        assert!(
            project.compiler.build()?["globals"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        let entries = crate::matching::unit_entries::entries(&project)?;
        assert_eq!(entries[0].address, 0x501200);
        assert_eq!(fs::read_to_string(&path)?, source);
        Ok(())
    }

    #[test]
    fn target_bindings_retain_unbound_nested_routines_and_scope_missing_sites() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\nbindings='bindings.json'\n",
        )?;
        fs::write(
            fixture.0.join("source/Probe.pas"),
            "unit Probe; interface\n\
            procedure Run; // @addr $401000 @calls $401208\n\
            procedure Caller; // @addr $401200\n\
            implementation\n\
            { @routine $401000 Run }\nprocedure Run;\n\
            // @nested $401080 Inner\nprocedure Inner; // @addr $401080\n\
            begin end;\nbegin Inner; end;\n{ @end $401000 }\n\
            { @routine $401200 Caller }\nprocedure Caller; begin Run; end;\n{ @end $401200 }\nend.\n",
        )?;
        let bindings = serde_json::json!({"version":1,"addresses":{"0x401000":0x501000,"0x401080":null,"0x401200":0x501200,"0x401208":null},"owners":{"0x401208":0x401200}});
        fs::write(
            fixture.0.join("bindings.json"),
            serde_json::to_vec(&bindings)?,
        )?;
        let project = Project::open(&fixture.0)?;
        let bodies = project.bodies()?;
        let nested = bodies.iter().find(|b| b.name == "Inner").unwrap();
        assert_eq!(
            (nested.address, nested.parent, nested.recovered),
            (0, Some(0x501000), false)
        );
        assert!(project.body_declaration(nested)?.meta.unbound);
        let overlay = project.target_bindings.as_ref().unwrap();
        assert!(overlay.routine_issues(0x501000).is_empty());
        assert_eq!(overlay.routine_issues(0x501200).len(), 1);
        let mut incomplete = bindings;
        incomplete["addresses"]
            .as_object_mut()
            .unwrap()
            .remove("0x401208");
        fs::write(
            fixture.0.join("bindings.json"),
            serde_json::to_vec(&incomplete)?,
        )?;
        let error = Project::open(&fixture.0).err().unwrap();
        assert!(format!("{error:#}").contains("missing binding for baseline address 0x00401208"));
        incomplete["overrides"] = serde_json::json!({"0x401208":0x501208});
        fs::write(
            fixture.0.join("bindings.json"),
            serde_json::to_vec(&incomplete)?,
        )?;
        let overridden = Project::open(&fixture.0)?;
        assert_eq!(overridden.routine("Run")?.meta.calls, [0x501208]);
        Ok(())
    }

    #[test]
    fn free_routines_with_shared_spelling_keep_their_unit_and_signature() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\n",
        )?;
        fs::write(
            fixture.0.join("source/Rangers.dpr"),
            "program Rangers; uses A, B; begin end.",
        )?;
        for (unit, ty, addr) in [("A", "Byte", 0x401000), ("B", "Double", 0x402000)] {
            fs::write(
                fixture.0.join(format!("source/{unit}.pas")),
                format!(
                    "unit {unit}; interface\nfunction ReadValue: {ty}; // @addr ${addr:X}\nimplementation\n\
                 {{ @routine ${addr:X} ReadValue }}\nfunction ReadValue: {ty}; begin Result := 1; end;\n\
                 {{ @end ${addr:X} }}\nend."
                ),
            )?;
        }
        let mut project = Project::open(&fixture.0)?;
        assert!(project.routine("ReadValue").is_err());
        let first = project.routine("a.ReadValue")?;
        let second = project.routine("b.readvalue")?;
        assert_eq!(first.meta.addr, Some(0x401000));
        assert_eq!(second.meta.addr, Some(0x402000));
        assert_ne!(
            project.compiler.prototype(&first)?,
            project.compiler.prototype(&second)?
        );
        let choices = crate::matching::session::select(
            &project,
            &["a.ReadValue".into(), "B.ReadValue".into()],
        )?;
        assert_eq!(
            choices
                .iter()
                .map(|s| (s.unit.as_str(), s.linked_name.as_str()))
                .collect::<Vec<_>>(),
            [("A", "ReadValue"), ("B", "ReadValue")]
        );
        let output = fixture.0.join("retained");
        fs::create_dir(&output)?;
        staging::project(&mut project, &output, true)?;
        let exports = fs::read_to_string(output.join("Rangers.dpr"))?;
        assert!(exports.contains("A.ReadValue name 'A_ReadValue'"));
        assert!(exports.contains("B.ReadValue name 'B_ReadValue'"));
        let path = fixture.0.join("source/A.pas");
        let source = fs::read_to_string(&path)?;
        fs::write(
            path,
            source.replace(
                "implementation",
                "procedure ReadValue; // @addr $403000\nimplementation",
            ),
        )?;
        assert!(Project::open(&fixture.0).is_err());
        Ok(())
    }

    #[test]
    fn free_overloads_keep_their_unit_selectors_signatures_and_linked_names() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\n",
        )?;
        fs::write(
            fixture.0.join("source/Rangers.dpr"),
            "program Rangers; uses A, B; begin end.",
        )?;
        for (unit, base) in [("A", 0x401000), ("B", 0x402000)] {
            let mut declarations = String::new();
            let mut bodies = String::new();
            for (offset, ty, identity) in [(0, "Integer", "ClampInt"), (16, "Single", "ClampFloat")]
            {
                let addr = base + offset;
                let signature = format!("function ClampValue(Value: {ty}): {ty};");
                declarations +=
                    &format!("{signature} overload; // @addr ${addr:X} @identity {identity}\n");
                bodies += &format!(
                    "{{ @routine ${addr:X} {identity} }}\n{signature} // @identity {identity}\nbegin Result := Value; end;\n{{ @end ${addr:X} }}\n"
                );
            }
            fs::write(
                fixture.0.join(format!("source/{unit}.pas")),
                format!("unit {unit}; interface\n{declarations}implementation\n{bodies}end."),
            )?;
        }
        let mut project = Project::open(&fixture.0)?;
        assert!(project.routine("ClampInt").is_err());
        assert_eq!(project.routine("a.ClampInt")?.meta.addr, Some(0x401000));
        assert_eq!(project.routine("B.ClampFloat")?.meta.addr, Some(0x402010));
        let selections = crate::matching::session::select(&project, &[])?;
        assert_eq!(selections.len(), 4);
        assert!(selections.iter().all(|s| s.linked_name == "ClampValue"));
        let output = fixture.0.join("retained");
        fs::create_dir(&output)?;
        let emitted = staging::project(&mut project, &output, true)?;
        let unit = fs::read_to_string(output.join("A.pas"))?;
        for ty in ["Integer", "Single"] {
            assert!(unit.contains(&format!(
                "function ClampValue(Value: {ty}): {ty}; overload;"
            )));
        }
        assert!(unit.contains("Selected := ClampValue; Result := @Selected;"));
        let exports = fs::read_to_string(output.join("Rangers.dpr"))?;
        assert!(exports.contains("A.Address_A_ClampInt"));
        assert!(exports.contains("B.Address_B_ClampInt"));
        assert_eq!(emitted.bindings.method_lines["a"].len(), 2);
        assert_eq!(emitted.bindings.method_lines["b"].len(), 2);
        Ok(())
    }

    #[test]
    fn target_only_overloads_keep_their_source_identity_without_an_address() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\n",
        )?;
        fs::write(
            fixture.0.join("source/A.pas"),
            "unit A; interface\n\
             type TMap = class\n\
             function Random: Single; overload; // @unbound\n\
             function Random(Count: Integer): Integer; overload; // @unbound @identity RandomIndex\n\
             function Random(Weight: Single): Single; overload; // @unbound\n\
             end;\nimplementation\n\
             function TMap.Random: Single; begin Result := 0; end;\n\
             function TMap.Random(Count: Integer): Integer; // @identity RandomIndex\n\
             begin Result := Count; end;\n\
             function TMap.Random(Weight: Single): Single; begin Result := Weight; end;\nend.",
        )?;
        let project = Project::open(&fixture.0)?;
        let overload = project.routine("TMap.RandomIndex")?;
        assert!(overload.meta.addr.is_none());
        assert!(project.routine("TMap.Random")?.meta.addr.is_none());
        assert_eq!(
            project
                .routine("TMap.Random__single")?
                .pascal_routine_name(),
            "Random"
        );
        Ok(())
    }

    #[test]
    fn unbound_overloads_resolve_by_parameter_types_in_interface_and_bodies() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\n",
        )?;
        fs::write(
            fixture.0.join("source/A.pas"),
            r#"unit A; interface
type TMap = class
  procedure Add(const A, B: Single); overload; // @unbound
  procedure Add(Value: Integer); overload; // @addr $401000
  procedure Add(const Data: array of Byte); overload; // @unbound
end;
implementation
{ @scaffold TMap_Add }
procedure TMap.Add(const Data: array of Byte); begin end;
{ @endscaffold TMap_Add }
{ @routine $401000 TMap_Add }
procedure TMap.Add(Value: Integer); begin end;
{ @end $401000 }
{ @scaffold TMap_Add }
procedure TMap.Add(const A, B: single); begin end;
{ @endscaffold TMap_Add }
end."#,
        )?;
        let project = Project::open(&fixture.0)?;
        let bodies = project.bodies()?;
        assert_eq!(bodies.len(), 3);
        assert_ne!(bodies[0].name, bodies[2].name);
        assert_eq!(project.routine("TMap.Add")?.meta.addr, Some(0x401000));
        for (body, count) in bodies.iter().zip([1, 1, 2]) {
            let d = project.body_declaration(body)?;
            assert_eq!(d.pascal_routine_name(), "Add");
            assert_eq!(d.data.params.len(), count);
        }
        Ok(())
    }

    #[test]
    fn unbound_free_overload_forward_keeps_its_implementation_identity() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\n",
        )?;
        fs::write(
            fixture.0.join("source/A.pas"),
            r#"unit A; interface
procedure Put(Value: Integer); overload; // @addr $401000
implementation
procedure Put(Value: Single); overload; forward; // @unbound
{ @scaffold Put }
procedure Put(Value: Single); begin end;
{ @endscaffold Put }
{ @routine $401000 Put }
procedure Put(Value: Integer); begin end;
{ @end $401000 }
end."#,
        )?;
        let project = Project::open(&fixture.0)?;
        let bodies = project.bodies()?;
        assert_eq!(bodies.len(), 2);
        assert_eq!(
            project.body_declaration(&bodies[0])?.data.params[0]
                .typ
                .named(),
            Some("Single")
        );
        assert_eq!(
            project.body_declaration(&bodies[1])?.meta.addr,
            Some(0x401000)
        );
        Ok(())
    }

    #[test]
    fn distinct_fixed_arrays_follow_unit_scope_and_uses_order() -> Result<()> {
        let fixture = Fixture::new();
        let source = fixture.0.join("source");
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\n",
        )?;
        for (unit, element, addr) in [("A", "Boolean", 0x401000), ("B", "Integer", 0x402000)] {
            fs::write(
                source.join(format!("{unit}.pas")),
                format!(
                    "unit {unit}; interface type TVector = array[0..3] of {element}; TMatrix = array[0..1] of TVector;\nvar Own{unit}: TMatrix; // @addr ${addr:X}\nimplementation end."
                ),
            )?;
        }
        fs::write(
            source.join("Rangers.dpr"),
            "program Rangers; uses A, B, Consumer; begin end.",
        )?;
        let consumer = source.join("Consumer.pas");
        fs::write(
            &consumer,
            "unit Consumer; interface uses A, B;\nvar LastImported: TVector; // @addr $403000\nvar Explicit: A.TVector; // @addr $403020\nprocedure Consume(var V: A.TVector); // @addr $404000\nimplementation uses A;\nvar PrivateImport: TVector; // @addr $403030\n{ @routine $404000 Consume }\nprocedure Consume(var V: TVector); begin end;\n{ @end $404000 }\nend.",
        )?;
        let mut project = Project::open(&fixture.0)?;
        assert!(
            project
                .compiler
                .lookup("TVector")
                .unwrap_err()
                .to_string()
                .contains("ambiguous")
        );
        assert_eq!(project.bodies()?.len(), 1);
        let layout = project.compiler.build()?;
        for (name, size) in [
            ("OwnA", 8),
            ("OwnB", 32),
            ("LastImported", 16),
            ("Explicit", 4),
            ("PrivateImport", 4),
        ] {
            let global = layout["globals"]
                .as_array()
                .unwrap()
                .iter()
                .find(|g| g["name"] == name)
                .unwrap();
            assert_eq!(global["size"], size, "{name}");
        }
        for (unit, element) in [("A", "bool"), ("B", "__int32")] {
            let name = format!("{unit}_TVector");
            let declaration = layout["types"]
                .as_array()
                .unwrap()
                .iter()
                .find(|t| t["name"] == name)
                .unwrap();
            assert_eq!(declaration["decl"], format!("typedef {element} {name}[4];"));
        }
        let output = fixture.0.join("generated");
        fs::create_dir(&output)?;
        staging::project(&mut project, &output, false)?;
        for (unit, element) in [("A", "Boolean"), ("B", "Integer")] {
            let text = fs::read_to_string(output.join(format!("{unit}.pas")))?;
            assert!(
                text.contains(&format!("TVector = array[0..3] of {element};")),
                "{text}"
            );
        }
        fs::write(
            &consumer,
            "unit Consumer; interface var Unknown: TVector; // @addr $403000\nimplementation end.",
        )?;
        let err = Project::open(&fixture.0)
            .err()
            .expect("ambiguous name accepted");
        assert!(format!("{err:#}").contains("ambiguous array type TVector"));
        Ok(())
    }

    #[test]
    fn storage_names_and_empty_subclasses_remain_local_to_their_units() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource='source'\n",
        )?;
        let first = "unit A; interface\ntype TBase = class // @size 4\nend;\n\
                     EMissing = class(TBase) // @size 4\nend;\n\
                     var Epsilon: Double; // @addr $402000\nimplementation end.";
        let second = "unit B; interface uses A;\ntype EMissing = class(TBase) // @size 4\nend;\n\
                      const Epsilon: Single = 1; // @addr $402008\nimplementation end.";
        fs::write(fixture.0.join("source/A.pas"), first)?;
        let b = fixture.0.join("source/B.pas");
        fs::write(&b, second)?;
        let mut project = Project::open(&fixture.0)?;
        assert!(project.compiler.duplicate_storage_names.contains("epsilon"));
        let layout = project.compiler.build()?;
        let globals = layout["globals"].as_array().unwrap();
        assert_eq!(globals.len(), 2);
        assert_eq!(globals[0]["size"], 8);
        assert_eq!(globals[1]["size"], 4);
        fs::write(
            &b,
            second.replace(
                "implementation",
                "var ePSILON: Integer; // @addr $402010\nimplementation",
            ),
        )?;
        assert!(Project::open(&fixture.0).is_err());
        Ok(())
    }

    #[test]
    fn implementation_types_select_unit_stems_without_changing_public_visibility() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("source/System.pas"),
            "unit System; interface\ntype TObject = class // @size 4\nend;\nimplementation end.\n",
        )?;
        fs::create_dir(fixture.0.join("source/nested"))?;
        for (unit, directory, address) in [
            ("FirstUnit", "", 0x401000),
            ("SecondUnit", "nested/", 0x401100),
        ] {
            fs::write(
                fixture.0.join(format!("source/{directory}{unit}.pas")),
                format!(
                    "unit {unit}; interface\n\
                     type TPublic{unit} = Integer;\n\
                     implementation\n\
                     type TPrivate{unit} = class(TObject) // @size 4\n\
                     procedure Ping; // @addr ${address:X}\nend;\n\
                     {{ @routine ${address:X} TPrivate{unit}_Ping }}\n\
                     procedure TPrivate{unit}.Ping; begin end;\n\
                     {{ @end ${address:X} }}\nend.\n"
                ),
            )?;
        }
        for (setting, expected) in [
            (None, [false, false]),
            (Some("false"), [false, false]),
            (Some("true"), [true, true]),
            (Some("[]"), [false, false]),
            (Some("['fIrStUnIt']"), [true, false]),
            (Some("['SECONDUNIT']"), [false, true]),
            (
                Some("['FirstUnit', 'secondunit', 'FIRSTUNIT']"),
                [true, true],
            ),
        ] {
            let compiler = setting
                .map(|value| format!("[compiler]\nimplementation_types = {value}\n"))
                .unwrap_or_default();
            fs::write(
                fixture.0.join("project.toml"),
                format!("[project]\nsource = 'source'\n{compiler}"),
            )?;
            let project = Project::open(&fixture.0)?;
            for ((unit, address), included) in [("FirstUnit", 0x401000), ("SecondUnit", 0x401100)]
                .into_iter()
                .zip(expected)
            {
                assert!(
                    project
                        .compiler
                        .decls
                        .iter()
                        .any(|d| d.name == format!("TPublic{unit}"))
                );
                let private = project
                    .compiler
                    .decls
                    .iter()
                    .find(|d| d.name == format!("TPrivate{unit}"));
                assert_eq!(private.is_some(), included, "{setting:?}: {unit}");
                if let Some(private) = private {
                    assert!(private.data.implementation);
                }
                assert_eq!(
                    project.routines_by_address.contains_key(&address),
                    included,
                    "{setting:?}: {unit}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn implementation_types_rejects_invalid_setting_types() -> Result<()> {
        let fixture = Fixture::new();
        for (value, _message) in [
            ("'FirstUnit'", "must be a boolean or an array"),
            ("1", "must be a boolean or an array"),
            ("1.5", "must be a boolean or an array"),
            ("{ FirstUnit = true }", "must be a boolean or an array"),
            ("[true]", "[0] must be a unit name string"),
            ("['FirstUnit', 2]", "[1] must be a unit name string"),
            ("[[]]", "[0] must be a unit name string"),
        ] {
            fs::write(
                fixture.0.join("project.toml"),
                format!(
                    "[project]\nsource = 'source'\n[compiler]\nimplementation_types = {value}\n"
                ),
            )?;
            let error = match Project::open(&fixture.0) {
                Ok(_) => panic!("invalid setting accepted: {value}"),
                Err(error) => format!("{error:#}"),
            };
            assert!(
                error.contains("implementation_types") && error.contains("a boolean or an array"),
                "{value}: {error}"
            );
        }
        Ok(())
    }

    #[test]
    fn private_storage_retains_addresses_scope_and_lexical_lifecycle() -> Result<()> {
        let fixture = Fixture::new();
        fs::write(
            fixture.0.join("project.toml"),
            "[project]\nsource = 'source'\nprogram = 'Rangers.dpr'\n\
             [compiler]\nimplementation_types = true\n",
        )?;
        fs::write(
            fixture.0.join("source/Rangers.dpr"),
            "program Rangers; uses PrivateState; begin end.\n",
        )?;
        fs::write(
            fixture.0.join("source/PrivateState.pas"),
            "unit PrivateState;\ninterface\n\
             procedure First; // @addr $401000\n\
             procedure UseState; // @addr $401100\n\
             implementation\n\
             { @routine $401000 First }\nprocedure First; begin end;\n{ @end $401000 }\n\
             procedure ClearState; forward; // @addr $401080\n\
             const\nIgnored = 7;\n\
             Digits: array[0..1] of WideString = ('A', 'B'); // @addr $405000\n\
             Callback: procedure = @UseState; // @addr $405008\n\
             var\nStateText: AnsiString = 'seed'; // @addr $40500C\n\
             { @routine $401080 ClearState }\nprocedure ClearState; begin StateText := ''; end;\n{ @end $401080 }\n\
             { @routine $401100 UseState }\nprocedure UseState;\n\
             const LocalOnly: Integer = 9; // @addr $405100\n\
             begin StateText := Digits[0]; Callback; end;\n{ @end $401100 }\n\
             initialization\nStateText := Digits[1];\n\
             finalization\nStateText := '';\nend.\n",
        )?;
        let mut project = Project::open(&fixture.0)?;
        let private = implementation_declarations(&project.documents[0], false);
        assert_eq!(
            private.iter().map(|d| d.name.as_str()).collect::<Vec<_>>(),
            ["ClearState", "Digits", "Callback", "StateText"]
        );
        assert!(private.iter().all(|d| d.data.implementation));
        let manifest = project.compiler.build()?;
        for (name, address, size) in [
            ("Digits", 0x405000, 8),
            ("Callback", 0x405008, 4),
            ("StateText", 0x40500C, 4),
        ] {
            let rows = crate::util::array(&manifest, "globals")
                .iter()
                .filter(|r| r["name"] == name)
                .collect::<Vec<_>>();
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0]["addr"], address);
            assert_eq!(rows[0]["size"], size);
        }
        let output = fixture.0.join("generated");
        fs::create_dir(&output)?;
        staging::project(&mut project, &output, false)?;
        let emitted = fs::read_to_string(output.join("PrivateState.pas"))?;
        let implementation = emitted.find("implementation").unwrap();
        assert!(!emitted[..implementation].contains("ClearState"));
        assert!(emitted[implementation..].contains("procedure ClearState; forward;"));
        let first = emitted.find("procedure First; begin end;").unwrap();
        let digits = emitted.find("Digits: array").unwrap();
        let callback = emitted.find("Callback: procedure = @UseState;").unwrap();
        let state = emitted.find("StateText: AnsiString = 'seed';").unwrap();
        let use_state = emitted
            .find("procedure UseState;\nconst LocalOnly")
            .unwrap();
        assert!(implementation < first && first < digits);
        assert!(digits < callback && callback < state && state < use_state);
        for declaration in [
            "Digits: array",
            "Callback: procedure",
            "StateText: AnsiString",
        ] {
            assert_eq!(emitted.matches(declaration).count(), 1);
        }
        let initialization = emitted.find("initialization").unwrap();
        let initialize_state = emitted.find("StateText := Digits[1];").unwrap();
        let finalization = emitted.find("finalization").unwrap();
        let clear_state = emitted.rfind("StateText := '';").unwrap();
        assert!(use_state < initialization && initialization < initialize_state);
        assert!(initialize_state < finalization && finalization < clear_state);
        assert_eq!(emitted.matches("LocalOnly: Integer = 9;").count(), 1);
        Ok(())
    }
}
