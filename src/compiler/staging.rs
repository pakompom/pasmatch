//! Stage maintained Pascal and record which compiled lines belong to each routine.
use crate::pascal::model::DeclKind;
use crate::pascal::types::{Callable, TypeExpr};
use crate::{
    pascal::{model::Decl, render},
    project::{Project, config::CompilerSettings},
    util::write_changed,
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[derive(Default, Clone, Serialize)]
pub struct Bindings {
    pub constants: BTreeMap<String, i64>,
    pub indirect: BTreeMap<String, u32>,
    pub unimplemented: BTreeMap<u32, String>,
    /// Physical source lines inside each body marker, taken from the staged Pascal.
    pub method_lines: BTreeMap<String, BTreeMap<u32, std::ops::Range<usize>>>,
    /// Same-named local procedures have bare MAP labels. A missing range
    /// keeps an addressed declaration ambiguous if staging changed its text.
    pub nested_lines: BTreeMap<String, BTreeMap<u32, Option<std::ops::Range<usize>>>>,
}
#[derive(Serialize)]
pub struct Sources {
    pub entry: PathBuf,
    pub dependency_entry: Option<PathBuf>,
    pub precompiled_units: Vec<String>,
    pub bindings: Bindings,
}
pub(crate) fn staged_method_lines(
    source: &str,
    filename: &str,
) -> Result<BTreeMap<u32, std::ops::Range<usize>>> {
    use crate::pascal::{annotations, lexer};
    let mut start = None;
    let mut ranges = BTreeMap::new();
    for token in lexer::scan(source, filename)?
        .into_iter()
        .filter(|t| t.kind == lexer::Kind::Comment)
    {
        let mut parts = token.value.split_whitespace();
        match (parts.next(), parts.next()) {
            (Some("@routine"), Some(address)) => {
                start = Some((
                    u32::try_from(annotations::integer(address)?)?,
                    token.line + token.value.matches('\n').count() + 1,
                ));
            }
            (Some("@end"), Some(address)) => {
                if let Some((native, first)) = start.take()
                    && native == u32::try_from(annotations::integer(address)?)?
                {
                    ensure!(
                        ranges.insert(native, first..token.line).is_none(),
                        "Duplicate staged routine marker in {filename}"
                    );
                }
            }
            _ => {}
        }
    }
    Ok(ranges)
}

pub(crate) fn staged_body_lines(
    source: &str,
    filename: &str,
    document: Option<&crate::project::Document>,
) -> Result<BTreeMap<u32, std::ops::Range<usize>>> {
    let Some(document) = document else {
        return staged_method_lines(source, filename);
    };
    let unique_offset = |text: &str, needle: &str| {
        let mut occurrences = text.match_indices(needle);
        occurrences
            .next()
            .and_then(|(offset, _)| occurrences.next().is_none().then_some(offset))
    };
    let mut ranges = BTreeMap::new();
    // A target binding can give an address to a named scaffold without changing
    // its maintained marker. Locate its complete preserved body uniquely in the
    // actual compiler input, including any staging-induced line shifts.
    // Bound document addresses are authoritative: an old numeric marker may
    // equal another routine's target address after an address-space remap.
    for body in document
        .owned_bodies
        .iter()
        .filter(|body| body.address != 0 && body.recovered && !body.text.is_empty())
    {
        let offset = document
            .text
            .get(body.start..body.end)
            .and_then(|marked| {
                Some(unique_offset(source, marked)? + unique_offset(marked, &body.text)?)
            })
            .or_else(|| unique_offset(source, &body.text));
        if let Some(offset) = offset {
            let first = source[..offset].bytes().filter(|&b| b == b'\n').count() + 1;
            ensure!(
                ranges
                    .insert(body.address, first..first + body.text.lines().count())
                    .is_none(),
                "Duplicate bound routine ownership in {filename}"
            );
        }
    }
    Ok(ranges)
}

pub(crate) fn staged_nested_lines(
    document: &crate::project::Document,
    staged: &str,
) -> BTreeMap<u32, Option<std::ops::Range<usize>>> {
    let mut groups = BTreeMap::<String, Vec<_>>::new();
    document.tree.visit(&mut |node| {
        if node.kind == "routine"
            && let Some(decl) = &node.declaration
            && decl.data.nested
            && let Some(block) = node.children.last()
        {
            groups
                .entry(decl.pascal_routine_name().to_lowercase())
                .or_default()
                .push((
                    decl.meta.addr.map(u64::from),
                    node.first.start..node.last.end,
                    block.first.line - node.first.line,
                    block.last.line - node.first.line + 1,
                ));
        }
    });
    let mut ranges = BTreeMap::new();
    for group in groups.values().filter(|group| group.len() > 1) {
        let mut scopes = Vec::new();
        for (address, span, first, end) in group {
            // Locate the complete parsed declaration, including its annotation,
            // in the compiler input. Generated units can move the entire body.
            let mut occurrences = staged.match_indices(&document.text[span.clone()]);
            let range = occurrences.next().and_then(|(offset, _)| {
                occurrences.next().is_none().then(|| {
                    let line = staged[..offset].bytes().filter(|b| *b == b'\n').count() + 1;
                    line + first..line + end
                })
            });
            scopes.push((address.and_then(|a| u32::try_from(a).ok()), range));
        }
        for (i, (address, scope)) in scopes.iter().enumerate() {
            if let Some(address) = address {
                let unique = scope.as_ref().filter(|r| {
                    !scopes.iter().enumerate().any(|(j, (_, other))| {
                        i != j
                            && other
                                .as_ref()
                                .is_some_and(|s| r.start < s.end && s.start < r.end)
                    })
                });
                ranges.insert(*address, unique.cloned());
            }
        }
    }
    ranges
}

pub(crate) fn project_library_units(project: &Project) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut library_units: BTreeSet<_> = project
        .library
        .routines(false)
        .map(|r| r.unit.to_lowercase())
        .collect();
    // Runtime declaration files also cover DCUs with no attributed routine
    // bodies (for example ActiveX). Do not replace those with empty units.
    if let Some(path) = project.settings.compiler.variant.library.as_deref() {
        let library = project.root.join(path);
        let files: BTreeSet<_> = std::fs::read_dir(library)
            .into_iter()
            .flatten()
            .filter_map(|entry| entry.ok())
            .map(|entry| entry.file_name().to_string_lossy().to_lowercase())
            .collect();
        for document in &project.documents {
            let name = document.path.file_stem().unwrap().to_string_lossy();
            if document
                .path
                .parent()
                .and_then(Path::file_name)
                .is_some_and(|p| p == "runtime")
                && files.contains(&format!("{name}.dcu").to_lowercase())
            {
                library_units.insert(name.to_lowercase());
            }
        }
    }
    let staged = vendor_unit_names(&project.root, &project.settings.compiler);
    library_units.extend(staged.iter().cloned());
    (library_units, staged)
}

pub(crate) fn vendor_unit_names(root: &Path, compiler: &CompilerSettings) -> BTreeSet<String> {
    fn vendor_units(path: &Path, units: &mut BTreeSet<String>) {
        let Ok(entries) = std::fs::read_dir(path) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                vendor_units(&path, units);
            } else if path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("pas"))
                && let Some(name) = path.file_stem()
            {
                units.insert(name.to_string_lossy().to_lowercase());
            }
        }
    }
    let mut staged = BTreeSet::new();
    for path in compiler
        .vendor_sources
        .iter()
        .chain(&compiler.raw_vendor_sources)
    {
        vendor_units(&root.join(path), &mut staged);
    }
    staged
}

pub(crate) fn routine_anchor(d: &Decl, anchor: &str) -> Result<String> {
    let class = d.data.owner.as_deref().unwrap_or_default();
    if d.is_direct_overload() {
        let mut params = d.data.params.as_slice().to_vec();
        for parameter in &mut params {
            parameter.default = None;
        }
        let method_type = render::spelling(&TypeExpr::Callable(Box::new(Callable {
            routine_kind: d
                .data
                .routine_kind
                .clone()
                .context("overload needs a routine kind")?,
            params,
            result: d.data.result.clone(),
            abi: d.data.abi.clone(),
            of_object: !class.is_empty(),
        })))?;
        let name = d.pascal_routine_name();
        let (target, pointer) = if class.is_empty() {
            (name.to_owned(), "@Selected")
        } else {
            (
                if d.data.class_method {
                    format!("{class}.{name}")
                } else {
                    format!("{class}(nil).{name}")
                },
                "System.TMethod(Selected).Code",
            )
        };
        Ok(format!(
            "function {anchor}: Pointer;\ntype TSelectedMethod = {method_type};\nvar Selected: TSelectedMethod;\nbegin Selected := {target}; Result := {pointer}; end;"
        ))
    } else {
        let target = if class.is_empty() {
            format!("@{}", d.source_routine_name())
        } else if d.virtual_overload_slot().is_some() {
            format!("Pointer({class})")
        } else {
            format!("@{class}.{}", d.pascal_routine_name())
        };
        Ok(format!(
            "function {anchor}: Pointer; begin Result := {target}; end;"
        ))
    }
}

pub(crate) fn native_class_names(project: &Project) -> Result<Option<BTreeSet<String>>> {
    let Ok(path) = project.path("binary") else {
        return Ok(None);
    };
    if !path.is_file() {
        return Ok(None);
    }
    let image = crate::native::image::Image::open(&path)?;
    let names: BTreeSet<_> = image
        .classes()
        .into_values()
        .map(|class| class.name.to_lowercase())
        .collect();
    Ok((!names.is_empty()).then_some(names))
}

/// Compile maintained Pascal, adding retention anchors only for matching builds.
pub fn project(project: &mut Project, directory: &Path, retain_all: bool) -> Result<Sources> {
    let (libraries, vendors) = project_library_units(project);
    let metadata_units: BTreeSet<_> = project
        .settings
        .compiler
        .metadata_units
        .iter()
        .map(|name| name.to_ascii_lowercase())
        .collect();
    let program_unit = project
        .program_path()?
        .file_stem()
        .context("program module name")?
        .to_string_lossy()
        .into_owned();
    let mut units = BTreeMap::<String, (usize, Vec<Decl>)>::new();
    for (i, document) in project.documents.iter().enumerate() {
        let name = document
            .path
            .file_stem()
            .unwrap()
            .to_string_lossy()
            .into_owned();
        // A same-named .pas companion describes the program's native symbols;
        // compiling it as a unit would recursively import the program itself.
        if !libraries.contains(&name.to_lowercase())
            && !metadata_units.contains(&name.to_lowercase())
            && !name.eq_ignore_ascii_case(&program_unit)
        {
            units.insert(name, (i, Vec::new()));
        }
    }
    let bodies = project.bodies()?;
    let native_classes = if retain_all {
        native_class_names(project)?
    } else {
        None
    };
    let mut exports = Vec::new();
    if retain_all {
        for body in bodies
            .iter()
            .filter(|body| body.parent.is_none() && !body.program)
        {
            let d = project.body_declaration(body)?;
            if let Some((_, routines)) = units.get_mut(d.source_unit()) {
                routines.push(d);
            } else if d.data.owner.is_none()
                && d.source_unit().eq_ignore_ascii_case(
                    &project
                        .program_path()?
                        .file_stem()
                        .unwrap()
                        .to_string_lossy(),
                )
            {
                exports.push(d.pascal_routine_name().to_owned());
            }
        }
    }
    let mut bindings = Bindings::default();
    let mut widths = BTreeMap::<String, BTreeSet<i64>>::new();
    for document in project.documents.iter().chain(project.program.iter()) {
        let own = document.path.file_stem().unwrap().to_string_lossy();
        for (name, typ) in &document.facts().constants {
            widths
                .entry(format!("{own}.{name}"))
                .or_default()
                .insert(project.compiler.size(typ)?);
        }
    }
    bindings.constants = widths
        .into_iter()
        .filter_map(|(name, sizes)| (sizes.len() == 1).then(|| (name, *sizes.first().unwrap())))
        .collect();
    for d in &project.compiler.decls {
        if d.kind == DeclKind::Global
            && units.contains_key(d.source_unit())
            && let Some(address) = d.meta.indirect.map(u64::from)
        {
            bindings.indirect.insert(
                format!("{}.{}", d.source_unit(), d.name),
                u32::try_from(address)?,
            );
        }
    }
    bindings.unimplemented.extend(
        bodies
            .iter()
            .filter(|b| !b.recovered && b.address != 0)
            .map(|b| (b.address, b.name.clone())),
    );
    let precompiled: BTreeSet<_> = project
        .settings
        .compiler
        .precompiled_units
        .iter()
        .cloned()
        .collect();
    for name in &precompiled {
        ensure!(
            units.contains_key(name),
            "Unknown precompiled source unit: {name}"
        );
    }
    let dependency_directory = directory.with_file_name(format!(
        "{}-dependencies",
        directory
            .file_name()
            .context("build directory name missing")?
            .to_string_lossy()
    ));
    fs::create_dir_all(directory)?;
    if !precompiled.is_empty() {
        fs::create_dir_all(&dependency_directory)?;
    }
    let mut names: BTreeSet<_> = units.keys().map(|s| s.to_lowercase()).collect();
    let mut library_sources = BTreeSet::new();
    for value in &project.settings.compiler.library_sources {
        let path = project.root.join(value);
        let name = path
            .file_stem()
            .context("library source name")?
            .to_string_lossy()
            .to_lowercase();
        ensure!(
            libraries.contains(&name) && names.insert(name.clone()),
            "Invalid or duplicate library source {}",
            path.display()
        );
        library_sources.insert(name);
        let bytes = fs::read(&path)?;
        write_changed(&directory.join(path.file_name().unwrap()), &bytes)?;
        if !precompiled.is_empty() {
            write_changed(
                &dependency_directory.join(path.file_name().unwrap()),
                &bytes,
            )?;
        }
    }
    let precompiled_keys: BTreeSet<_> = precompiled.iter().map(|s| s.to_lowercase()).collect();
    // A source-mode switch must not leave reconstructed replacement units or
    // their DCUs shadowing the configured library on the compiler search path.
    for target in [directory, dependency_directory.as_path()]
        .into_iter()
        .filter(|p| p.is_dir())
    {
        for entry in fs::read_dir(target)? {
            let path = entry?.path();
            if path.extension().is_some_and(|e| e == "pas") {
                let name = path.file_stem().unwrap().to_string_lossy().to_lowercase();
                let retained = if target == dependency_directory {
                    precompiled_keys.contains(&name) || library_sources.contains(&name)
                } else {
                    names.contains(&name) && !precompiled_keys.contains(&name)
                };
                if !retained && !vendors.contains(&name) {
                    fs::remove_file(&path)?;
                    if path.with_extension("dcu").is_file() {
                        fs::remove_file(path.with_extension("dcu"))?;
                    }
                }
            }
        }
    }
    for (own, (index, routines)) in &units {
        let document = &project.documents[*index];
        let mut text = document.text.clone();
        if retain_all {
            let mut declarations = Vec::new();
            let mut implementations = Vec::new();
            for d in routines {
                if d.data.owner.is_none() && !d.data.implementation && !d.is_direct_overload() {
                    let name = d.pascal_routine_name();
                    exports.push(if d.unit_routine_name().is_some() {
                        format!("{own}.{name} name '{}'", d.name)
                    } else {
                        format!("{own}.{name}")
                    });
                } else {
                    let anchor = format!("Address_{}", d.name);
                    declarations.push(format!("function {anchor}: Pointer;"));
                    implementations.push(routine_anchor(d, &anchor)?);
                    exports.push(format!("{own}.{anchor}"));
                }
            }
            let classes: Vec<_> = document
                .facts()
                .tested_classes
                .iter()
                .filter(|name| {
                    let key = name.to_lowercase();
                    project.compiler.types.contains_key(&key)
                        && native_classes
                            .as_ref()
                            .is_none_or(|names| names.contains(&key))
                })
                .collect();
            if !classes.is_empty() {
                declarations.push("procedure LinkRecoveredTypes;".into());
                implementations.push(format!(
                    "procedure LinkRecoveredTypes;\nbegin\n{}\nend;",
                    classes
                        .iter()
                        .map(|name| format!("  {name}.ClassName;"))
                        .collect::<Vec<_>>()
                        .join("\n")
                ));
                exports.push(format!("{own}.LinkRecoveredTypes"));
            }
            if !implementations.is_empty() {
                // Anchors follow maintained bodies, so routine line ownership
                // remains unchanged except for the interface declaration block.
                let at = document.routine_insert_offset()?;
                let mut parser =
                    crate::pascal::parser::Parser::new(&document.text, own, false, None)?;
                parser.document(false)?;
                let configured = project
                    .settings
                    .compiler
                    .flags
                    .as_deref()
                    .unwrap_or_default()
                    .iter()
                    .rev()
                    .find_map(|flag| match flag.to_ascii_uppercase().as_str() {
                        "-$X+" => Some(true),
                        "-$X-" => Some(false),
                        _ => None,
                    })
                    .unwrap_or(true);
                let restore = if parser.extended_syntax_before(at).unwrap_or(configured) {
                    '+'
                } else {
                    '-'
                };
                text.insert_str(
                    at,
                    &format!(
                        "\n{{$X+}}\n{}\n{{$X{restore}}}\n",
                        implementations.join("\n")
                    ),
                );
                let at = document
                    .tree
                    .children
                    .iter()
                    .find(|n| n.kind == "implementation")
                    .unwrap()
                    .first
                    .start;
                text.insert_str(at, &format!("\n{}\n", declarations.join("\n")));
            }
        }
        bindings.method_lines.insert(
            own.to_lowercase(),
            staged_body_lines(&text, own, Some(document))?,
        );
        let nested = staged_nested_lines(document, &text);
        if !nested.is_empty() {
            bindings.nested_lines.insert(own.to_lowercase(), nested);
        }
        let target = if precompiled.contains(own) {
            &dependency_directory
        } else {
            directory
        };
        write_changed(&target.join(format!("{own}.pas")), text.as_bytes())?;
    }
    let program_path = project.program_path()?;
    let mut text = fs::read_to_string(&program_path)?
        .replace("\r\n", "\n")
        .replace('\r', "\n");
    write_changed(
        &directory.join("RecoveredUnits.inc"),
        units
            .keys()
            .cloned()
            .collect::<Vec<_>>()
            .join(",\n")
            .as_bytes(),
    )?;
    let exports = if exports.is_empty() {
        String::new()
    } else {
        format!("exports\n  {};\n", exports.join(",\n  "))
    };
    let mut parser = crate::pascal::parser::Parser::new(&text, "staged program", false, None)?;
    let tree = parser.document(false)?;
    let has_include = parser.has_include("RecoveredExports.inc");
    let mut edits = Vec::<(std::ops::Range<usize>, String)>::new();
    for clause in tree.children.iter().filter(|node| node.kind == "uses") {
        for item in &clause.children {
            if item.kind != "binary" || item.value.as_deref() != Some("in") {
                continue;
            }
            let unit = item.children[0]
                .value
                .as_deref()
                .context("Explicit uses source needs a unit name")?;
            let path = &item.children[1];
            let literal = &text[path.first.start..path.last.end];
            let filename = literal
                .strip_prefix('\'')
                .and_then(|s| s.strip_suffix('\''))
                .context("Explicit uses source must be a Pascal string")?
                .replace("''", "'")
                .replace('\\', "/");
            if !filename.contains('/') {
                continue;
            }
            let (staged, (index, _)) = units
                .iter()
                .find(|(name, _)| name.eq_ignore_ascii_case(unit))
                .with_context(|| {
                    format!("Explicit source for {unit} is outside the staged project units")
                })?;
            let selected = &project.documents[*index].path;
            let declared = program_path.parent().unwrap().join(&filename);
            ensure!(
                declared
                    .canonicalize()
                    .with_context(|| format!("Resolve uses source {}", declared.display()))?
                    == selected.canonicalize()?,
                "Explicit uses source {} differs from selected unit {}",
                declared.display(),
                selected.display()
            );
            edits.push((path.first.start..path.last.end, format!("'{staged}.pas'")));
        }
    }
    if retain_all {
        let uses = tree
            .children
            .iter()
            .find(|n| n.kind == "uses")
            .context("The recovered program requires an explicit uses clause")?;
        let unit_name = |node: &crate::pascal::model::Node| {
            let node = if node.kind == "binary" && node.value.as_deref() == Some("in") {
                &node.children[0]
            } else {
                node
            };
            text[node.first.start..node.last.end].to_lowercase()
        };
        let explicit: BTreeSet<_> = uses.children.iter().map(unit_name).collect();
        let added: Vec<_> = units
            .keys()
            .filter(|name| !explicit.contains(&name.to_lowercase()))
            .cloned()
            .collect();
        let after_fastmm = uses
            .children
            .first()
            .filter(|node| unit_name(node) == "fastmm4");
        let at = after_fastmm.map_or(uses.first.end, |node| node.last.end);
        let insert = if after_fastmm.is_some() {
            format!(",\n  {}", added.join(",\n  "))
        } else {
            format!("\n  {},", added.join(",\n  "))
        };
        if !has_include {
            let body = tree.children.last().context("program body missing")?;
            edits.push((body.first.start..body.first.start, exports.clone()));
        }
        if !added.is_empty() {
            edits.push((at..at, insert));
        }
    }
    edits.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
    for (range, replacement) in edits {
        text.replace_range(range, &replacement);
    }
    if has_include {
        write_changed(&directory.join("RecoveredExports.inc"), exports.as_bytes())?;
    }
    let entry = directory.join(
        program_path
            .file_name()
            .context("program filename missing")?,
    );
    let program_name = program_path
        .file_stem()
        .and_then(|name| name.to_str())
        .context("program name missing")?;
    bindings.method_lines.insert(
        program_name.to_lowercase(),
        staged_body_lines(&text, program_name, project.program.as_ref())?,
    );
    write_changed(&entry, text.as_bytes())?;
    let dependency_entry = if precompiled.is_empty() {
        None
    } else {
        let path = dependency_directory.join("UnitDependencies.dpr");
        write_changed(
            &path,
            format!(
                "program UnitDependencies;\nuses {};\nbegin end.\n",
                precompiled.iter().cloned().collect::<Vec<_>>().join(", ")
            )
            .as_bytes(),
        )?;
        Some(path)
    };
    Ok(Sources {
        entry,
        dependency_entry,
        precompiled_units: precompiled.into_iter().collect(),
        bindings,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn staged_ownership_uses_bound_addresses_when_old_markers_collide() -> Result<()> {
        let source = "unit X;\ninterface\nprocedure A; // @addr $1000\nprocedure B; // @addr $2000\nimplementation\n{ @routine $1000 A }\nprocedure A;\nbegin end;\n{ @end $1000 }\n{ @routine $2000 B }\nprocedure B;\nbegin end;\n{ @end $2000 }\nend.";
        let mut document = crate::project::Document::parse(
            "X.pas".into(),
            source.into(),
            "X.pas",
            &Default::default(),
        )?;
        document.owned_bodies[0].address = 0x2000;
        document.owned_bodies[1].address = 0x3000;
        let lines = staged_body_lines(source, "X", Some(&document))?;
        assert!(!lines.contains_key(&0x1000));
        assert!(lines[&0x2000].contains(&8));
        assert!(!lines[&0x2000].contains(&12));
        assert!(lines[&0x3000].contains(&12));
        Ok(())
    }

    #[test]
    fn bound_scaffold_lines_require_unique_preserved_body_text() -> Result<()> {
        let source = "unit X;\ninterface\nprocedure Work; // @unbound\nimplementation\n{ @scaffold Work }\nprocedure Work;\nbegin\nend;\n{ @endscaffold Work }\nend.";
        let mut document = crate::project::Document::parse(
            "X.pas".into(),
            source.into(),
            "X.pas",
            &Default::default(),
        )?;
        document.owned_bodies[0].address = 0x1000;
        document.owned_bodies[0].recovered = true;
        let staged = format!("// staged header\n{source}");
        let lines = staged_body_lines(&staged, "X", Some(&document))?;
        assert!(lines[&0x1000].contains(&8));
        assert!(lines[&0x1000].contains(&9));
        for altered in [
            staged.replace("begin\nend", "begin Exit;\nend"),
            format!("{staged}\n{source}"),
        ] {
            assert!(!staged_body_lines(&altered, "X", Some(&document))?.contains_key(&0x1000));
        }
        Ok(())
    }

    struct Fixture(PathBuf);
    impl Fixture {
        fn new(name: &str) -> Result<Self> {
            let root = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join(".local/tests")
                .join(format!("staging-{name}-{}", std::process::id()));
            if root.is_dir() {
                fs::remove_dir_all(&root)?;
            }
            fs::create_dir_all(root.join("source"))?;
            fs::write(
                root.join("project.toml"),
                "[project]\nsource='source'\ncache='.local'\nbinary='native.exe'\nprogram='Demo.dpr'\n",
            )?;
            fs::write(
                root.join("source/Demo.dpr"),
                "program Demo; uses Example; begin Run; end.\n",
            )?;
            fs::write(
                root.join("source/Example.pas"),
                concat!(
                    "unit Example;\ninterface\ntype\n TFoo = class // @size 4\n",
                    " procedure Step; // @addr $1000\n end;\n",
                    "procedure Run; // @addr $1100\nimplementation\n",
                    "{ @routine $1000 TFoo_Step }\nprocedure TFoo.Step; begin end;\n{ @end $1000 }\n",
                    "{ @routine $1100 Run }\nprocedure Run; begin end;\n{ @end $1100 }\n",
                    "initialization\n Run;\nend.\n"
                ),
            )?;
            Ok(Self(root))
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn direct_staging_preserves_source_and_only_splices_retention_anchors() -> Result<()> {
        let fixture = Fixture::new("retention")?;
        fs::write(
            fixture.0.join("source/Demo.dpr"),
            "program Demo; // RecoveredExports.inc is optional\nuses {$IFDEF MSWINDOWS} Example in 'Example.pas' {$ENDIF}; begin Run; end.\n",
        )?;
        fs::write(
            fixture.0.join("source/Demo.pas"),
            "unit Demo; interface var ProgramData: Integer; // @addr $3000\nimplementation end.\n",
        )?;
        let unit_path = fixture.0.join("source/Example.pas");
        fs::write(
            &unit_path,
            fs::read_to_string(&unit_path)?.replace("implementation\n", "implementation\n{$X-}\n"),
        )?;
        let mut input = Project::open(&fixture.0)?;
        let target = fixture.0.join("staged");
        fs::create_dir_all(&target)?;
        fs::write(target.join("Obsolete.pas"), "old generated source")?;
        fs::write(target.join("Obsolete.dcu"), "old generated unit")?;
        let original = fs::read_to_string(fixture.0.join("source/Example.pas"))?;
        project(&mut input, &target, false)?;
        assert_eq!(fs::read_to_string(target.join("Example.pas"))?, original);
        assert!(!target.join("Obsolete.pas").exists());
        assert!(!target.join("Demo.pas").exists());
        assert!(!target.join("Obsolete.dcu").exists());
        let output = project(&mut input, &target, true)?;
        let retained = fs::read_to_string(target.join("Example.pas"))?;
        assert_eq!(retained.matches("procedure TFoo.Step;").count(), 1);
        assert!(retained.contains("function Address_TFoo_Step: Pointer;"));
        assert!(
            retained.find("begin Result := @TFoo.Step; end;").unwrap()
                < retained.find("initialization").unwrap()
        );
        assert!(retained.contains("// @addr $1000"));
        assert!(retained.contains("{$X-}\ninitialization"));
        assert!(output.bindings.method_lines["example"].contains_key(&0x1000));
        let program = fs::read_to_string(output.entry)?;
        assert!(program.contains("Example.Address_TFoo_Step"));
        assert!(program.contains("Example.Run"));
        assert!(program.contains("uses {$IFDEF MSWINDOWS} Example in 'Example.pas' {$ENDIF};"));
        assert!(program.find("exports").unwrap() < program.find("begin Run").unwrap());
        project(&mut input, &target, false)?;
        assert_eq!(fs::read_to_string(target.join("Example.pas"))?, original);
        assert_eq!(
            fs::read_to_string(fixture.0.join("source/Example.pas"))?,
            original
        );
        Ok(())
    }
}
