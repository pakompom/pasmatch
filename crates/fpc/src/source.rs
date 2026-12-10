//! Pair source definitions to FPC ELF names without requiring the unit to compile.
use crate::elf::{Image, Location};
use anyhow::{Context, Result, ensure};
use goblin::elf::sym;
use pasmatch::pascal::{model::DeclKind, types::TypeExpr};
use pasmatch::{
    pascal::{model::Node, parser::Parser},
    project::pascal_paths,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

#[derive(Serialize)]
pub(super) struct Pair {
    pub file: String,
    pub line: usize,
    pub routine: String,
    pub symbol: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_address: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub anchor: Option<String>,
    pub basis: &'static str,
}

#[derive(Default)]
pub(super) struct Inventory {
    pub pairs: BTreeMap<Location, Pair>,
    pub definitions: usize,
    pub unpaired: Vec<Value>,
}

#[derive(Clone, Copy, PartialEq, Serialize, Deserialize)]
enum Entry {
    Routine,
    Init,
    Final,
    Program,
}

#[derive(Serialize, Deserialize)]
struct Definition {
    file: String,
    line: usize,
    unit: String,
    owner: Option<String>,
    name: String,
    display: String,
    parent: Option<usize>,
    depth: usize,
    program: bool,
    address: Option<u32>,
    params: Vec<TypeExpr>,
    result: TypeExpr,
    overload: bool,
    entry: Entry,
}

#[derive(Default)]
struct Types {
    // A declaration with no simple alias target still shadows imported names.
    aliases: BTreeMap<(String, String), Option<String>>,
    imports: BTreeMap<String, BTreeSet<String>>,
    overloads: BTreeSet<(String, String, String)>,
}

impl Types {
    fn spelling(&self, unit: &str, value: &TypeExpr) -> Option<String> {
        if value.is_untyped() {
            return Some("formal".into());
        }
        if let TypeExpr::OpenArray(element) = value {
            return Some(format!(
                "array_of_{}",
                if element
                    .named()
                    .is_some_and(|s| s.eq_ignore_ascii_case("const"))
                {
                    "const".into()
                } else {
                    self.spelling(unit, element)?
                }
            ));
        }
        let mut name = value.named()?.to_ascii_uppercase();
        let mut owner = unit.to_owned();
        let mut seen = BTreeSet::new();
        loop {
            if let Some((scope, local)) = name.rsplit_once('.') {
                owner = scope.into();
                name = local.into();
            }
            if !seen.insert((owner.clone(), name.clone())) {
                return None;
            }
            let here = (owner.clone(), name.clone());
            let mut declarations = self
                .aliases
                .get_key_value(&here)
                .into_iter()
                .collect::<Vec<_>>();
            if declarations.is_empty()
                && let Some(imports) = self.imports.get(&owner)
            {
                declarations.extend(
                    imports
                        .iter()
                        .filter_map(|u| self.aliases.get_key_value(&(u.clone(), name.clone()))),
                );
            }
            match declarations.as_slice() {
                [((u, _), Some(target))] => {
                    owner = u.clone();
                    name = target.clone();
                }
                [] => {
                    return Some(match name.as_str() {
                        "INTEGER" | "NATIVEINT" => "LONGINT".into(),
                        "CARDINAL" | "NATIVEUINT" => "LONGWORD".into(),
                        "STRING" => "ANSISTRING".into(),
                        _ => name,
                    });
                }
                // FPC uses the unqualified declared name in a signature. If
                // every visible definition has that spelling, the symbol is
                // determined even when the units define different layouts.
                choices if choices.iter().all(|(_, target)| target.is_none()) => return Some(name),
                _ => return None,
            }
        }
    }
}

// FPC tprocdef.defaultmangledname hashes visible parameter spellings without
// their separators, then "$$" and the result spelling. Case matters to the CRC.
pub(super) fn crc(text: &str) -> String {
    let mut c = !0u32;
    for b in text.bytes() {
        c ^= u32::from(b);
        for _ in 0..8 {
            c = (c >> 1) ^ (0xedb88320 & (0u32.wrapping_sub(c & 1)));
        }
    }
    format!("$crc{:08X}", !c)
}

fn signature(params: &[String], result: Option<&str>) -> (String, String) {
    let result = result.map(|s| format!("$${s}")).unwrap_or_default();
    let text = params.iter().map(|s| format!("${s}")).collect::<String>() + &result;
    (text, crc(&(params.concat() + &result)))
}

impl Definition {
    fn signature(&self, types: &Types) -> Option<(String, String)> {
        let params = self
            .params
            .iter()
            .map(|p| types.spelling(&self.unit, p))
            .collect::<Option<Vec<_>>>()?;
        let result = if self.result.is_untyped() {
            None
        } else {
            Some(types.spelling(&self.unit, &self.result)?)
        };
        Some(signature(&params, result.as_deref()))
    }
}

fn collect_types(node: &Node, unit: &str, text: &str, types: &mut Types) {
    if let Some(d) = &node.declaration {
        if node.kind == "routine" {
            if d.is_overload() {
                types.overloads.insert((
                    unit.into(),
                    d.data.owner.as_deref().unwrap_or("").to_ascii_uppercase(),
                    d.pascal_routine_name().to_ascii_uppercase(),
                ));
            }
            return;
        }
        for method in &d.data.methods {
            if method.is_overload()
                && let Some(name) = method.data.method_name.as_deref()
            {
                types.overloads.insert((
                    unit.into(),
                    d.name.to_ascii_uppercase(),
                    name.to_ascii_uppercase(),
                ));
            }
        }
    }
    if node.kind == "uses" {
        types.imports.entry(unit.into()).or_default().extend(
            node.children
                .iter()
                .filter_map(|n| n.value.as_deref())
                .map(str::to_ascii_uppercase),
        );
    }
    if let Some(d) = &node.declaration
        && matches!(
            d.kind,
            DeclKind::Alias
                | DeclKind::Class
                | DeclKind::Record
                | DeclKind::Enum
                | DeclKind::Interface
        )
    {
        let target = d
            .data
            .typ
            .named()
            .filter(|_| d.kind == DeclKind::Alias)
            .filter(|_| {
                !text[d.start..d.end]
                    .split_once('=')
                    .is_some_and(|(_, r)| r.trim_start().to_ascii_lowercase().starts_with("type "))
            })
            .map(str::to_ascii_uppercase);
        types
            .aliases
            .insert((unit.into(), d.name.to_ascii_uppercase()), target);
    }
    if matches!(
        node.kind.as_str(),
        "unit" | "program" | "implementation" | "library"
    ) {
        for child in &node.children {
            collect_types(child, unit, text, types)
        }
    }
}

fn definitions(
    nodes: &[Node],
    unit: &str,
    file: &str,
    parent: Option<usize>,
    program: bool,
    markers: &BTreeMap<usize, Option<u32>>,
    out: &mut Vec<Definition>,
) {
    for node in nodes {
        let address = match markers.get(&node.first.start) {
            Some(None) => continue,
            Some(Some(address)) => Some(*address),
            None => None,
        };
        let (entry, name, owner, params, result, overload) =
            match (node.kind.as_str(), &node.declaration) {
                ("routine", Some(d)) if node.children.len() > 1 => {
                    let owner = d.data.owner.as_deref().map(str::to_owned);
                    let result = if d.data.routine_kind.as_deref() == Some("constructor") {
                        owner.clone().map(TypeExpr::Named).unwrap_or_default()
                    } else {
                        d.data.result.clone()
                    };
                    (
                        Entry::Routine,
                        d.pascal_routine_name().to_owned(),
                        owner,
                        d.data.params.iter().map(|p| p.typ.clone()).collect(),
                        result,
                        d.is_overload(),
                    )
                }
                ("block", _) if parent.is_none() && program => (
                    Entry::Program,
                    "program body".into(),
                    None,
                    vec![],
                    TypeExpr::Untyped,
                    false,
                ),
                ("initialization" | "block", _)
                    if parent.is_none() && !node.children.is_empty() =>
                {
                    (
                        Entry::Init,
                        "initialization".into(),
                        None,
                        vec![],
                        TypeExpr::Untyped,
                        false,
                    )
                }
                ("finalization", _) if parent.is_none() && !node.children.is_empty() => (
                    Entry::Final,
                    "finalization".into(),
                    None,
                    vec![],
                    TypeExpr::Untyped,
                    false,
                ),
                _ => continue,
            };
        let scope = parent.map(|i| out[i].display.clone()).unwrap_or_else(|| {
            owner
                .as_ref()
                .map_or_else(|| unit.into(), |o| format!("{unit}.{o}"))
        });
        let index = out.len();
        out.push(Definition {
            file: file.into(),
            line: node.first.line,
            address,
            program,
            unit: unit.into(),
            owner,
            name: name.clone(),
            display: format!("{scope}.{name}"),
            parent,
            depth: parent.map_or(0, |i| out[i].depth + 1),
            params,
            result,
            overload,
            entry,
        });
        if entry == Entry::Routine {
            definitions(
                &node.children,
                unit,
                file,
                Some(index),
                program,
                markers,
                out,
            );
        }
    }
}

struct Export<'a> {
    loc: Location,
    name: &'a str,
    suffix: &'a str,
}

fn nested_scopes(parent: &Pair, def: &Definition) -> Vec<String> {
    let Some((scope, leaf)) = parent.symbol.rsplit_once("_$$_") else {
        return vec![];
    };
    let (method, sig) = leaf.find('$').map_or((leaf, ""), |i| leaf.split_at(i));
    let join = if def.depth > 0 {
        "_"
    } else if def.owner.is_some() {
        ""
    } else {
        "$_$"
    };
    let mut scopes = vec![format!("{scope}{join}{leaf}")];
    // Nested prefixes use a shorter CRC threshold than the procedure's own symbol.
    if !sig.starts_with("$crc") && sig.len() > 12 {
        let (args, result) = sig
            .split_once("$$")
            .map_or((sig, None), |(a, r)| (a, Some(r)));
        let args = args
            .split('$')
            .filter(|x| !x.is_empty())
            .map(str::to_owned)
            .collect::<Vec<_>>();
        scopes.push(format!(
            "{scope}{join}{method}{}",
            signature(&args, result).1
        ));
    }
    scopes
}

// Store parsed headings independently of ELF addresses, so a unit edit or a relink
// only invalidates the source work it actually affects.
#[derive(Default, Serialize, Deserialize)]
struct Cache {
    revision: String,
    units: BTreeMap<String, Module>,
}

#[derive(Serialize, Deserialize)]
struct Module {
    hash: String,
    unit: String,
    definitions: Vec<Definition>,
    aliases: BTreeMap<String, Option<String>>,
    imports: BTreeSet<String>,
    overloads: BTreeSet<(String, String)>,
}

fn parse_unit(text: &str, file: &str, defines: &[String], hash: String) -> Result<Module> {
    let (name, tree, markers) = Parser::fpc_document(text, file, defines)
        .with_context(|| format!("Read FPC source definitions in {file}"))?;
    let unit = name.to_ascii_uppercase();
    let mut types = Types::default();
    collect_types(&tree, &unit, text, &mut types);
    let body = if tree.kind == "unit" {
        tree.children
            .iter()
            .find(|n| n.kind == "implementation")
            .context("Missing implementation")?
    } else {
        &tree
    };
    let mut defs = vec![];
    definitions(
        &body.children,
        &unit,
        file,
        None,
        tree.kind == "program",
        &markers,
        &mut defs,
    );
    let imports = types.imports.remove(&unit).unwrap_or_default();
    Ok(Module {
        hash,
        unit,
        definitions: defs,
        imports,
        aliases: types
            .aliases
            .into_iter()
            .map(|((_, k), v)| (k, v))
            .collect(),
        overloads: types
            .overloads
            .into_iter()
            .map(|(_, o, n)| (o, n))
            .collect(),
    })
}

pub(super) fn pair(
    root: &Path,
    directory: &Path,
    program: Option<&Path>,
    defines: &[String],
    native: &Image,
    anchors: Option<&Path>,
    cache: &Path,
) -> Result<Inventory> {
    let mut paths = pascal_paths(directory)?;
    if let Some(path) = program
        && path.is_file()
        && !paths.contains(&path.to_owned())
    {
        paths.push(path.to_owned());
    }
    let cache_path = cache.join("source-headings.json");
    let mut revision = Sha256::new();
    revision.update(fs::read(std::env::current_exe()?)?);
    revision.update(serde_json::to_vec(defines)?);
    let revision = format!("{:x}", revision.finalize());
    let mut saved = fs::read(&cache_path)
        .ok()
        .and_then(|bytes| serde_json::from_slice::<Cache>(&bytes).ok())
        .filter(|saved| saved.revision == revision)
        .unwrap_or_default();
    let inputs = paths
        .into_iter()
        .map(|path| {
            let file = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .into_owned();
            let old = saved.units.remove(&file);
            (path, file, old)
        })
        .collect::<Vec<_>>();
    let updated = inputs
        .into_par_iter()
        .map(|(path, file, old)| -> Result<_> {
            let bytes = fs::read(&path)?;
            let hash = format!("{:x}", Sha256::digest(&bytes));
            if let Some(old) = old
                && old.hash == hash
            {
                return Ok((file, old, false));
            }
            let text = std::str::from_utf8(&bytes)
                .with_context(|| format!("Read Pascal source {file}"))?;
            let module = parse_unit(text, &file, defines, hash)?;
            Ok((file, module, true))
        })
        .collect::<Result<Vec<_>>>()?;
    let changed =
        updated.iter().any(|(_, _, v)| *v) || !saved.units.is_empty() || saved.revision != revision;
    let saved = Cache {
        revision,
        units: updated.into_iter().map(|(f, m, _)| (f, m)).collect(),
    };
    if changed {
        fs::create_dir_all(cache)?;
        let temporary = cache_path.with_extension(format!("{}.tmp", std::process::id()));
        fs::write(&temporary, serde_json::to_vec(&saved)?)?;
        fs::rename(temporary, &cache_path)?;
    }
    let mut defs = Vec::new();
    let mut types = Types::default();
    for (_, mut module) in saved.units {
        let unit = module.unit;
        let offset = defs.len();
        for d in &mut module.definitions {
            if let Some(p) = &mut d.parent {
                *p += offset;
            }
        }
        defs.append(&mut module.definitions);
        types
            .imports
            .entry(unit.clone())
            .or_default()
            .extend(module.imports);
        types.aliases.extend(
            module
                .aliases
                .into_iter()
                .map(|(k, v)| ((unit.clone(), k), v)),
        );
        types.overloads.extend(
            module
                .overloads
                .into_iter()
                .map(|(o, n)| (unit.clone(), o, n)),
        );
    }
    match_definitions(defs, &types, native, anchors)
}

fn match_definitions(
    defs: Vec<Definition>,
    types: &Types,
    native: &Image,
    anchors: Option<&Path>,
) -> Result<Inventory> {
    let mut exports = BTreeMap::<(String, String), Vec<Export>>::new();
    for &loc in native.functions.keys() {
        for s in native.aliases(loc).filter(|s| s.kind == sym::STT_FUNC) {
            if let Some((scope, leaf)) = s.name.rsplit_once("_$$_") {
                let (name, suffix) = leaf.find('$').map_or((leaf, ""), |i| leaf.split_at(i));
                exports
                    .entry((scope.into(), name.into()))
                    .or_default()
                    .push(Export {
                        loc,
                        name: &s.name,
                        suffix,
                    });
            }
        }
    }
    let mut out = Inventory {
        definitions: defs.len(),
        ..Default::default()
    };
    let mut parents = BTreeMap::<usize, Location>::new();
    let mut reasons = vec!["no_qualified_native_name"; defs.len()];
    if let Some(path) = anchors {
        add_anchors(path, &defs, native, &mut out, &mut parents)?;
    }
    for depth in 0..=defs.iter().map(|d| d.depth).max().unwrap_or(0) {
        let mut families = BTreeMap::<usize, Vec<&Export>>::new();
        let mut sources = BTreeMap::<Location, BTreeSet<usize>>::new();
        for (i, d) in defs.iter().enumerate().filter(|(_, d)| d.depth == depth) {
            if d.entry == Entry::Program {
                if let Some(loc) = native
                    .names
                    .get("PASCALMAIN")
                    .copied()
                    .flatten()
                    .filter(|l| native.functions.contains_key(l))
                {
                    parents.insert(i, loc);
                    out.pairs.insert(
                        loc,
                        Pair {
                            baseline_address: d.address,
                            anchor: None,
                            file: d.file.clone(),
                            line: d.line,
                            routine: d.display.clone(),
                            symbol: "PASCALMAIN".into(),
                            basis: "program_entry",
                        },
                    );
                }
                continue;
            }
            let scopes = if let Some(parent) = d.parent {
                parents
                    .get(&parent)
                    .map(|loc| nested_scopes(&out.pairs[loc], &defs[parent]))
                    .unwrap_or_default()
            } else if let Some(owner) = &d.owner {
                vec![format!("{}$_${}_$_", d.unit, owner.to_ascii_uppercase())]
            } else if d.program {
                vec![format!("P${}", d.unit)]
            } else {
                vec![d.unit.clone()]
            };
            if d.parent.is_some() && scopes.is_empty() {
                reasons[i] = "unpaired_enclosing_routine";
            }
            let method = match d.entry {
                Entry::Init => "init".into(),
                Entry::Final => "finalize".into(),
                _ => d.name.to_ascii_uppercase(),
            };
            let candidates: Vec<_> = scopes
                .into_iter()
                .filter_map(|scope| exports.get(&(scope, method.clone())))
                .flatten()
                .collect();
            for e in &candidates {
                sources.entry(e.loc).or_default().insert(i);
            }
            families.insert(i, candidates);
        }
        let mut proposals = BTreeMap::<Location, Vec<(usize, &str, &str)>>::new();
        for (i, candidates) in families {
            let d = &defs[i];
            let sig = d.signature(types);
            let family = candidates.iter().map(|e| e.loc).collect::<BTreeSet<_>>();
            let unique = family.len() == 1
                && family.iter().all(|l| sources[l].len() == 1)
                && !d.overload
                && (d.parent.is_some()
                    || !types.overloads.contains(&(
                        d.unit.clone(),
                        d.owner.as_deref().unwrap_or("").to_ascii_uppercase(),
                        d.name.to_ascii_uppercase(),
                    )));
            if !family.is_empty() {
                reasons[i] = "unresolved_overload";
            }
            let mut agreed = BTreeMap::new();
            for e in candidates {
                let matched = sig
                    .as_ref()
                    .is_some_and(|(text, crc)| e.suffix == text || e.suffix == crc);
                if matched || unique {
                    let basis = if d.entry != Entry::Routine {
                        "unit_entry"
                    } else if matched {
                        "qualified_signature"
                    } else {
                        "unique_qualified_name"
                    };
                    agreed.insert(e.loc, (e.name, basis));
                }
            }
            if agreed.len() == 1 {
                let (loc, (symbol, basis)) = agreed.pop_first().unwrap();
                proposals.entry(loc).or_default().push((i, symbol, basis));
            }
        }
        for (loc, choices) in proposals {
            if let [(i, symbol, basis)] = choices.as_slice() {
                let d = &defs[*i];
                if let Some(existing) = parents.get(i) {
                    if *existing == loc {
                        let paired = out.pairs.get_mut(&loc).unwrap();
                        paired.basis = basis;
                        paired.symbol = (*symbol).into();
                    }
                    continue;
                }
                if out.pairs.contains_key(&loc) {
                    reasons[*i] = "conflicting_identity";
                    continue;
                }
                parents.insert(*i, loc);
                out.pairs.insert(
                    loc,
                    Pair {
                        file: d.file.clone(),
                        line: d.line,
                        routine: d.display.clone(),
                        symbol: (*symbol).into(),
                        baseline_address: d.address,
                        anchor: None,
                        basis,
                    },
                );
            }
        }
    }
    for (i, d) in defs.into_iter().enumerate() {
        if !parents.contains_key(&i) {
            out.unpaired.push(
                serde_json::json!({"file":d.file,"line":d.line,"routine":d.display,
                "baseline_address":d.address,"reason":reasons[i]}),
            );
        }
    }
    Ok(out)
}

// Only externally witnessed identities qualify here. Inferred call/order candidates
// and earlier name-based pairs do not supply independent cross-build evidence.
fn add_anchors(
    path: &Path,
    defs: &[Definition],
    native: &Image,
    out: &mut Inventory,
    parents: &mut BTreeMap<usize, Location>,
) -> Result<()> {
    let text = fs::read_to_string(path)
        .with_context(|| format!("Read source anchors {}", path.display()))?;
    let mut lines = text.lines();
    ensure!(
        lines.next() == Some("windows_va\tlinux_va\twindows_name\tlinux_symbol\tbasis\tevidence"),
        "Expected the cross-build identity TSV header"
    );
    let mut by_address = BTreeMap::<u32, Vec<usize>>::new();
    for (i, d) in defs.iter().enumerate() {
        if let Some(a) = d.address {
            by_address.entry(a).or_default().push(i);
        }
    }
    let mut target_owner = BTreeMap::<Location, usize>::new();
    for (line, row) in lines.enumerate() {
        let cells: Vec<_> = row.splitn(6, '\t').collect();
        ensure!(
            cells.len() == 6,
            "Malformed source anchor at line {}",
            line + 2
        );
        let evidence = cells[5];
        if cells[4] != "anchor"
            || !(evidence.starts_with("registration ") || evidence.starts_with("class metadata: "))
        {
            continue;
        }
        let parse = |s: &str| u32::from_str_radix(s.trim_start_matches("0x"), 16);
        let address = parse(cells[0])?;
        let Some(owners) = by_address.get(&address) else {
            continue;
        };
        let [i] = owners.as_slice() else { continue };
        let target = parse(cells[1])?;
        let loc = native
            .names
            .get(cells[3])
            .copied()
            .flatten()
            .filter(|l| native.address(*l) == target)
            .with_context(|| {
                format!(
                    "ELF symbol and address disagree at {}:{}",
                    path.display(),
                    line + 2
                )
            })?;
        if !native.functions.contains_key(&loc) {
            continue;
        }
        ensure!(
            target_owner.insert(loc, *i).is_none_or(|v| v == *i)
                && parents.insert(*i, loc).is_none_or(|v| v == loc),
            "Contradictory source anchor at {}:{}",
            path.display(),
            line + 2
        );
        let d = &defs[*i];
        out.pairs.entry(loc).or_insert_with(|| Pair {
            file: d.file.clone(),
            line: d.line,
            routine: d.display.clone(),
            baseline_address: Some(address),
            symbol: cells[3].into(),
            basis: "cross_build_anchor",
            anchor: Some(evidence.into()),
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::Symbol;

    fn read(source: &str) -> Result<(Vec<Definition>, Types)> {
        let (name, tree, markers) = Parser::fpc_document(source, "Foo.pas", &[])?;
        let unit = name.to_ascii_uppercase();
        let mut ts = Types::default();
        collect_types(&tree, &unit, source, &mut ts);
        let body = tree
            .children
            .iter()
            .find(|n| n.kind == "implementation")
            .unwrap();
        let mut defs = vec![];
        definitions(
            &body.children,
            &unit,
            "Foo.pas",
            None,
            false,
            &markers,
            &mut defs,
        );
        Ok((defs, ts))
    }
    fn image(names: &[&str]) -> Image {
        let mut native = Image::fixture(&vec![0xc3; names.len()], &[], 0x1000);
        for (i, name) in names.iter().enumerate() {
            let loc = (1, i as u32);
            native.names.insert((*name).into(), Some(loc));
            native.symbols.push(Symbol {
                name: (*name).into(),
                undefined: false,
                location: Some(loc),
                kind: sym::STT_FUNC,
                size: 1,
            });
            native.functions.insert(loc, i);
            native.at.insert(loc, vec![i]);
        }
        native
    }

    #[test]
    fn fpc_hashes_mangled_parameter_spellings_and_return_type() {
        let params = [
            "TVECTOR4F",
            "TVECTOR4F",
            "TVECTOR4F",
            "SINGLE",
            "TVECTOR4F",
            "TVECTOR4F",
        ]
        .map(str::to_string);
        assert_eq!(signature(&params, Some("LONGINT")).1, "$crcB30FFBDA");
    }

    #[test]
    fn definitions_pair_overloads_and_locals_independently_of_order() -> Result<()> {
        let (defs, types) = read(
            r#"unit Foo; interface
type TId=Longint;
procedure Draw(A:TId); overload;
procedure Draw(A:Byte); overload;
implementation
{ @routine $4010 DrawByte }
{ @nested $4018 Helper }
procedure Draw(A:Byte);
  procedure Helper; begin end;
begin Helper end;
{ @end $4010 }
{ @routine $4020 DrawId }
procedure Draw(A:TId);
  { @nested $4028 Helper }
  procedure Helper; begin end;
begin Helper end;
{ @end $4020 }
{$ifdef FPC} procedure Linux; begin end; {$else} procedure WinOnly; begin end; {$endif}
{ @scaffold Unused } procedure Unused; begin end; { @endscaffold Unused }
end."#,
        )?;
        let native = image(&[
            "FOO_$$_DRAW$LONGINT",
            "FOO_$$_DRAW$BYTE",
            "FOO$_$DRAW$BYTE_$$_HELPER",
            "FOO$_$DRAW$LONGINT_$$_HELPER",
            "FOO_$$_DRAW$WORD",
            "FOO_$$_LINUX",
            "FOO_$$_WINONLY",
            "FOO_$$_UNUSED",
        ]);
        let out = match_definitions(defs, &types, &native, None)?;
        assert_eq!((out.definitions, out.pairs.len()), (5, 5));
        for (i, address) in [0x4020, 0x4010, 0x4018, 0x4028].into_iter().enumerate() {
            assert_eq!(out.pairs[&(1, i as u32)].baseline_address, Some(address));
            assert_eq!(out.pairs[&(1, i as u32)].basis, "qualified_signature");
        }
        assert!(out.pairs.contains_key(&(1, 5)));
        Ok(())
    }

    #[test]
    fn missing_overload_signatures_cannot_be_paired_by_elimination() -> Result<()> {
        let (defs, types) = read(
            "unit Foo; interface implementation procedure F(A:Byte);begin end; procedure F(A:Word);begin end; end.",
        )?;
        let native = image(&["FOO_$$_F$WORD", "FOO_$$_F$LONGINT"]);
        let out = match_definitions(defs, &types, &native, None)?;
        assert_eq!(out.pairs.len(), 1);
        assert_eq!(out.unpaired[0]["reason"], "unresolved_overload");
        Ok(())
    }

    #[test]
    fn equally_named_imported_types_preserve_the_mangled_overload_spelling() -> Result<()> {
        let (defs, mut types) = read(
            "unit Foo; interface uses A, B; implementation procedure F(V:TVec); overload; begin end; procedure F(V:Byte); overload; begin end; end.",
        )?;
        let native = image(&["FOO_$$_F$TVEC", "FOO_$$_F$BYTE"]);
        let a = ("A".to_owned(), "TVEC".to_owned());
        let b = ("B".to_owned(), "TVEC".to_owned());
        types.aliases.insert(a.clone(), None);
        types.aliases.insert(b, None);
        assert_eq!(
            match_definitions(defs, &types, &native, None)?.pairs.len(),
            2
        );
        types.aliases.insert(a, Some("LONGINT".into()));
        assert_eq!(types.spelling("FOO", &"TVec".into()), None);
        Ok(())
    }

    #[test]
    fn abbreviated_implementations_inherit_the_interface_signature() -> Result<()> {
        let (defs, types) = read(
            "unit Foo; interface function F(A:Integer):Byte; implementation function F;begin Result:=1 end; end.",
        )?;
        let native = image(&["FOO_$$_F$LONGINT$$BYTE", "FOO_$$_F"]);
        let out = match_definitions(defs, &types, &native, None)?;
        assert_eq!(out.pairs.len(), 1);
        assert_eq!(out.pairs[&(1, 0)].basis, "qualified_signature");
        Ok(())
    }

    #[test]
    fn cross_build_anchors_require_the_source_marker_and_elf_symbol_at_the_reported_address()
    -> Result<()> {
        let src = "unit Foo; interface implementation { @routine $4010 Old } procedure Old;begin end; { @end $4010 } end.";
        let native = image(&["FOO_$$_NEW"]);
        let path = std::env::temp_dir().join(format!(
            "pasmatch-fpc-source-anchor-{}.tsv",
            std::process::id()
        ));
        let trial = |basis: &str, source: &str, target: &str| -> Result<Inventory> {
            fs::write(
                &path,
                format!(
                    "windows_va\tlinux_va\twindows_name\tlinux_symbol\tbasis\tevidence\n{source}\t{target}\tOld\tFOO_$$_NEW\t{basis}\tregistration Test\n"
                ),
            )?;
            let (defs, types) = read(src)?;
            match_definitions(defs, &types, &native, Some(&path))
        };
        assert!(trial("candidate", "0x4010", "0x1000")?.pairs.is_empty());
        assert!(trial("anchor", "0x4999", "0x1000")?.pairs.is_empty());
        assert!(trial("anchor", "0x4010", "0x1001").is_err());
        let out = trial("anchor", "0x4010", "0x1000")?;
        assert_eq!(out.pairs[&(1, 0)].basis, "cross_build_anchor");
        fs::remove_file(path)?;
        Ok(())
    }
}
