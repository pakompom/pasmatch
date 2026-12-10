//! Per-target native identities without rewriting the baseline Pascal annotations.
use super::{
    Document,
    library::{Library, Routine},
};
use crate::pascal::{
    annotations, lexer,
    model::{Decl, Node},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
#[cfg(test)]
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Reference {
    pub address: u32,
    pub end: bool,
    pub role: String,
}

fn address(text: &str) -> Result<u32> {
    let value = if text.to_ascii_lowercase().starts_with("sub_") {
        u32::from_str_radix(&text[4..], 16)?
    } else {
        u32::try_from(annotations::integer(text)?)?
    };
    ensure!(
        value != 0,
        "A target binding requires a nonzero Win32 address"
    );
    Ok(value)
}

/// Inventory semantic annotations, not arbitrary hexadecimal prose or code constants.
pub fn references(text: &str, source: &str) -> Result<Vec<Reference>> {
    let pattern = regex::Regex::new(
        r#"(?i)(?:^|\s)@(addr|codeend|indirect|calls|indexrefs|routine|end|nested|unrecovered|unit-initialization|unit-finalization)\s+(?:"([^"]*)"|([^\s]+))"#,
    )?;
    let mut out = BTreeSet::new();
    for token in lexer::scan(text, source)?
        .iter()
        .filter(|t| t.kind == lexer::Kind::Comment)
    {
        for capture in pattern.captures_iter(&token.value) {
            let role = capture[1].to_ascii_lowercase();
            let value = capture.get(2).or_else(|| capture.get(3)).unwrap().as_str();
            if matches!(role.as_str(), "unit-initialization" | "unit-finalization")
                && value.eq_ignore_ascii_case("@unbound")
            {
                continue;
            }
            let values = if matches!(role.as_str(), "calls" | "indexrefs") {
                value
                    .split(|c: char| c.is_whitespace() || c == ',')
                    .filter(|s| !s.is_empty())
                    .collect::<Vec<_>>()
            } else {
                vec![value]
            };
            for value in values {
                out.insert(Reference {
                    address: address(value)
                        .with_context(|| format!("{source}:{} @{role}", token.line))?,
                    end: role == "codeend",
                    role: role.clone(),
                });
            }
        }
    }
    Ok(out.into_iter().collect())
}

pub fn library_references(library: &Library) -> Vec<Reference> {
    let mut out = BTreeSet::new();
    let mut add = |role: &str, address, end| {
        out.insert(Reference {
            address,
            end,
            role: role.into(),
        });
    };
    for row in &library.matches {
        add("library.matches.address", row.address, false);
        add("library.matches.end", row.end, true);
    }
    for row in &library.globals {
        add("library.globals.address", row.address, false);
    }
    for row in &library.resourcestrings {
        add("library.resourcestrings.address", row.address, false);
        for cell in &row.reference_cells {
            add("library.resourcestrings.reference_cells", cell.0, false);
        }
    }
    out.into_iter().collect()
}
#[derive(Deserialize)]
struct File {
    version: u32,
    #[serde(default)]
    sha256: Option<[String; 2]>,
    addresses: BTreeMap<String, Option<u32>>,
    #[serde(default)]
    ends: BTreeMap<String, Option<u32>>,
    #[serde(default)]
    owners: BTreeMap<String, u32>,
    #[serde(default)]
    symbols: BTreeMap<String, Option<u32>>,
    #[serde(default)]
    overrides: BTreeMap<String, Option<u32>>,
    #[serde(default)]
    end_overrides: BTreeMap<String, Option<u32>>,
    /// Explicit native redirect edges in this target only, never baseline addresses.
    #[serde(default)]
    aliases: BTreeMap<String, u32>,
    /// Reviewed library functions present only in this target, in catalog row format.
    #[serde(default)]
    library_matches: Vec<Routine>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Unresolved {
    pub source: String,
    pub name: String,
    pub role: String,
    pub address: u32,
    /// The baseline routine containing an instruction-site annotation.
    pub owner: Option<u32>,
}

pub struct TargetBindings {
    pub path: PathBuf,
    sha256: Option<[String; 2]>,
    addresses: BTreeMap<u32, Option<u32>>,
    ends: BTreeMap<u32, Option<u32>>,
    owners: BTreeMap<u32, u32>,
    symbols: BTreeMap<String, Option<u32>>,
    aliases: BTreeMap<u32, u32>,
    library_matches: Vec<Routine>,
    pub unresolved: BTreeSet<Unresolved>,
}

fn target_library_row(row: &Routine) -> Result<(u32, u32, String)> {
    ensure!(
        row.address > 0
            && row.address < row.end
            && row.symbol.contains('.')
            && !row.unit.is_empty(),
        "Invalid target library extent, unit or symbol"
    );
    Ok((row.address, row.end, row.symbol.to_lowercase()))
}
impl TargetBindings {
    pub fn open(path: &Path) -> Result<Self> {
        let file: File = serde_json::from_slice(&fs::read(path)?)
            .with_context(|| format!("Reading target bindings {}", path.display()))?;
        ensure!(
            file.version == 1,
            "Unsupported target bindings version {}",
            file.version
        );
        fn points(values: BTreeMap<String, Option<u32>>) -> Result<BTreeMap<u32, Option<u32>>> {
            let mut out = BTreeMap::new();
            for (key, value) in values {
                ensure!(
                    value != Some(0),
                    "Binding {key} must use null for an unresolved address, not zero"
                );
                ensure!(
                    out.insert(address(&key)?, value).is_none(),
                    "Duplicate binding address {key}"
                );
            }
            Ok(out)
        }
        let mut addresses = points(file.addresses)?;
        addresses.extend(points(file.overrides)?);
        let mut ends = points(file.ends)?;
        ends.extend(points(file.end_overrides)?);
        let mut owners = BTreeMap::new();
        for (site, owner) in file.owners {
            ensure!(
                owner != 0 && owners.insert(address(&site)?, owner).is_none(),
                "Invalid or duplicate binding owner {site}"
            );
        }
        let mut symbols = BTreeMap::new();
        for (name, target) in file.symbols {
            ensure!(
                name.contains('.') && target != Some(0),
                "Invalid target symbol binding {name}"
            );
            ensure!(
                symbols.insert(name.to_lowercase(), target).is_none(),
                "Duplicate target symbol binding {name}"
            );
        }
        let mut aliases = BTreeMap::new();
        for (entry, target) in file.aliases {
            ensure!(
                target != 0 && aliases.insert(address(&entry)?, target).is_none(),
                "Invalid or duplicate native alias {entry}"
            );
        }
        let mut library_addresses = BTreeSet::new();
        let mut library_symbols = BTreeSet::new();
        for row in &file.library_matches {
            let (start, _, symbol) = target_library_row(row)?;
            ensure!(
                library_addresses.insert(start) && library_symbols.insert(symbol),
                "Duplicate target-only library address or symbol"
            );
        }
        if !file.library_matches.is_empty() {
            ensure!(
                file.sha256
                    .as_ref()
                    .is_some_and(|hashes| hashes[1].len() == 64
                        && hashes[1].bytes().all(|b| b.is_ascii_hexdigit())),
                "Target-only library matches require the target SHA-256"
            );
        }
        Ok(Self {
            path: path.to_owned(),
            sha256: file.sha256,
            addresses,
            ends,
            owners,
            symbols,
            aliases,
            library_matches: file.library_matches,
            unresolved: BTreeSet::new(),
        })
    }

    pub fn validate_inputs(&self, target: Option<&str>, baseline: Option<&str>) -> Result<()> {
        ensure!(
            self.library_matches.is_empty() || target.is_some_and(|hash| !hash.is_empty()),
            "Target-only library matches require a SHA-256-pinned project target"
        );
        for (index, expected, description) in [
            (0, baseline, "baseline library"),
            (1, target, "selected target"),
        ] {
            if let Some(expected) = expected.filter(|value| !value.is_empty()) {
                ensure!(
                    self.sha256
                        .as_ref()
                        .is_some_and(|hashes| hashes[index].eq_ignore_ascii_case(expected)),
                    "{}: target binding SHA-256 does not match the {description}",
                    self.path.display()
                );
            }
        }
        Ok(())
    }

    pub fn resolve(&self, old: u32, end: bool) -> Result<Option<u32>> {
        let value = if end {
            self.ends.get(&old)
        } else {
            self.addresses.get(&old)
        };
        value.copied().with_context(|| format!("{}: missing {}binding for baseline address {old:#010X}; add a target address or explicit null", self.path.display(), if end { "end " } else { "" }))
    }

    pub fn symbol(&self, unit: &str, name: &str) -> Option<u32> {
        self.symbols
            .get(&format!("{unit}.{name}").to_lowercase())
            .copied()
            .flatten()
    }

    pub fn native_aliases(
        &self,
        image: &crate::native::image::Image,
    ) -> Result<BTreeMap<u32, u32>> {
        validate_native_aliases(image, &self.aliases)
            .with_context(|| format!("Validating native aliases in {}", self.path.display()))
    }

    fn unresolved(&mut self, source: &str, name: &str, role: &str, old: u32, owner: Option<u32>) {
        self.unresolved.insert(Unresolved {
            source: source.into(),
            name: name.into(),
            role: role.into(),
            address: old,
            owner,
        });
    }

    fn declaration(&mut self, d: &mut Decl) -> Result<()> {
        let name = d.name.clone();
        self.scoped_declaration(d, &name)
    }

    fn scoped_declaration(&mut self, d: &mut Decl, name: &str) -> Result<()> {
        let unit = Path::new(
            d.source
                .rsplit_once(':')
                .map_or(d.source.as_str(), |(path, _)| path),
        )
        .file_stem()
        .context("Declaration unit missing")?
        .to_string_lossy();
        let symbol = format!("{unit}.{name}");
        let meta = &mut d.meta;
        let old = meta.addr;
        if let Some(&target) = self.symbols.get(&symbol.to_lowercase()) {
            ensure!(
                old.is_none(),
                "{symbol} has both a baseline address and a symbol binding"
            );
            if meta.unbound {
                d.data.binding_symbol = Some(symbol);
                meta.addr = target;
                meta.unbound = target.is_none();
                if meta.unbound {
                    self.unresolved(&d.source, &d.name, "symbol", 0, None);
                }
            }
        }
        if let Some(old) = old {
            d.data.binding_address = Some(old);
            meta.addr = self.resolve(old, false)?;
            if meta.addr.is_none() {
                self.unresolved(&d.source, &d.name, "addr", old, None);
                meta.unbound = true;
                meta.stackpop = None;
                meta.countedstack = None;
            }
        }
        for (key, slot) in [
            ("codeend", &mut meta.codeend),
            ("indirect", &mut meta.indirect),
        ] {
            if let Some(value) = slot.take()
                && !meta.unbound
            {
                *slot = self.resolve(value, key == "codeend")?;
                if slot.is_none() {
                    self.unresolved(
                        &d.source,
                        &d.name,
                        key,
                        value,
                        old.filter(|_| key == "codeend"),
                    );
                }
            }
        }
        for (key, sites) in [
            ("calls", &mut meta.calls),
            ("indexrefs", &mut meta.indexrefs),
        ] {
            for site in std::mem::take(sites) {
                if !meta.unbound
                    && let Some(target) = self.resolve(site, false)?
                {
                    sites.push(target);
                } else {
                    self.unresolved(
                        &d.source,
                        &d.name,
                        key,
                        site,
                        self.owners.get(&site).copied(),
                    );
                }
            }
        }
        if meta.calls.is_empty() {
            meta.stackpop = None;
        }
        for method in &mut d.data.methods {
            self.declaration(method)?;
        }
        Ok(())
    }

    pub fn document(&mut self, document: &mut Document) -> Result<()> {
        // Validate all annotations even when their owning donor routine is unbound.
        for reference in references(&document.text, &document.path.to_string_lossy())? {
            self.resolve(reference.address, reference.end)?;
        }
        fn visit(bindings: &mut TargetBindings, node: &mut Node, scope: &str) -> Result<()> {
            let mut child_scope = scope.to_owned();
            if let Some(d) = &mut node.declaration {
                let name = if scope.is_empty() {
                    d.name.clone()
                } else {
                    format!("{scope}_{}", d.name)
                };
                bindings.scoped_declaration(d, &name)?;
                if node.kind == "routine" {
                    child_scope = name;
                }
            }
            for child in &mut node.children {
                visit(bindings, child, &child_scope)?;
            }
            Ok(())
        }
        visit(self, &mut document.tree, "")?;
        let mut symbols = BTreeMap::<String, BTreeSet<u32>>::new();
        document.tree.visit(&mut |node| {
            if let Some(d) = &node.declaration {
                if let Some(symbol) = d.data.binding_symbol.as_deref()
                    && let Some(target) = d.meta.addr.map(u64::from)
                {
                    symbols
                        .entry(
                            symbol
                                .split_once('.')
                                .map_or(symbol, |(_, name)| name)
                                .to_lowercase(),
                        )
                        .or_default()
                        .insert(target as u32);
                }
                for method in &d.data.methods {
                    if method.data.binding_symbol.is_some()
                        && let Some(target) = method.meta.addr
                    {
                        symbols
                            .entry(method.name.to_lowercase())
                            .or_default()
                            .insert(target);
                    }
                }
            }
        });
        let mut owning_address = 0;
        for body in &mut document.owned_bodies {
            if body.address != 0 {
                body.address = self.resolve(body.address, false)?.unwrap_or(0);
                if body.address == 0 {
                    body.recovered = false;
                }
            } else if let Some(targets) = symbols.get(&body.name.to_lowercase()) {
                ensure!(
                    targets.len() == 1,
                    "Ambiguous target symbol for {}",
                    body.name
                );
                body.address = *targets.first().unwrap();
                body.recovered = true;
            }
            if let Some(parent) = body.parent {
                body.parent = Some(if parent == 0 {
                    owning_address
                } else {
                    self.resolve(parent, false)?.unwrap_or(0)
                });
                if body.parent == Some(0) {
                    body.recovered = false;
                }
            } else {
                owning_address = body.address;
            }
            if let Some(signature) = &mut body.signature {
                self.declaration(signature)?;
            }
        }
        Ok(())
    }

    /// Parsing uses the baseline library first; matching sees only mapped target facts.
    pub fn library(&mut self, library: &mut Library) -> Result<()> {
        for reference in library_references(library) {
            self.resolve(reference.address, reference.end)?;
        }
        let mut map = |section: &str, name: &str, old: u32, end: bool| -> Result<Option<u32>> {
            let mapped = self.resolve(old, end)?;
            if mapped.is_none() {
                let key = if end { "end" } else { "address" };
                self.unresolved(
                    "reference/library_matches.json",
                    name,
                    &format!("library.{section}.{key}"),
                    old,
                    None,
                );
            }
            Ok(mapped)
        };
        library.clear_index();
        let mut routines = Vec::new();
        for mut row in std::mem::take(&mut library.matches) {
            let address = map("matches", &row.symbol, row.address, false)?;
            let end = map("matches", &row.symbol, row.end, true)?;
            if let (Some(address), Some(end)) = (address, end) {
                row.address = address;
                row.end = end;
                routines.push(row);
            }
        }
        library.matches = routines;
        let mut globals = Vec::new();
        for mut row in std::mem::take(&mut library.globals) {
            if let Some(a) = map("globals", &row.symbol, row.address, false)? {
                row.address = a;
                globals.push(row);
            }
        }
        library.globals = globals;
        let mut resources = Vec::new();
        for mut row in std::mem::take(&mut library.resourcestrings) {
            if let Some(a) = map("resourcestrings", &row.symbol, row.address, false)? {
                row.address = a;
                resources.push(row);
            }
        }
        for row in &mut resources {
            let mut cells = Vec::new();
            for mut cell in std::mem::take(&mut row.reference_cells) {
                if let Some(a) = self.resolve(cell.0, false)? {
                    cell.0 = a;
                    cells.push(cell);
                }
            }
            row.reference_cells = cells;
        }
        library.resourcestrings = resources;
        let mut addresses: BTreeSet<_> = library.matches.iter().map(|r| r.address).collect();
        let mut symbols: BTreeSet<_> = library
            .matches
            .iter()
            .map(|r| r.symbol.to_lowercase())
            .collect();
        for row in &self.library_matches {
            let (start, _, symbol) = target_library_row(row)?;
            ensure!(
                addresses.insert(start) && symbols.insert(symbol.clone()),
                "Target-only library match conflicts with mapped catalog: {symbol}"
            );
            library.matches.push(row.clone());
        }

        library.input_sha256 = None;
        Ok(())
    }

    /// A missing native site is evidence still to recover, not permission to declare exactness.
    pub fn routine_issues(&self, target: u32) -> Vec<String> {
        self.unresolved
            .iter()
            .filter(|issue| {
                matches!(
                    issue.role.as_str(),
                    "calls" | "indexrefs" | "codeend" | "indirect"
                )
            })
            .filter(|issue| match issue.owner {
                Some(owner) => self.addresses.get(&owner) == Some(&Some(target)),
                None => true,
            })
            .map(|issue| {
                format!(
                    "Target binding unresolved: {} @{} at baseline {:#010X} ({})",
                    issue.name, issue.role, issue.address, issue.source
                )
            })
            .collect()
    }
}

/// Each explicit edge must be exactly a direct redirect. Similar bodies,
/// arbitrary wrappers and undeclared intermediate jumps prove no alias identity.
fn validate_native_aliases(
    image: &crate::native::image::Image,
    aliases: &BTreeMap<u32, u32>,
) -> Result<BTreeMap<u32, u32>> {
    for (&entry, &target) in aliases {
        for address in [entry, target] {
            ensure!(
                image
                    .section(address)
                    .is_some_and(|section| section.flags & 0x20000000 != 0)
                    && image.read_exact(address, 1).is_ok(),
                "Native alias {entry:#x}->{target:#x} is not file-backed executable code"
            );
        }
        let head = image.read_exact(entry, 1)?[0];
        let destination = match head {
            0xe9 => {
                let bytes = image.read_exact(entry, 5)?;
                entry
                    .wrapping_add(5)
                    .wrapping_add(u32::from_le_bytes(bytes[1..5].try_into()?))
            }
            0x68 => {
                let bytes = image.read_exact(entry, 6)?;
                ensure!(
                    bytes[5] == 0xc3,
                    "Native alias {entry:#x} is not PUSH imm32; RET"
                );
                u32::from_le_bytes(bytes[1..5].try_into()?)
            }
            _ => anyhow::bail!("Native alias {entry:#x} is neither E9 rel32 nor PUSH imm32; RET"),
        };
        ensure!(
            destination == target,
            "Native alias {entry:#x} redirects to {destination:#x}, not declared {target:#x}"
        );
    }
    let mut result = BTreeMap::new();
    for &entry in aliases.keys() {
        let mut current = entry;
        let mut visited = BTreeSet::new();
        while let Some(&next) = aliases.get(&current) {
            ensure!(
                visited.insert(current),
                "Cycle in native alias chain at {current:#x}"
            );
            ensure!(
                visited.len() <= 16,
                "Native alias chain exceeds 16 redirects at {entry:#x}"
            );
            current = next;
        }
        result.insert(entry, current);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_aliases_require_explicit_exact_redirect_edges() -> Result<()> {
        let mut bytes = vec![0x90; 64];
        bytes[0] = 0xe9;
        bytes[1..5].copy_from_slice(&11u32.to_le_bytes());
        bytes[16] = 0x68;
        bytes[17..21].copy_from_slice(&0x1020u32.to_le_bytes());
        bytes[21] = 0xc3;
        bytes[32] = 0xc3;
        let image = crate::native::image::Image::fixture(0x1000, bytes.clone(), vec![]);
        let aliases = [(0x1000, 0x1010), (0x1010, 0x1020)].into();
        assert_eq!(
            validate_native_aliases(&image, &aliases)?,
            [(0x1000, 0x1020), (0x1010, 0x1020)].into()
        );
        assert!(validate_native_aliases(&image, &[(0x1000, 0x1020)].into()).is_err());
        assert!(validate_native_aliases(&image, &[(0x1020, 0x1030)].into()).is_err());
        bytes[0] = 0xe8;
        let call = crate::native::image::Image::fixture(0x1000, bytes, vec![]);
        assert!(validate_native_aliases(&call, &aliases).is_err());
        Ok(())
    }

    #[test]
    fn native_alias_cycles_and_unbounded_chains_are_rejected() {
        let mut bytes = vec![0x90; 256];
        for i in 0..18usize {
            bytes[i * 8] = 0xe9;
            bytes[i * 8 + 1..i * 8 + 5].copy_from_slice(&3u32.to_le_bytes());
        }
        let image = crate::native::image::Image::fixture(0x1000, bytes.clone(), vec![]);
        let aliases = (0..17u32)
            .map(|i| (0x1000 + i * 8, 0x1008 + i * 8))
            .collect();
        assert!(
            validate_native_aliases(&image, &aliases)
                .err()
                .unwrap()
                .to_string()
                .contains("exceeds 16")
        );
        bytes[9..13].copy_from_slice(&(-13i32).to_le_bytes());
        let image = crate::native::image::Image::fixture(0x1000, bytes, vec![]);
        assert!(
            validate_native_aliases(&image, &[(0x1000, 0x1008), (0x1008, 0x1000)].into())
                .err()
                .unwrap()
                .to_string()
                .contains("Cycle")
        );
    }

    #[test]
    fn inventory_recognizes_native_roles_without_touching_numeric_code_or_notes() -> Result<()> {
        let text = "// prose $401099\nprocedure F; // @addr sub_401000 @calls \"$401010,0x401020\" @note \"address $401777\"\n\
            { @routine $401000 F }\nbegin Value := $401088; end;\n{ @end $401000 }\n\
            // @unit-finalization $401030\n";
        let found = references(text, "Probe.pas")?;
        assert_eq!(
            found.iter().map(|r| r.address).collect::<BTreeSet<_>>(),
            [0x401000, 0x401010, 0x401020, 0x401030].into()
        );
        assert!(found.iter().any(|r| r.role == "unit-finalization"));
        assert!(found.iter().all(|r| !r.end));
        Ok(())
    }

    #[test]
    fn library_end_bindings_are_distinct_and_unbound_rows_never_leak() -> Result<()> {
        let data = json!({"input_sha256":"baseline", "matches":[
            {"unit":"System","symbol":"System.A","address":"0x401000","end":"0x401010"},
            {"unit":"System","symbol":"System.B","address":"0x401010","end":"0x401020"}
        ],"globals":[{"symbol":"System.G","address":"0x402000","size":4}],
        "resourcestrings":[{"symbol":"SysConst.S","address":"0x403000","reference_cells":["0x402010"]}]});
        let mut library: Library = serde_json::from_value(data)?;
        let refs = library_references(&library);
        assert!(refs.iter().any(|r| r.address == 0x401010 && r.end));
        assert!(refs.iter().any(|r| r.address == 0x401010 && !r.end));
        let mut bindings = TargetBindings {
            path: "bindings.json".into(),
            sha256: Some(["baseline".into(), "target".into()]),
            addresses: [
                (0x401000, Some(0x501000)),
                (0x401010, Some(0x501020)),
                (0x401020, None),
                (0x402000, None),
                (0x402010, Some(0x502010)),
                (0x403000, Some(0x503000)),
            ]
            .into(),
            ends: [(0x401010, Some(0x501010)), (0x401020, None)].into(),
            owners: BTreeMap::new(),
            symbols: BTreeMap::new(),
            aliases: BTreeMap::new(),
            library_matches: Vec::new(),
            unresolved: BTreeSet::new(),
        };
        bindings.library(&mut library)?;
        assert_eq!(library.matches.len(), 1);
        assert_eq!(library.matches[0].end, 0x501010);
        assert!(library.globals.is_empty());
        assert_eq!(library.resourcestrings[0].reference_cells[0].0, 0x502010);
        assert_eq!(library.address("System", "A", None), Some(0x501000));
        assert!(library.input_sha256.is_none());
        assert!(bindings.resolve(0x401099, false).is_err());
        assert!(bindings.resolve(0x401000, true).is_err());
        assert!(
            bindings
                .validate_inputs(Some("target"), Some("baseline"))
                .is_ok()
        );
        assert!(
            bindings
                .validate_inputs(Some("wrong"), Some("baseline"))
                .is_err()
        );
        assert!(
            bindings
                .validate_inputs(Some("target"), Some("wrong"))
                .is_err()
        );
        Ok(())
    }

    #[test]
    fn native_only_library_rows_are_not_baseline_remapped() -> Result<()> {
        let row = json!({"unit":"StrUtils","symbol":"StrUtils.MidStr",
            "address":"0x0042A680","end":"0x0042A6A2"});
        let mut bindings = TargetBindings {
            path: "bindings.json".into(),
            sha256: Some(["baseline".into(), "a".repeat(64)]),
            addresses: BTreeMap::new(),
            ends: BTreeMap::new(),
            owners: BTreeMap::new(),
            symbols: BTreeMap::new(),
            aliases: BTreeMap::new(),
            library_matches: vec![serde_json::from_value(row)?],
            unresolved: BTreeSet::new(),
        };
        let mut library = Library::default();
        bindings.library(&mut library)?;
        assert_eq!(library.address("StrUtils", "MidStr", None), Some(0x42a680));
        assert_eq!(library.matches[0].symbol, "StrUtils.MidStr");
        assert!(bindings.validate_inputs(None, None).is_err());
        assert!(bindings.library(&mut library).is_err());
        assert!(
            target_library_row(&serde_json::from_value(
                json!({"unit":"X","symbol":"X.F","address":"0x10","end":"0x10"})
            )?)
            .is_err()
        );
        Ok(())
    }
}
