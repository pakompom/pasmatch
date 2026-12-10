//! Comparison of a single immutable project build.
use crate::{
    compiler::build,
    compiler::staging::Bindings,
    compiler::worker::Toolchain,
    matching::symbols::{Symbols, key, unit},
    matching::unit_entries::{self, Entry},
    matching::{self, Comparison, ExactBody, imports, report, stock},
    native::dccmap::{MapFile, SourceLines, Symbol},
    native::image::Image,
    native::x86::Decoder,
    project::Project,
};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    time::Instant,
};
#[derive(Clone)]
pub struct Selection {
    pub address: u32,
    pub name: String,
    /// DCC32 omits the enclosing routine from nested symbols in its map.
    pub linked_name: String,
    pub unit: String,
    pub source: PathBuf,
    pub program: bool,
    pub entry: Option<Entry>,
    pub(super) interface: Option<stock::interfaces::SourceSlot>,
}
impl From<Entry> for Selection {
    fn from(entry: Entry) -> Self {
        let name = entry.name();
        Self {
            address: entry.address,
            name: name.clone(),
            linked_name: name,
            unit: entry.unit.clone(),
            source: entry.source.clone(),
            program: false,
            entry: Some(entry),
            interface: None,
        }
    }
}

pub fn select(project: &Project, selectors: &[String]) -> Result<Vec<Selection>> {
    let mut available = Vec::new();
    for body in project.bodies()?.into_iter().filter(|b| b.recovered) {
        let declaration = project.routine(&format!("{:x}", body.address))?;
        let source = project
            .root
            .join(declaration.source.rsplit_once(':').unwrap().0);
        available.push(Selection {
            address: body.address,
            linked_name: if declaration.data.owner.is_none()
                && declaration.data.pascal_name.is_some()
            {
                declaration.pascal_routine_name()
            } else {
                declaration.data.local_name.as_deref().unwrap_or(&body.name)
            }
            .to_owned(),
            name: body.name,
            unit: unit(&declaration.source),
            source,
            program: body.program,
            entry: None,
            interface: None,
        });
    }
    let declared: BTreeSet<_> = available.iter().map(|body| body.address).collect();
    available.extend(
        stock::interfaces::source_selections(project)?
            .into_iter()
            .filter(|body| !declared.contains(&body.address)),
    );
    if selectors.is_empty() {
        return Ok(available);
    }
    let entries = unit_entries::entries(project)?
        .into_iter()
        .map(|e| (e.name().to_lowercase(), e))
        .collect::<BTreeMap<_, _>>();
    let mut selected = indexmap::IndexMap::new();
    for selector in selectors {
        let path = Path::new(selector);
        let candidates = if path.exists() {
            let path = path.canonicalize()?;
            let directory = path.is_dir();
            available
                .iter()
                .filter(|b| {
                    let mut owners = vec![b.source.clone()];
                    if b.program {
                        owners.push(project.program_path().unwrap());
                    }
                    owners
                        .iter()
                        .any(|p| *p == path || directory && p.starts_with(&path))
                })
                .cloned()
                .collect::<Vec<_>>()
        } else if let Some(entry) = entries.get(&selector.to_lowercase()) {
            vec![Selection::from(entry.clone())]
        } else if let Some(body) = available.iter().find(|body| {
            body.interface.is_some()
                && (body.name.eq_ignore_ascii_case(selector)
                    || Some(body.address)
                        == u32::from_str_radix(
                            selector.trim_start_matches("0x").trim_start_matches('$'),
                            16,
                        )
                        .ok())
        }) {
            vec![body.clone()]
        } else {
            let declaration = project.routine(selector)?;
            available
                .iter()
                .filter(|b| declaration.meta.addr == Some(b.address))
                .cloned()
                .collect()
        };
        ensure!(
            !candidates.is_empty(),
            "No recovered source bodies for {selector}"
        );
        for body in candidates {
            selected.insert(body.address, body);
        }
    }
    Ok(selected.into_values().collect())
}
pub struct SessionResult {
    pub rows: Vec<(String, u32, Comparison)>,
    pub linked: BTreeMap<u32, u32>,
    pub symbol_seconds: f64,
    pub compare_seconds: f64,
    /// Complete decoded evidence for diagnostic callers; no assembly-text parsing.
    pub evidence: BTreeMap<u32, (matching::Function, matching::Function)>,
    pub(super) unavailable: BTreeMap<u32, String>,
    pub(super) raising_stubs: BTreeMap<u32, u32>,
    pub(super) abstract_slots: Vec<super::substitutes::AbstractSlot>,
    pub(super) image: Option<(PathBuf, String)>,
}
pub fn compare(
    project: &mut Project,
    build: &build::ProjectBuild,
    index: &crate::native::index::NativeIndex,
    selected: &[Selection],
    reports: Option<&Path>,
    details: bool,
) -> Result<SessionResult> {
    compare_with_stock(project, build, index, selected, reports, details, None)
}

fn source_line_candidate(
    linked: &[&Symbol],
    lines: &BTreeMap<u32, BTreeSet<usize>>,
    body: &std::ops::Range<usize>,
) -> Option<u32> {
    let mut candidates = linked
        .iter()
        .map(|s| s.address)
        .filter(|address| {
            lines.get(address).is_some_and(|records| {
                !records.is_empty() && records.iter().all(|line| body.contains(line))
            })
        })
        .collect::<BTreeSet<_>>()
        .into_iter();
    let first = candidates.next()?;
    candidates.next().is_none().then_some(first)
}

fn bind_source_routines(
    project: &Project,
    native: &Image,
    rebuilt: &Image,
    routines: &BTreeMap<(String, String), Vec<&Symbol>>,
    symbols: &mut Symbols<'_>,
    bindings: &Bindings,
    lines: &SourceLines,
) -> Result<BTreeMap<u32, Option<u32>>> {
    let group_key = |d: &crate::pascal::model::Decl| {
        let name = d.pascal_routine_name();
        let symbol = d
            .data
            .owner
            .as_deref()
            .map_or_else(|| key(name), |class| key(&format!("{class}.{name}")));
        (unit(&d.source).to_lowercase(), symbol)
    };
    let groups = project
        .compiler
        .decls
        .iter()
        .filter(|d| d.data.pascal_name.is_some())
        .map(group_key)
        .collect::<BTreeSet<_>>();
    if groups.is_empty() && bindings.nested_lines.is_empty() {
        return Ok(BTreeMap::new());
    }
    let native_classes = native.classes();
    let rebuilt_classes = rebuilt.classes();
    let mut addresses = BTreeMap::new();
    for d in &project.compiler.decls {
        let Some(address) = d.meta.addr.map(u64::from) else {
            continue;
        };
        let address = u32::try_from(address)?;
        let mut group = group_key(d);
        let nested = bindings
            .nested_lines
            .get(&group.0)
            .and_then(|m| m.get(&address));
        if let Some(local) = d.data.local_name.as_deref().filter(|_| nested.is_some()) {
            group.1 = key(local);
        } else if !d.is_overload() || !groups.contains(&group) {
            continue;
        }
        addresses.insert(address, None);
        let Some(linked) = routines.get(&group) else {
            continue;
        };
        let Some(slot) = d.virtual_overload_slot() else {
            let source = match nested {
                Some(range) => range.as_ref(),
                None => bindings
                    .method_lines
                    .get(&group.0)
                    .and_then(|m| m.get(&address)),
            };
            if let Some(source) = source
                && let Some(unit_lines) = lines.get(&group.0)
                && let Some(candidate) = source_line_candidate(linked, unit_lines, source)
            {
                symbols.bind(candidate, address, None)?;
                addresses.insert(address, Some(candidate));
            }
            continue;
        };
        let Some(class) = d.data.owner.as_deref() else {
            continue;
        };
        let originals = native_classes
            .values()
            .filter(|c| c.name.eq_ignore_ascii_case(class))
            .filter(|c| c.vmt.checked_add(slot).and_then(|cell| native.u32(cell)) == Some(address))
            .collect::<Vec<_>>();
        let [original] = originals.as_slice() else {
            continue;
        };
        let candidates = rebuilt_classes
            .values()
            .filter(|c| c.name.eq_ignore_ascii_case(class) && c.size == original.size)
            .filter_map(|c| c.vmt.checked_add(slot).and_then(|cell| rebuilt.u32(cell)))
            .filter(|address| linked.iter().any(|entry| entry.address == *address))
            .collect::<Vec<_>>();
        if let [candidate] = candidates.as_slice() {
            symbols.bind(*candidate, address, None)?;
            addresses.insert(address, Some(*candidate));
        }
    }
    Ok(addresses)
}

fn source_line_entries_are_code(source: &str) -> bool {
    use crate::pascal::lexer::{Kind, scan};
    scan(source, "source line evidence").is_ok_and(|tokens| {
        tokens.iter().all(|token| {
            !(matches!(token.kind, Kind::Keyword | Kind::Identifier)
                && token.value.eq_ignore_ascii_case("asm")
                || token.kind == Kind::Directive
                    && token
                        .value
                        .trim_start_matches('$')
                        .split_whitespace()
                        .next()
                        .is_some_and(|name| {
                            name.eq_ignore_ascii_case("i") || name.eq_ignore_ascii_case("include")
                        }))
        })
    })
}

fn compare_with_stock(
    project: &mut Project,
    build: &build::ProjectBuild,
    index: &crate::native::index::NativeIndex,
    selected: &[Selection],
    reports: Option<&Path>,
    details: bool,
    stock: Option<&stock::linked::Proofs>,
) -> Result<SessionResult> {
    let start = Instant::now();
    let native = Image::open(&project.path("binary")?)?;
    let rebuilt = Image::parse(build.compilation.image_data.clone())?;
    let (map, lines) = MapFile::parse_image_with_source_lines(
        &build.compilation.map_data,
        &build.compilation.image_data,
        &build
            .bindings
            .method_lines
            .keys()
            .chain(build.bindings.nested_lines.keys())
            .map(String::as_str)
            .collect(),
    )?;
    let linked = &map.symbols;
    let bindings = &build.bindings;
    let decoder = Decoder::new()?;
    let mut symbols = Symbols::new(project, &native, &rebuilt, linked, &decoder, &index.ranges)?;
    let single_image = build::matches_linked_image(project);
    if single_image {
        symbols.states[1].raising_stubs =
            super::substitutes::raising_stubs(&rebuilt, &map, &bindings.unimplemented, &decoder)?;
    }
    symbols.evidence.trailing_literals =
        super::literals::trailing_literals(&project.root, &native, &index.ranges)?;
    let ownership_path = project.root.join("reference/unit_ownership.json");
    if ownership_path.is_file() {
        let ownership = serde_json::from_slice(&fs::read(ownership_path)?)?;
        symbols.bind_owned_class_cells(&map, &ownership)?;
    }
    let names = linked
        .iter()
        .map(|s| (s.name.as_str(), s.address))
        .collect::<BTreeMap<_, _>>();
    for (name, &width) in &bindings.constants {
        let found = linked
            .iter()
            .filter(|s| s.section != 1 && s.name == *name)
            .collect::<Vec<_>>();
        ensure!(
            single_image || !found.is_empty(),
            "Missing linked constant {name}"
        );
        for symbol in found {
            symbols.states[1]
                .constants
                .insert(symbol.address, width as usize);
        }
    }
    for (name, &address) in &bindings.indirect {
        if single_image && !names.contains_key(name.as_str()) {
            continue;
        }
        symbols.bind_indirect(
            name,
            *names
                .get(name.as_str())
                .with_context(|| format!("Missing separately linked variable {name}"))?,
            address,
        )?;
    }
    symbols.resolve_overloads(linked, &decoder)?;
    if let Some(stock) = stock {
        let unique = stock::linked::unique_stock_symbols(&project.library);
        stock.install(
            &mut symbols,
            &map,
            &unique,
            &stock::linked::evidence_key(project, index)?,
        );
    }
    let ranges = &index.ranges;
    let mut routines: BTreeMap<(String, String), Vec<&Symbol>> = BTreeMap::new();
    let mut code = Vec::new();
    for symbol in linked {
        if symbol.section == 1 {
            if let Some((unit, name)) = symbol.name.split_once('.') {
                routines
                    .entry((unit.to_lowercase(), key(name)))
                    .or_default()
                    .push(symbol);
            }
            code.push(symbol.address);
        }
    }
    code.sort_unstable();
    code.dedup();
    let source_routines = bind_source_routines(
        project,
        &native,
        &rebuilt,
        &routines,
        &mut symbols,
        bindings,
        &lines,
    )?;
    let mut candidates = Vec::new();
    let mut unavailable = BTreeMap::new();
    let mut interface_bounds = BTreeMap::new();
    let pairs = if selected.iter().any(|s| {
        s.entry
            .as_ref()
            .is_some_and(|e| e.section == "initialization")
    }) {
        unit_entries::startup_pairs(&rebuilt, linked, &decoder)?
    } else {
        Vec::new()
    };
    for body in selected {
        let owner = body.unit.clone();
        let found = if let Some(slot) = &body.interface {
            slot.linked(&symbols, &map, &owner)
                .map(|(address, bound, vmt)| {
                    interface_bounds.insert(body.address, (bound, vmt));
                    address
                })
                .into_iter()
                .collect::<Vec<_>>()
        } else if let Some(entry) = &body.entry {
            unit_entries::candidates(entry, linked, &pairs)
        } else if body.program {
            ensure!(
                !native.dll && !rebuilt.dll,
                "Program body requires native and rebuilt executable images"
            );
            // The annotated Delphi main can sit behind a distribution loader
            // (SR1's .bind entry). Compare its complete indexed body against
            // the rebuilt PE entry, including InitExe and Halt0 as usual.
            vec![rebuilt.entry]
        } else if let Some(&address) = source_routines.get(&body.address) {
            address.into_iter().collect()
        } else {
            routines
                .get(&(owner.to_lowercase(), key(&body.linked_name)))
                .into_iter()
                .flatten()
                .map(|s| s.address)
                .collect()
        };
        let [address] = found.as_slice() else {
            let message = format!("{}: {} linked candidates", body.name, found.len());
            ensure!(single_image, "{message}");
            unavailable.insert(body.address, message);
            continue;
        };
        let address = *address;
        if let Some(entry) = &body.entry {
            symbols.bind(address, body.address, Some(&body.name))?;
            if let (Some(old), Some(new)) = (
                unit_entries::reference_counter(&native, body.address, &entry.section, &decoder)?,
                unit_entries::reference_counter(&rebuilt, address, &entry.section, &decoder)?,
            ) {
                symbols.bind(
                    new,
                    old,
                    Some(&format!("{}.UnitReferenceCount", entry.unit)),
                )?;
            }
            unit_entries::bind_initializers(entry, address, &mut symbols, &decoder)?;
        } else {
            symbols.bind(address, body.address, None)?;
            if body.program {
                let native_symbols = linked
                    .iter()
                    .filter_map(|symbol| {
                        symbols.linked.get(&symbol.address).map(|&target| Symbol {
                            address: target,
                            name: symbol.name.clone(),
                            section: symbol.section,
                        })
                    })
                    .collect::<Vec<_>>();
                let original = unit_entries::startup_table_at(
                    &native,
                    body.address,
                    &native_symbols,
                    &decoder,
                )?;
                let compiled = unit_entries::startup_table(&rebuilt, linked, &decoder)?;
                // This binds the role of the compiler-generated table argument.
                // Unit order, counts and contents remain separate layout checks.
                symbols.bind(
                    compiled.address,
                    original.address,
                    Some("Program.UnitStartupInfo"),
                )?;
            }
        }
        candidates.push((body, owner, address));
    }
    if selected.iter().any(|body| body.entry.is_some()) {
        stock::bind_source_unit_counters(project, &mut symbols, &map, &decoder)?;
    }
    symbols.refresh();
    let abstract_slots = if single_image {
        super::substitutes::abstract_slots(&symbols, &map, &index.snapshot)
    } else {
        Vec::new()
    };
    let substituted: BTreeSet<_> = symbols.states[1]
        .raising_stubs
        .values()
        .copied()
        .chain(abstract_slots.iter().map(|s| s.native_method))
        .collect();
    let symbol_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let mut rows = Vec::new();
    let mut evidence = BTreeMap::new();
    // Compiler line records are code-entry witnesses only for maintained Pascal
    // bodies without assembly or source includes that could inject inline data.
    let pascal_bodies = project
        .bodies()?
        .into_iter()
        .filter_map(|body| source_line_entries_are_code(&body.text).then_some(body.address))
        .collect::<BTreeSet<_>>();
    for (body, owner, address) in candidates {
        let owned = if let Some(routine) = ranges.get(&body.address) {
            routine.spans()
        } else {
            ensure!(
                body.entry.is_some(),
                "No native range for {:#x}; refresh pasmatch index",
                body.address
            );
            unit_entries::unindexed_chunks(&native, body.address, &decoder)?
        }
        .into_iter()
        .filter(|(a, _)| {
            let name = symbols
                .identity(0, *a, 0, false, 0)
                .and_then(|id| id.symbol_name().map(str::to_lowercase))
                .unwrap_or_default();
            !["handleonexception", "handlefinally", "handleanyexception"]
                .iter()
                .any(|s| name.contains(s))
        })
        .collect::<Vec<_>>();
        let following = code
            .get(code.partition_point(|a| *a <= address))
            .copied()
            .unwrap_or(rebuilt.section_end(address)?);
        let following = if let (Some(slot), Some(&(bound, vmt))) =
            (&body.interface, interface_bounds.get(&body.address))
        {
            if let [(start, end)] = owned.as_slice() {
                slot.bind_virtual_exit(&mut symbols, *start, address, *end, vmt);
            }
            following.min(bound)
        } else {
            following
        };
        if pascal_bodies.contains(&body.address)
            && let Some(source) = bindings
                .method_lines
                .get(&owner.to_lowercase())
                .and_then(|routines| routines.get(&body.address))
            && let Some(entries) = lines.get(&owner.to_lowercase())
        {
            let entries = entries
                .range(address..following)
                .filter_map(|(&entry, records)| {
                    (!records.is_empty() && records.iter().all(|line| source.contains(line)))
                        .then_some(entry)
                })
                .collect();
            symbols.evidence.code_entries[1].insert(address, entries);
        }
        let mut original =
            matching::function(0, body.address, &owned, &symbols, &decoder, details)?;
        let mut binding_issues = project
            .target_bindings
            .as_ref()
            .map(|bindings| bindings.routine_issues(body.address))
            .unwrap_or_default();
        if substituted.contains(&body.address) {
            binding_issues
                .push("The linked image substitutes an exception for this native method".into());
        }
        original.issues.extend(binding_issues.clone());
        let fast = if details || !binding_issues.is_empty() {
            None
        } else {
            ExactBody::from_function(&original)
                .and_then(|b| b.compare(&body.name, body.address, address, following, &symbols))
        };
        let result = if let Some(result) = fast {
            result
        } else {
            if !details {
                original = matching::function(0, body.address, &owned, &symbols, &decoder, true)?;
                original.issues.extend(binding_issues.clone());
            }
            let mut recovered = matching::function(
                1,
                address,
                &[(address, following)],
                &symbols,
                &decoder,
                true,
            )?;
            if binding_issues.is_empty()
                && (!original.issues.is_empty() || !recovered.issues.is_empty())
                && let &[(start, end)] = owned.as_slice()
                && start == body.address
                && let Some((left, right)) = super::paired::functions(
                    &symbols,
                    &decoder,
                    (start, end),
                    (address, following),
                    true,
                )
            {
                original = left;
                recovered = right;
            }
            let result = matching::compare(&body.name, &original, &recovered);
            if let Some(reports) = reports {
                matching::save_report(
                    &reports.join(&owner).join(format!("{:08X}", body.address)),
                    &result,
                    &original,
                    &recovered,
                )?;
            } else if details {
                evidence.insert(body.address, (original, recovered));
            }
            result
        };
        rows.push((owner, body.address, result));
    }
    Ok(SessionResult {
        rows,
        linked: symbols.linked,
        symbol_seconds,
        compare_seconds: start.elapsed().as_secs_f64(),
        evidence,
        unavailable,
        raising_stubs: std::mem::take(&mut symbols.states[1].raising_stubs),
        abstract_slots,
        image: single_image.then(|| {
            let path = &build.compilation.executable;
            (
                path.strip_prefix(&project.root).unwrap_or(path).to_owned(),
                rebuilt.file_sha256(),
            )
        }),
    })
}
pub fn command(
    root: &Path,
    worker: Option<&str>,
    selectors: &[String],
    details: bool,
    verbose: bool,
    refresh_stock: bool,
) -> Result<i32> {
    run(
        Project::open(root)?,
        worker,
        selectors,
        details,
        verbose,
        refresh_stock,
    )
}

pub fn full_report_enabled(project: &Project) -> Result<bool> {
    Ok(project.settings.analysis.match_stock_library
        || project.settings.analysis.match_import_thunks)
}

/// Reporting an existing full match needs neither a parsed Pascal project nor a compiler.
pub fn saved_report(root: &Path, output: Option<&Path>) -> Result<bool> {
    let config = crate::project::config::ProjectConfig::read(root)?;
    let match_stock = config.analysis.match_stock_library;
    let match_imports = config.analysis.match_import_thunks;
    if !match_stock && !match_imports {
        return Ok(false);
    }
    let tc = Toolchain::load(root, None)?;
    let path = tc.cache.join("report.json");
    let Ok(bytes) = fs::read(&path) else {
        return Ok(false);
    };
    let Ok(data) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        return Ok(false);
    };
    if data["target"] != serde_json::to_value(config.target)?
        || data["comparison_image"]["file"].is_string() != config.analysis.match_linked_image
        || !data["stock_bodies"].is_array()
        || data["stock_key"]
            .as_str()
            .is_some_and(|key| !key.is_empty())
            != match_stock
        || data["import_bodies"].is_array() != match_imports
    {
        return Ok(false);
    }
    let mut units: Vec<report::Group> = serde_json::from_value(data["units"].clone())?;
    let untouched: report::Group = serde_json::from_value(data["untouched"].clone())?;
    if untouched.native_bytes > 0 {
        units.push(untouched);
    }
    let mut categories: Vec<report::Group> = serde_json::from_value(data["categories"].clone())?;
    categories.push(serde_json::from_value(data["total"].clone())?);
    let out = output.map(|p| root.join(p)).unwrap_or_else(|| path.clone());
    if out != path {
        crate::util::write_changed(&out, &bytes)?;
    }
    println!(
        "Last completed full match. Run pasmatch match --all to update.\n{}{}\n\n{}\nProgress report: {}",
        report::image_summary(&data["comparison_image"]),
        report::table(&units),
        report::table(&categories),
        out.display()
    );
    Ok(true)
}

pub fn progress(project: Project, output: Option<&Path>) -> Result<i32> {
    let tc = Toolchain::load(&project.root, None)?;
    tc.start()?;
    let status = run(project, None, &[], false, false, false)?;
    if status == 0
        && let Some(output) = output
    {
        let path = tc.cache.join("report.json");
        let output = tc.root.join(output);
        if output != path {
            crate::util::write_changed(&output, &fs::read(path)?)?;
        }
    }
    Ok(status)
}

struct FullReport {
    inventory: Value,
    path: PathBuf,
    stock_key: String,
    stock: Option<stock::StockMatches>,
    imports: Option<Vec<imports::ImportBody>>,
}

impl FullReport {
    fn prepare(
        project: &mut Project,
        tc: &Toolchain,
        index: &crate::native::index::NativeIndex,
        build: &build::ProjectBuild,
        selected: &[Selection],
        refresh_stock: bool,
    ) -> Result<Option<Self>> {
        let match_stock = project.settings.analysis.match_stock_library;
        let match_imports = project.settings.analysis.match_import_thunks;
        if !match_stock && !match_imports {
            return Ok(None);
        }
        let built = &build.compilation;
        let single_image = build::matches_linked_image(project);
        let inventory = report::inventory(project, &index.snapshot)?;
        let native = Image::open(&project.path("binary")?)?;
        let retained = selected.iter().map(|routine| routine.address).collect();
        let import_candidates = match_imports
            .then(|| {
                imports::Candidates::new(&inventory, &native, &retained)?.with_call_sites(
                    &inventory,
                    &native,
                    &project.library,
                )
            })
            .transpose()?;
        let imports = import_candidates
            .as_ref()
            .map(|candidates| candidates.compare_build(built, tc))
            .transpose()?;
        let path = tc.cache.join("report.json");
        let (stock, stock_key) = if match_stock {
            let mut key = stock::baseline_key(project, tc, &inventory, &retained)?;
            if single_image {
                use sha2::{Digest, Sha256};
                key = format!(
                    "linked-v1-{key}-{:x}-{:x}",
                    Sha256::digest(&built.image_data),
                    Sha256::digest(built.map_data.as_bytes())
                );
            }
            let mut previous = (!refresh_stock)
                .then(|| fs::read(&path).ok())
                .flatten()
                .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok())
                .filter(|data| data["stock_key"].as_str() == Some(&key))
                .and_then(|mut data| {
                    Some(stock::StockMatches {
                        bodies: serde_json::from_value(data["stock_bodies"].take()).ok()?,
                        imports: if match_imports {
                            serde_json::from_value(data["stock_import_bodies"].take()).ok()?
                        } else {
                            Vec::new()
                        },
                        source: serde_json::from_value(data["stock_source_bindings"].take())
                            .unwrap_or_default(),
                    })
                });
            if previous.is_some() {
                println!("Using the last verified stock library matches.");
            }
            let evidence_key = stock::linked::evidence_key(project, index)?;
            let current = previous.as_ref().is_some_and(|stock| {
                stock
                    .source
                    .is_current(&native.file_sha256(), &built.image_data, &evidence_key)
            });
            if !current {
                let start = Instant::now();
                let fresh = stock::compare(
                    project,
                    tc,
                    index,
                    &inventory,
                    built,
                    &retained,
                    stock::ReferenceOptions {
                        import_candidates: import_candidates
                            .as_ref()
                            .filter(|_| previous.is_none()),
                        include_donors: previous.is_none() && !single_image,
                        unimplemented: &build.bindings.unimplemented,
                        selected: None,
                    },
                )?;
                let action = if let Some(cached) = &mut previous {
                    cached.source = fresh.source;
                    "Current-image stock symbol verification"
                } else {
                    previous = Some(fresh);
                    "Stock library comparison"
                };
                println!("{action} {:.2}s.", start.elapsed().as_secs_f64());
            }
            (previous, key)
        } else {
            (None, String::new())
        };
        Ok(Some(Self {
            inventory,
            path,
            stock_key,
            stock,
            imports,
        }))
    }

    fn verified(&self) -> report::Verified<'_> {
        report::Verified {
            stock: self.stock.as_ref().map(|stock| stock.bodies.as_slice()),
            imports: self.imports.as_deref(),
            stock_imports: self
                .stock
                .as_ref()
                .map_or(&[], |stock| stock.imports.as_slice()),
            stock_source: self.stock.as_ref().map(|stock| &stock.source),
        }
    }
}

fn select_for_match(
    project: &Project,
    selectors: &[String],
) -> Result<(Vec<Selection>, BTreeMap<u32, String>)> {
    let mut source_selectors = selectors.to_vec();
    let mut library_selectors = BTreeMap::new();
    if !selectors.is_empty()
        && build::matches_linked_image(project)
        && project.settings.analysis.match_stock_library
    {
        let recovered: BTreeSet<_> = project
            .bodies()?
            .into_iter()
            .filter(|body| body.recovered)
            .map(|body| body.address)
            .collect();
        source_selectors.clear();
        for selector in selectors {
            let address = u32::from_str_radix(
                selector.trim_start_matches("0x").trim_start_matches('$'),
                16,
            )
            .ok();
            let mut found = BTreeMap::new();
            for row in project.library.routines(true) {
                let symbol = row.symbol.as_str();
                let same_name = symbol.eq_ignore_ascii_case(selector)
                    || symbol
                        .split_once('.')
                        .is_some_and(|(_, method)| method.eq_ignore_ascii_case(selector));
                if !same_name && address.is_none() {
                    continue;
                }
                let native = row.address;
                if (same_name || address == Some(native)) && !recovered.contains(&native) {
                    found.insert(native, symbol.to_owned());
                }
            }
            if found.is_empty() {
                source_selectors.push(selector.clone());
            } else {
                ensure!(
                    found.len() == 1,
                    "Multiple library routines match {selector}. Select a native address: {}",
                    found
                        .keys()
                        .map(|ea| format!("{ea:#x}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                library_selectors.extend(found);
            }
        }
    }
    let selected = if !selectors.is_empty() && source_selectors.is_empty() {
        vec![]
    } else {
        select(project, &source_selectors)?
    };
    Ok((selected, library_selectors))
}

fn run(
    mut project: Project,
    worker: Option<&str>,
    selectors: &[String],
    details: bool,
    verbose: bool,
    refresh_stock: bool,
) -> Result<i32> {
    let started = Instant::now();
    let tc = Toolchain::load(&project.root, worker)?;
    let (mut selected, library_selectors) = select_for_match(&project, selectors)?;
    if selectors.is_empty() && project.settings.analysis.match_unit_entries {
        selected.extend(
            unit_entries::entries(&project)?
                .into_iter()
                .map(Selection::from),
        );
    }
    let index = crate::native::index::NativeIndex::read(&project.root, &project.path("cache")?)?;
    let load = started.elapsed().as_secs_f64();
    fs::create_dir_all(&tc.cache)?;
    let lock = fs::File::create(tc.cache.join("match.lock"))?;
    lock.try_lock()
        .context("A match is already running for this worker")?;
    let time = Instant::now();
    let built = build::project(&mut project, &tc)?;
    let build_seconds = time.elapsed().as_secs_f64();
    let built_bytes = &built.compilation;
    if built_bytes.status != 0 {
        println!(
            "{}\nCompilation failed; {}",
            built_bytes.output,
            built_bytes.log.display()
        );
        return Ok(2);
    }
    let mut full = if selectors.is_empty() {
        FullReport::prepare(&mut project, &tc, &index, &built, &selected, refresh_stock)?
    } else {
        None
    };
    let focused_stock = !selectors.is_empty() && project.settings.analysis.match_stock_library;
    let proof_path = tc.cache.join("linked-stock.json");
    let cached_source = if focused_stock && !refresh_stock {
        let native_hash = index.snapshot["sha256"].as_str().unwrap_or_default();
        let evidence_key = stock::linked::evidence_key(&project, &index)?;
        let current = |proof: &stock::linked::Proofs| {
            proof.is_current(native_hash, &built_bytes.image_data, &evidence_key)
        };
        fs::read(&proof_path)
            .ok()
            .and_then(|bytes| serde_json::from_slice(&bytes).ok())
            .filter(current)
            .or_else(|| {
                #[derive(serde::Deserialize)]
                struct SavedReport {
                    stock_source_bindings: stock::linked::Proofs,
                }
                let bytes = fs::read(tc.cache.join("report.json")).ok()?;
                let report = serde_json::from_slice::<SavedReport>(&bytes).ok()?;
                Some(report.stock_source_bindings).filter(current)
            })
    } else {
        None
    };
    let reports = tc.cache.join("match");
    let mut results = compare_with_stock(
        &mut project,
        &built,
        &index,
        &selected,
        Some(&reports),
        details,
        full.as_ref()
            .and_then(|report| report.stock.as_ref())
            .map(|stock| &stock.source)
            .or(cached_source.as_ref()),
    )?;
    let substituted: BTreeSet<_> = results
        .raising_stubs
        .values()
        .copied()
        .chain(results.abstract_slots.iter().map(|s| s.native_method))
        .collect();
    if let Some(stock) = full.as_mut().and_then(|f| f.stock.as_mut())
        && results.image.is_some()
    {
        stock.bodies.retain(|b| !substituted.contains(&b.address));
    }
    let requested: BTreeSet<_> = library_selectors
        .keys()
        .copied()
        .filter(|ea| !substituted.contains(ea))
        .collect();
    let unresolved: BTreeSet<_> = results
        .rows
        .iter()
        .filter(|(_, _, r)| focused_stock && cached_source.is_none() && !r.unresolved.is_empty())
        .map(|(_, ea, _)| *ea)
        .collect();
    let mut library_bodies = BTreeMap::new();
    if !requested.is_empty() || !unresolved.is_empty() {
        let time = Instant::now();
        let inventory = report::inventory(&mut project, &index.snapshot)?;
        let mut retained = project
            .bodies()?
            .into_iter()
            .filter(|body| body.recovered)
            .map(|body| body.address)
            .collect::<BTreeSet<_>>();
        if project.settings.analysis.match_unit_entries {
            retained.extend(
                unit_entries::entries(&project)?
                    .into_iter()
                    .map(|entry| entry.address),
            );
        }
        let stock = stock::compare(
            &mut project,
            &tc,
            &index,
            &inventory,
            built_bytes,
            &retained,
            stock::ReferenceOptions {
                import_candidates: None,
                include_donors: false,
                unimplemented: &built.bindings.unimplemented,
                selected: unresolved.is_empty().then_some(&requested),
            },
        )?;

        library_bodies.extend(stock.bodies.into_iter().map(|b| (b.address, b)));
        if !unresolved.is_empty() {
            let proof = stock.source;
            crate::util::write_changed(&proof_path, &serde_json::to_vec(&proof)?)?;
            let retry = selected
                .iter()
                .filter(|body| unresolved.contains(&body.address))
                .cloned()
                .collect::<Vec<_>>();
            let verified = compare_with_stock(
                &mut project,
                &built,
                &index,
                &retry,
                Some(&reports),
                details,
                Some(&proof),
            )?;
            for ((_, _, before), (_, _, after)) in results
                .rows
                .iter_mut()
                .filter(|(_, address, _)| unresolved.contains(address))
                .zip(verified.rows)
            {
                *before = after;
            }
            results.symbol_seconds += verified.symbol_seconds;
            results.compare_seconds += verified.compare_seconds;
            println!(
                "Current-image stock symbol verification {:.2}s.",
                time.elapsed().as_secs_f64()
            );
        }
    }
    for (ea, name) in &library_selectors {
        if substituted.contains(ea) {
            println!("{name} ({ea:#x}): exception-raising substitute in linked image");
        } else if let Some(body) = library_bodies.get(ea) {
            println!(
                "{name} ({ea:#x}): exact, {} bytes at {:#x} in {}",
                body.bytes, body.reference_address, body.reference
            );
        } else {
            println!("{name} ({ea:#x}): no verified exact body in linked image");
        }
    }
    let folders = selectors.iter().any(|s| Path::new(s).is_dir());
    let show_routines = (!selectors.is_empty() && !folders) || verbose || details;
    if show_routines {
        for (address, explanation) in &results.unavailable {
            println!("0x{address:08X}  {explanation}");
        }
    }
    let mut obsolete: Vec<_> = selected
        .iter()
        .filter(|body| results.unavailable.contains_key(&body.address))
        .map(|body| {
            reports
                .join(&body.unit)
                .join(format!("{:08X}", body.address))
        })
        .filter(|path| path.exists())
        .collect();
    for (unit, address, result) in &results.rows {
        let report = reports.join(unit).join(format!("{address:08X}"));
        if details {
            println!("{}", result.render(usize::MAX));
        } else if show_routines {
            println!("{}", crate::matching::report::routine(result));
        }
        if details || show_routines && !result.exact {
            println!("  {}", report.join("report.txt").display());
        }
        if !details && result.exact && report.exists() {
            obsolete.push(report);
        }
    }
    for report in obsolete {
        fs::remove_dir_all(&report)
            .with_context(|| format!("Remove obsolete generated report {}", report.display()))?;
    }
    println!(
        "Build: {}{}",
        built_bytes.executable.display(),
        if built_bytes.reused { " (reused)" } else { "" }
    );
    if selectors.is_empty() {
        let summary = if let Some(full) = &full {
            let verified = full.verified();
            if show_routines {
                for body in verified.stock.unwrap_or_default() {
                    println!(
                        "{:52} 100.00%  exact ({} stock bytes from {} / {})",
                        body.name, body.bytes, body.worker, body.reference
                    );
                }
                for body in verified.all_imports() {
                    println!(
                        "{:52} 100.00%  exact ({} import bytes from {} / {})",
                        matching::symbols::imported(&body.import),
                        body.bytes,
                        body.worker,
                        body.reference
                    );
                }
            }
            println!("Progress report: {}", full.path.display());
            report::render_overall(
                &project,
                &results,
                &full.inventory,
                verified,
                Some((&full.path, &full.stock_key)),
            )?
        } else {
            report::overall(&mut project, &results, &index.snapshot)
        };
        println!("{summary}");
    } else if folders {
        println!("{}", crate::matching::report::source_summary(&results.rows));
    }
    if !show_routines {
        let text = crate::matching::report::mismatches(&results.rows, &reports);
        if !text.is_empty() {
            println!("{text}");
        }
    }
    if !selected.is_empty() {
        println!("{}", crate::matching::report::source_bodies(&results));
    }
    println!(
        "Load {load:.2}s; build {build_seconds:.2}s (compiler {:.2}s); symbols {:.2}s; compare {:.2}s; total {:.2}s.",
        built_bytes.seconds,
        results.symbol_seconds,
        results.compare_seconds,
        started.elapsed().as_secs_f64()
    );
    Ok(0)
}

#[cfg(test)]
mod source_overload_tests {
    use super::*;

    #[test]
    fn constructor_overloads_bind_only_to_their_staged_source_lines() -> Result<()> {
        use crate::pascal::{parser::Parser, types::Compiler};

        let source = "unit X; interface type TX = class // @size 4\n\
            constructor Create(Value: Integer); overload; // @addr $1010 @identity CreateWithValue\n\
            constructor Create; overload; // @addr $1020\n\
            end; implementation end.";
        let declarations = Parser::new(source, "X.pas", true, None)?
            .document(false)?
            .children
            .into_iter()
            .filter_map(|node| node.declaration)
            .collect();
        let project = Project {
            root: Default::default(),
            settings: Default::default(),
            documents: Vec::new(),
            program: None,
            library: Default::default(),
            target_bindings: None,
            compiler: Compiler::new(declarations)?,
            routines_by_address: Default::default(),
            routines_by_name: Default::default(),
        };
        let native = Image::fixture(0x1000, vec![0xc3; 64], vec![]);
        let rebuilt = Image::fixture(0x2000, vec![0xc3; 64], vec![]);
        let linked = [0x2010, 0x2020].map(|address| Symbol {
            address,
            section: 1,
            name: "X.TX.Create".into(),
        });
        let routines =
            BTreeMap::from([(("x".into(), "tx_create".into()), linked.iter().collect())]);
        let bindings = Bindings {
            method_lines: BTreeMap::from([(
                "x".into(),
                BTreeMap::from([(0x1010, 10..20), (0x1020, 20..30)]),
            )]),
            ..Default::default()
        };
        for consistent in [true, false] {
            let lines = BTreeMap::from([(
                "x".into(),
                BTreeMap::from([
                    (0x2010, BTreeSet::from([12])),
                    (
                        0x2020,
                        if consistent {
                            BTreeSet::from([22])
                        } else {
                            BTreeSet::from([22, 40])
                        },
                    ),
                ]),
            )]);
            let mut symbols = Symbols::fixture(&native, &rebuilt);
            let addresses = bind_source_routines(
                &project,
                &native,
                &rebuilt,
                &routines,
                &mut symbols,
                &bindings,
                &lines,
            )?;
            assert_eq!(addresses[&0x1010], Some(0x2010));
            assert_eq!(addresses[&0x1020], consistent.then_some(0x2020));
            assert_eq!(symbols.linked.get(&0x2010), Some(&0x1010));
            assert_eq!(symbols.linked.get(&0x2020), consistent.then_some(&0x1020));
        }
        Ok(())
    }

    #[test]
    fn matching_requires_one_distinct_entry_with_consistent_source_lines() {
        let a = Symbol {
            address: 0x1000,
            section: 1,
            name: "X.T.Read".into(),
        };
        let b = Symbol {
            address: 0x1010,
            ..a.clone()
        };
        let linked = [&a, &b];
        let mut lines = BTreeMap::from([
            (a.address, BTreeSet::from([30])),
            (b.address, BTreeSet::from([20])),
        ]);
        assert_eq!(
            source_line_candidate(&linked, &lines, &(18..23)),
            Some(b.address)
        );
        lines.get_mut(&a.address).unwrap().insert(20);
        assert_eq!(source_line_candidate(&linked, &lines, &(28..33)), None);
        lines.insert(a.address, BTreeSet::from([21]));
        assert_eq!(source_line_candidate(&linked, &lines, &(18..23)), None);
        assert_eq!(
            source_line_candidate(&linked, &BTreeMap::new(), &(18..23)),
            None
        );
    }
}

#[cfg(test)]
mod code_entry_tests {
    #[test]
    fn compiler_line_witnesses_reject_assembly_and_source_includes() {
        for source in [
            "asm db $e8 end",
            "begin {$I\tinline.inc} end",
            "begin {$INCLUDE\ninline.inc} end",
        ] {
            assert!(!super::source_line_entries_are_code(source));
        }
        assert!(super::source_line_entries_are_code(
            "begin Writeln('asm'); { asm } {$I-} end"
        ));
    }
}
