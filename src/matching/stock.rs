//! Verify linked stock DCU bodies against complete native function extents.
use super::{Function, function, imports, read_int, symbols::Symbols};
use crate::{
    compiler::{build, worker::Toolchain},
    inspect::coverage::n,
    native::{
        dccmap::{MapFile, Symbol},
        flow::CaseLayout,
        image::Image,
        index::NativeIndex,
        intervals,
        x86::Decoder,
    },
    project::Project,
    util::{array, string},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

mod blocks;
mod dispatch;
mod indexed;
pub(super) mod interfaces;
mod lifecycle;
pub(super) mod linked;
mod literals;
mod overloads;

pub(super) fn bind_source_unit_counters(
    project: &Project,
    symbols: &mut Symbols<'_>,
    map: &MapFile,
    decoder: &Decoder,
) -> Result<()> {
    let path = project.root.join("reference/unit_ownership.json");
    if !path.is_file() || project.library.input_sha256.is_none() {
        return Ok(());
    }
    let ownership: Value = serde_json::from_slice(&fs::read(path)?)?;
    let native = symbols.images[0];
    let digest = native.file_sha256();
    if !project
        .library
        .input_sha256
        .as_deref()
        .is_some_and(|sha| sha.eq_ignore_ascii_case(&digest))
        || !string(&ownership, "input_sha256").eq_ignore_ascii_case(&digest)
    {
        return Ok(());
    }
    let pairs = lifecycle::native_units(native, decoder, &project.library, &ownership["startup"]);
    lifecycle::bind(symbols, map, decoder, &pairs, false)
}

#[derive(Debug, Deserialize, Serialize)]
pub(super) struct StockBody {
    pub address: u32,
    pub name: String,
    pub bytes: usize,
    pub reference: String,
    pub worker: String,
    pub reference_address: u32,
    #[serde(skip)]
    physical_end: u32,
}

pub(super) struct StockMatches {
    pub bodies: Vec<StockBody>,
    pub imports: Vec<imports::ImportBody>,
    pub source: linked::Proofs,
}

pub(super) struct ReferenceOptions<'a> {
    pub import_candidates: Option<&'a imports::Candidates>,
    pub include_donors: bool,
    pub unimplemented: &'a BTreeMap<u32, String>,
    pub selected: Option<&'a BTreeSet<u32>>,
}

struct VerifiedBody {
    address: u32,
    end: u32,
    name: String,
    bytes: usize,
    reference: u32,
    third_party: bool,
}

struct Candidate {
    unit: String,
    third_party: bool,
    name: String,
    extent: Extent,
}

use crate::project::config::ReferenceInput;

fn from_library(
    unit: &str,
    third_party: bool,
    installed: &BTreeSet<String>,
    local: &BTreeSet<String>,
    upstream: &BTreeSet<String>,
) -> bool {
    if local.contains(unit) {
        third_party && upstream.contains(unit)
    } else {
        installed.contains(unit)
    }
}

struct Extent {
    end: u32,
    bytes: usize,
    handler_bridges: Vec<u32>,
}

#[derive(Default)]
struct Handlers {
    finally: BTreeSet<u32>,
    any_exception: BTreeSet<u32>,
    typed_exception: BTreeSet<u32>,
}

pub(super) struct CaseTable {
    pub(super) routine: u32,
    pub(super) dispatch: u32,
    pub(super) layout: CaseLayout,
}

impl CaseTable {
    pub(super) fn catalog(catalog: &crate::project::library::Library) -> Result<Vec<Self>> {
        let mut seen = BTreeSet::new();
        catalog
            .stock_case_tables
            .iter()
            .map(|row| {
                let routine = row.routine;
                let dispatch = row.dispatch;
                let (slots, index_bytes, table_offset, table_bias, dormant_return) = (
                    row.slots,
                    row.index_bytes,
                    row.table_offset,
                    row.table_bias,
                    row.dormant_return,
                );
                let valid_layout = if table_offset.is_some() {
                    index_bytes == 0 && table_bias % 4 == 0
                } else {
                    table_bias == 0 && !dormant_return
                };
                ensure!(
                    dispatch >= routine
                        && (dispatch > routine || table_offset.is_some())
                        && valid_layout
                        && (1..=256).contains(&slots)
                        && index_bytes <= 256
                        && seen.insert(dispatch),
                    "Invalid or duplicate stock dispatch at {dispatch:#x}"
                );
                Ok(Self {
                    routine,
                    dispatch,
                    layout: CaseLayout {
                        slots,
                        index_bytes,
                        table_offset,
                        table_bias,
                        dormant_return,
                        trailing_ret: false,
                    },
                })
            })
            .collect()
    }

    fn bind(&self, symbols: &mut Symbols, map: &MapFile, candidates: &BTreeMap<u32, Candidate>) {
        let Some(candidate) = candidates.get(&self.routine) else {
            return;
        };
        if self.dispatch >= candidate.extent.end {
            return;
        }
        let mut layout = self.layout;
        if let Some(offset) = layout.table_offset {
            let Some(start) = self
                .dispatch
                .checked_add_signed(offset)
                .filter(|&start| self.routine <= start)
            else {
                return;
            };
            let Some(end) = start
                .checked_add(4 * layout.slots as u32)
                .filter(|&end| end <= candidate.extent.end)
            else {
                return;
            };
            layout.trailing_ret = end.checked_add(1) == Some(candidate.extent.end);
        }
        let offset = self.dispatch - self.routine;
        let length = candidate.extent.end - self.routine;
        let [native, donor] = &mut symbols.evidence.stock_case_layouts;
        native.insert(self.dispatch, Some(layout));
        let [original, linked] = symbols.images;
        for symbol in map.symbols.iter().filter(|symbol| {
            symbol.section == 1 && symbol.name.eq_ignore_ascii_case(&candidate.name)
        }) {
            let Some(end) = symbol.address.checked_add(length) else {
                continue;
            };
            if !map.contributions.iter().any(|(lo, hi, unit)| {
                *lo <= symbol.address && end <= *hi && unit.eq_ignore_ascii_case(&candidate.unit)
            }) {
                continue;
            }
            let site = symbol.address + offset;
            if symbols.linked.get(&symbol.address) != Some(&self.routine) {
                // The dispatch table can be what makes a named overload
                // distinguishable. Nominate its layout using the owner,
                // exact instruction form and relocation in both images.
                let next = map.symbols.partition_point(|s| s.address <= symbol.address);
                let opcode = original.read(self.dispatch, 3);
                if !symbols.pending.iter().any(|(pending, choices)| {
                    pending.address == symbol.address
                        && pending.name.eq_ignore_ascii_case(&symbol.name)
                        && choices.contains(&self.routine)
                }) || map.symbols.get(next).is_some_and(|next| next.address < end)
                    || !matches!(opcode, [0xff, 0x24, _])
                    || linked.read(site, 3) != opcode
                    || !original.relocated(self.dispatch + 3)
                    || !linked.relocated(site + 3)
                {
                    continue;
                }
            }
            donor
                .entry(site)
                .and_modify(|matched| {
                    if *matched != Some(layout) {
                        *matched = None;
                    }
                })
                .or_insert(Some(layout));
        }
    }
}

fn unit_files(directory: &Path, extensions: &[&str]) -> Result<BTreeSet<String>> {
    fs::read_dir(directory)?
        .map(|entry| {
            let path = entry?.path();
            Ok(path
                .extension()
                .filter(|ext| extensions.iter().any(|x| ext.eq_ignore_ascii_case(x)))
                .and_then(|_| path.file_stem())
                .map(|stem| stem.to_string_lossy().to_ascii_lowercase()))
        })
        .filter_map(Result::transpose)
        .collect()
}

fn full_body(
    symbols: &Symbols,
    decoder: &Decoder,
    (address, end): (u32, u32),
    (reference, limit): (u32, u32),
    handler_bridges: &[u32],
) -> Option<usize> {
    let size = usize::try_from(end.checked_sub(address)?).ok()?;
    if reference.checked_add(size as u32)? > limit {
        return None;
    }
    let original = function(0, address, &[(address, end)], symbols, decoder, false).ok()?;
    if original.data.len() != size {
        return None;
    }
    // Each bridge belongs to this routine's exception frame. The complete
    // flow walk also has to account for every byte within the expanded span.
    if handler_bridges.iter().any(|&bridge| {
        !original.instructions.iter().any(|ins| {
            ins.raw.first() == Some(&0x68)
                && symbols.images[0].absolute_pointer(ins.address + 1)
                && symbols.images[0].u32(ins.address + 1) == Some(bridge)
        })
    }) {
        return None;
    }
    let rebuilt = function(1, reference, &[(reference, limit)], symbols, decoder, false).ok()?;
    if rebuilt.data.len() == size
        && super::comparison::exact(&original, &rebuilt)
        && same_named_targets(&original, &rebuilt, symbols)
    {
        return Some(size);
    }
    let (left, right) =
        super::paired::functions(symbols, decoder, (address, end), (reference, limit), false)?;
    (super::comparison::exact(&left, &right) && same_named_targets(&left, &right, symbols))
        .then_some(size)
}

/// A conditional tail outside the body must name an independently verified donor routine.
struct TailDestinations<'a> {
    map: &'a MapFile,
    code: &'a [&'a Symbol],
    candidates: &'a BTreeMap<u32, Candidate>,
}

impl TailDestinations<'_> {
    fn prove(
        &self,
        symbols: &Symbols,
        decoder: &Decoder,
        native: (u32, u32),
        reference: (u32, u32),
        eligible: impl Fn(&Candidate) -> bool,
    ) -> Option<usize> {
        let (left, right) = super::paired::with_exits(
            symbols,
            decoder,
            native,
            reference,
            false,
            |target, linked| {
                if symbols.linked.get(&linked) != Some(&target) {
                    return false;
                }
                let Some(candidate) = self.candidates.get(&target).filter(|c| eligible(c)) else {
                    return false;
                };
                let i = self.code.partition_point(|s| s.address < linked);
                self.code[i..]
                    .iter()
                    .take_while(|s| s.address == linked)
                    .any(|s| s.name.eq_ignore_ascii_case(&candidate.name))
                    && reference_limit(self.code, self.map, linked, &candidate.unit)
                        .and_then(|end| {
                            full_body(
                                symbols,
                                decoder,
                                (target, candidate.extent.end),
                                (linked, end),
                                &candidate.extent.handler_bridges,
                            )
                        })
                        .is_some()
            },
        )?;
        (super::comparison::exact(&left, &right) && same_named_targets(&left, &right, symbols))
            .then_some(left.data.len())
    }
}

fn chunks(function: &Value) -> impl Iterator<Item = (u32, u32)> {
    array(function, "chunks")
        .iter()
        .filter_map(|chunk| Some((chunk[0].as_u64()? as u32, chunk[1].as_u64()? as u32)))
}

fn jump_target(native: &Image, start: u32, length: usize) -> Option<u32> {
    if native.has_relocation(start, length) {
        return None;
    }
    let displacement = match native.read(start, length) {
        [0xeb, offset] if length == 2 => i32::from(*offset as i8),
        [0xe9, a, b, c, d] if length == 5 => i32::from_le_bytes([*a, *b, *c, *d]),
        _ => return None,
    };
    Some(
        start
            .checked_add(length as u32)?
            .wrapping_add_signed(displacement),
    )
}

fn typed_handler_table(native: &Image, start: u32, end: u32, owned: impl Fn(u32) -> bool) -> bool {
    let Some(count) = native.u32(start).filter(|count| (1..=256).contains(count)) else {
        return false;
    };
    end.checked_sub(start) == Some(4 + count * 8)
        && !native.has_relocation(start, 4)
        && (0..count).all(|index| {
            let row = start + 4 + index * 8;
            let class = native.u32(row);
            (class == Some(0) && !native.has_relocation(row, 4)
                || class.is_some_and(|address| address != 0) && native.relocated(row))
                && native.relocated(row + 4)
                && native.u32(row + 4).is_some_and(&owned)
        })
}

fn indexed_extent(
    native: &Image,
    address: u32,
    catalog_end: u32,
    function: &Value,
    functions: &BTreeMap<u32, &Value>,
    handlers: &Handlers,
) -> Option<Extent> {
    let mut indexed = chunks(function).collect::<Vec<_>>();
    indexed.sort_unstable();
    let &(first, first_end) = indexed.first()?;
    let indexed = intervals::merge(indexed).ok()?;
    let &(_, end) = indexed.last()?;
    if first != address || ![first_end, end].contains(&catalog_end) {
        return None;
    }
    let bytes = indexed
        .iter()
        .map(|&(low, high)| (high - low) as usize)
        .sum();
    if bytes != n(function, "size") as usize {
        return None;
    }
    let mut handler_bridges = Vec::new();
    let owned = |target| {
        indexed
            .iter()
            .any(|&(start, end)| start <= target && target < end)
    };
    for pair in indexed.windows(2) {
        let low = pair[0].1;
        let high = pair[1].0;
        let length = high.checked_sub(low)? as usize;
        if let Some(bridge) = low.checked_sub(5).filter(|&ea| pair[0].0 <= ea)
            && let Some(handler) = jump_target(native, bridge, 5)
            && (matches!(length, 2 | 5)
                && handlers.finally.contains(&handler)
                && jump_target(native, low, length).is_some_and(owned)
                || handlers.typed_exception.contains(&handler)
                    && typed_handler_table(native, low, high, owned))
        {
            handler_bridges.push(bridge);
            continue;
        }
        if !(5..=128).contains(&length) {
            return None;
        }
        let handler = jump_target(native, low, 5)?;
        if !(matches!(length, 7 | 10)
            && handlers.finally.contains(&handler)
            && jump_target(native, low + 5, length - 5).is_some_and(owned)
            || handlers.any_exception.contains(&handler)
            || handlers.typed_exception.contains(&handler))
        {
            return None;
        }
        handler_bridges.push(low);
    }
    if !handler_bridges.is_empty()
        && functions.iter().any(|(&other, row)| {
            other != address
                && chunks(row).any(|(low, high)| {
                    low < end
                        && high > address
                        && !(other == low
                            && high == low + 5
                            && n(row, "size") == 5
                            && string(row, "name").starts_with("j_")
                            && handler_bridges.contains(&low))
                })
        })
    {
        return None;
    }
    Some(Extent {
        end,
        bytes,
        handler_bridges,
    })
}

fn same_named_targets(original: &Function, rebuilt: &Function, symbols: &Symbols) -> bool {
    // Overloads can share MAP spelling. A resolved name is insufficient when
    // both operands identify named addresses but the linked binding differs.
    for ins in &original.instructions {
        let offset = (ins.address - original.address) as usize;
        for fixup in &ins.refs {
            if fixup.size > 4 || fixup.identity.is_import() {
                continue;
            }
            let operand = offset + fixup.offset..offset + fixup.offset + fixup.size;
            let left = read_int(&original.data[operand.clone()], fixup.relative) as u32;
            let right = read_int(&rebuilt.data[operand], fixup.relative) as u32;
            let (left, right) = if fixup.relative {
                let end = (offset + ins.raw.len()) as u32;
                (
                    original.address.wrapping_add(end).wrapping_add(left),
                    rebuilt.address.wrapping_add(end).wrapping_add(right),
                )
            } else {
                (left, right)
            };
            if symbols.evidence.names.contains_key(&left)
                && let Some(&target) = symbols.linked.get(&right)
                && symbols.evidence.canonical(left) != symbols.evidence.canonical(target)
            {
                return false;
            }
        }
    }
    true
}

fn reference_limit(code: &[&Symbol], map: &MapFile, address: u32, owner: &str) -> Option<u32> {
    let &(_, end, _) = map.contributions.iter().find(|(low, high, unit)| {
        *low <= address && address < *high && unit.eq_ignore_ascii_case(owner)
    })?;
    Some(
        code.get(code.partition_point(|s| s.address <= address))
            .map_or(end, |symbol| symbol.address.min(end)),
    )
}

/// A verified library baseline belongs to a target, native inventory and compiler setup.
/// Recovered game bodies can change independently of the library comparison.
pub(super) fn baseline_key(
    project: &Project,
    tc: &Toolchain,
    inventory: &Value,
    retained: &BTreeSet<u32>,
) -> Result<String> {
    let mut key = Sha256::new();
    key.update(b"paired-complete-ranges-v3");
    let code_evidence = project.root.join("reference/native_code_evidence.json");
    if code_evidence.is_file() {
        key.update(Sha256::digest(fs::read(code_evidence)?));
    }
    let local = project.path("cache")?.join("native_ranges.json");
    for path in [
        project.path("binary")?,
        project.root.join("project.toml"),
        project.root.join("reference/library_matches.json"),
        project.root.join("reference/unit_ownership.json"),
        if local.is_file() {
            local
        } else {
            project.root.join("reference/native_ranges.json")
        },
    ] {
        key.update(Sha256::digest(fs::read(path)?));
    }
    key.update(serde_json::to_vec(&(
        tc.worker.as_str(),
        tc.configuration(),
    ))?);
    let match_imports = project.settings.analysis.match_import_thunks;
    if match_imports {
        key.update(b"verified-stock-import-thunks-v2");
    }
    for f in array(inventory, "functions") {
        let address = n(f, "ea");
        let category = string(f, "category");
        if matches!(category, "stdlib" | "third_party") || match_imports && category == "imports" {
            key.update(address.to_le_bytes());
            key.update([retained.contains(&address) as u8]);
        }
    }
    Ok(format!("{:x}", key.finalize()))
}

pub(super) fn compare(
    project: &mut Project,
    tc: &Toolchain,
    index: &NativeIndex,
    inventory: &Value,
    source: &build::Build,
    retained: &BTreeSet<u32>,
    options: ReferenceOptions<'_>,
) -> Result<StockMatches> {
    ensure!(
        array(inventory, "conflicts").is_empty() && array(inventory, "issues").is_empty(),
        "Stock matching requires valid native ownership; run pasmatch coverage"
    );
    let input = fs::read(project.path("binary")?)?;
    let digest = format!("{:x}", Sha256::digest(&input));
    ensure!(
        project
            .library
            .input_sha256
            .as_deref()
            .is_some_and(|sha| sha.eq_ignore_ascii_case(&digest)),
        "Stock matching requires the library catalog for this target SHA-256"
    );
    let native = Image::parse(input)?;
    let decoder = Decoder::new()?;
    let literals = literals::Literals::read(&project.library, &native)?;
    let dispatch_specs = project.library.stock_dispatch_tables.clone();
    ensure!(
        dispatch_specs.iter().all(|s| !s.prefix.is_empty()),
        "Empty dispatch stub prefix"
    );
    let indexed_tables = indexed::Table::catalog(&project.library, &native, &decoder)?;
    let case_tables = CaseTable::catalog(&project.library)?;
    let interfaces = interfaces::Interface::catalog(&project.library)?;
    let virtual_methods = interfaces::VirtualMethod::catalog(&project.library)?;
    let ownership: Value = serde_json::from_slice(&fs::read(
        project.root.join("reference/unit_ownership.json"),
    )?)?;
    let unit_pairs =
        lifecycle::native_units(&native, &decoder, &project.library, &ownership["startup"]);
    let stock_workers = project
        .settings
        .compiler
        .stock_match_workers
        .iter()
        .filter(|_| options.include_donors)
        .map(|name| Toolchain::load(&project.root, Some(name)))
        .collect::<Result<Vec<_>>>()?;
    let functions: BTreeMap<_, _> = array(inventory, "functions")
        .iter()
        .map(|row| (n(row, "ea"), row))
        .collect();
    let occupied = intervals::merge(
        retained
            .iter()
            .filter_map(|ea| functions.get(ea))
            .flat_map(|row| chunks(row))
            .collect(),
    )?;
    let mut handlers = Handlers::default();
    for row in project.library.routines(true) {
        match row.symbol.as_str().to_ascii_lowercase().as_str() {
            "system.@handlefinally" => handlers.finally.insert(row.address),
            "system.@handleanyexception" => handlers.any_exception.insert(row.address),
            "system.@handleonexception" => handlers.typed_exception.insert(row.address),
            _ => continue,
        };
    }
    let mut candidates = BTreeMap::new();
    for row in project.library.routines(true) {
        let address = row.address;
        let catalog_end = row.end;
        let unit = row.unit.as_str();
        let name = row.symbol.as_str();
        let Some(&function) = functions.get(&address) else {
            continue;
        };
        if !matches!(string(function, "category"), "stdlib" | "third_party")
            || !string(function, "unit").eq_ignore_ascii_case(unit)
            || !name
                .split_once('.')
                .is_some_and(|(owner, _)| owner.eq_ignore_ascii_case(unit))
        {
            continue;
        }
        let Some(extent) = indexed_extent(
            &native,
            address,
            catalog_end,
            function,
            &functions,
            &handlers,
        ) else {
            continue;
        };
        let position = occupied.partition_point(|&(_, high)| high <= address);
        if occupied
            .get(position)
            .is_some_and(|&(low, _)| low < extent.end)
        {
            continue;
        }
        let candidate = Candidate {
            unit: unit.to_ascii_lowercase(),
            third_party: string(function, "category") == "third_party",
            name: name.to_owned(),
            extent,
        };
        ensure!(
            candidates.insert(address, candidate).is_none(),
            "Duplicate stock candidates at {address:#x}"
        );
    }

    let paths = project.settings.compiler.stock_match_sources.clone();
    let project_root = project.root.clone();
    let single_image = build::matches_linked_image(project);
    let mut accepted = BTreeMap::new();
    let mut import_matches = BTreeMap::new();
    let mut source_bindings = Vec::new();
    let unique_stock_symbols = linked::unique_stock_symbols(&project.library);
    // All comparison images share the target's declarations, PE and ranges.
    // Per-image relocation and overload binding mutates a private copy.
    let mut native_evidence = super::symbols::Evidence::new(project, &native, &index.ranges, true)?;
    for row in &project.library.stock_inline_data {
        let name = row.symbol.as_str();
        let mut owners = candidates
            .iter()
            .filter(|(_, c)| c.name.eq_ignore_ascii_case(name));
        let Some((&start, owner)) = owners.next() else {
            continue;
        };
        ensure!(
            owners.next().is_none(),
            "Ambiguous stock inline data owner {name}"
        );
        let ranges = row.offsets.clone();
        let limit = owner.extent.end - start;
        let mut previous = 0;
        for &(lo, hi) in &ranges {
            ensure!(
                previous <= lo && lo < hi && hi <= limit,
                "Invalid stock inline data at {start:#x}"
            );
            previous = hi;
        }
        ensure!(
            !ranges.is_empty() && native_evidence.inline_data.insert(start, ranges).is_none(),
            "Empty or repeated stock inline data at {start:#x}"
        );
    }
    let mut compare_reference = |build: &build::Build,
                                 tc: &Toolchain,
                                 upstream: &BTreeSet<String>,
                                 donor: bool|
     -> Result<()> {
        let installed = unit_files(&tc.library, &["dcu"])?;
        let local_units = unit_files(&build.directory, &["pas", "dcu"])?;
        let map = MapFile::parse_image(&build.map_data, &build.image_data)?;
        let image = Image::parse(build.image_data.clone())?;
        let mut symbols = Symbols::from_evidence(
            &native,
            &image,
            &map.symbols,
            &decoder,
            native_evidence.clone(),
        )?;
        if single_image && !donor {
            symbols.states[1].raising_stubs =
                super::substitutes::raising_stubs(&image, &map, options.unimplemented, &decoder)?;
        }
        lifecycle::bind(&mut symbols, &map, &decoder, &unit_pairs, true)?;
        literals.bind_tables(&mut symbols, &map);
        for table in &indexed_tables {
            table.bind(&mut symbols);
        }
        for table in &case_tables {
            table.bind(&mut symbols, &map, &candidates);
        }
        symbols.resolve_overloads(&map.symbols, &decoder)?;
        let eligible = |candidate: &Candidate| {
            single_image && !donor
                || from_library(
                    &candidate.unit,
                    candidate.third_party,
                    &installed,
                    &local_units,
                    upstream,
                )
        };
        while overloads::bind(&mut symbols, &map, &decoder, &candidates, eligible) {
            symbols.resolve_overloads(&map.symbols, &decoder)?;
        }
        let reference = build.executable.file_name().unwrap().to_string_lossy();
        if donor && let Some(import_candidates) = options.import_candidates {
            for body in import_candidates.compare(&image, &map, &reference, &tc.worker) {
                import_matches.entry(body.address).or_insert(body);
            }
        }
        let code = map
            .symbols
            .iter()
            .filter(|symbol| symbol.section == 1)
            .collect::<Vec<_>>();
        let mut linked_names = BTreeMap::<String, BTreeSet<u32>>::new();
        if !donor {
            for symbol in &code {
                linked_names
                    .entry(symbol.name.to_ascii_lowercase())
                    .or_default()
                    .insert(symbol.address);
            }
        }
        let mut retain = |unit: &str, proved: Vec<VerifiedBody>| {
            for body in proved {
                let position = occupied.partition_point(|&(_, high)| high <= body.address);
                if occupied
                    .get(position)
                    .is_some_and(|&(low, _)| low < body.end)
                    || !(single_image && !donor
                        || from_library(unit, body.third_party, &installed, &local_units, upstream))
                {
                    continue;
                }
                accepted.entry(body.address).or_insert(StockBody {
                    address: body.address,
                    name: body.name,
                    bytes: body.bytes,
                    reference: reference.to_string(),
                    worker: tc.worker.clone(),
                    reference_address: body.reference,
                    physical_end: body.end,
                });
            }
        };
        for object in &project.library.stock_blocks {
            let unit = object.unit.to_ascii_lowercase();
            if (single_image && !donor
                || from_library(&unit, true, &installed, &local_units, upstream))
                && let Ok(proved) = object.verify(&symbols, &map, &decoder, &functions)
            {
                retain(&unit, proved);
            }
        }
        for interface in &interfaces {
            let unit = interface.unit.to_ascii_lowercase();
            if (single_image && !donor
                || from_library(&unit, true, &installed, &local_units, upstream))
                && let Some(proved) = interface.verify(&symbols, &map, &code, &decoder, &functions)
            {
                retain(&unit, proved);
            }
        }
        for method in &virtual_methods {
            if let Some((unit, proof)) = method.verify(&symbols, &map, &code, &decoder, &candidates)
            {
                retain(&unit, vec![proof]);
            }
        }
        let dispatch_tables = dispatch_specs
            .iter()
            .map(|spec| {
                dispatch::Dispatch::bind(spec, &symbols, &map, &code, &candidates, &decoder)
            })
            .collect::<Vec<_>>();
        let tails = TailDestinations {
            map: &map,
            code: &code,
            candidates: &candidates,
        };
        let mut hits = BTreeMap::<u32, Vec<StockBody>>::new();
        for linked in &code {
            let Some(&address) = symbols.linked.get(&linked.address) else {
                continue;
            };
            if options
                .selected
                .is_some_and(|only| !only.contains(&address))
            {
                continue;
            }
            let Some(candidate) = candidates.get(&address) else {
                continue;
            };
            if accepted.contains_key(&address) || !linked.name.eq_ignore_ascii_case(&candidate.name)
            {
                continue;
            }
            let counts_as_stock = eligible(candidate);
            let source_only = !counts_as_stock
                && !donor
                && unique_stock_symbols
                    .get(&address)
                    .is_some_and(|(name, size)| {
                        name.eq_ignore_ascii_case(&candidate.name)
                            && *size == candidate.extent.bytes
                    })
                && linked_names
                    .get(&candidate.name.to_ascii_lowercase())
                    .is_some_and(|addresses| addresses.len() == 1);
            if !counts_as_stock && !source_only {
                continue;
            }
            let Some(following) = reference_limit(&code, &map, linked.address, &candidate.unit)
            else {
                continue;
            };
            if source_only {
                // A locally compiled library may be excluded from donor coverage.
                // Its current PE body can still prove a callable symbol identity.
                if full_body(
                    &symbols,
                    &decoder,
                    (address, candidate.extent.end),
                    (linked.address, following),
                    &candidate.extent.handler_bridges,
                ) == Some(candidate.extent.bytes)
                {
                    source_bindings.push(linked::Binding::new(
                        address,
                        linked.address,
                        &candidate.name,
                        candidate.extent.bytes,
                    ));
                }
                continue;
            }
            let length = candidate.extent.end - address;
            let mut dispatch = dispatch_specs
                .iter()
                .zip(&dispatch_tables)
                .filter(|(spec, _)| {
                    candidate
                        .name
                        .get(..spec.prefix.len())
                        .is_some_and(|prefix| prefix.eq_ignore_ascii_case(&spec.prefix))
                });
            let dispatch_match = if let Some((_, proof)) = dispatch.next() {
                if dispatch.next().is_some()
                    || !matches!(length, 12 | 13)
                    || candidate.extent.bytes != length as usize
                    || !linked
                        .address
                        .checked_add(13)
                        .is_some_and(|end| end <= following)
                    || !proof.as_ref().is_some_and(|p| {
                        p.matches(&symbols, address, linked.address, &candidate.name)
                    })
                {
                    continue;
                }
                true
            } else {
                false
            };
            if !dispatch_match
                && full_body(
                    &symbols,
                    &decoder,
                    (address, candidate.extent.end),
                    (linked.address, following),
                    &candidate.extent.handler_bridges,
                )
                .is_none()
                && literals
                    .prove(
                        &mut symbols,
                        &decoder,
                        (address, candidate.extent.end),
                        (linked.address, following),
                        &candidate.extent.handler_bridges,
                    )
                    .is_none()
                && (!candidate.extent.handler_bridges.is_empty()
                    || tails
                        .prove(
                            &symbols,
                            &decoder,
                            (address, candidate.extent.end),
                            (linked.address, following),
                            eligible,
                        )
                        .is_none())
            {
                continue;
            }
            hits.entry(address).or_default().push(StockBody {
                address,
                name: candidate.name.clone(),
                bytes: candidate.extent.bytes,
                reference: reference.to_string(),
                worker: tc.worker.clone(),
                reference_address: linked.address,
                physical_end: candidate.extent.end,
            });
        }
        for (address, mut matches) in hits {
            if matches.len() == 1 {
                accepted.insert(address, matches.pop().unwrap());
            }
        }
        if !donor {
            source_bindings.extend(accepted.values().filter_map(|body| {
                let addresses = linked_names.get(&body.name.to_ascii_lowercase())?;
                (addresses.contains(&body.reference_address)
                    && (addresses.len() > 1
                        || unique_stock_symbols
                            .get(&body.address)
                            .is_some_and(|(name, bytes)| {
                                name.eq_ignore_ascii_case(&body.name) && *bytes == body.bytes
                            })))
                .then(|| linked::Binding::from(body))
            }));
        }
        Ok(())
    };
    compare_reference(source, tc, &BTreeSet::new(), false)?;
    if options.include_donors && !paths.is_empty() {
        let mut seen = BTreeSet::new();
        let no_aliases = BTreeMap::new();
        for donor_tc in std::iter::once(tc).chain(&stock_workers) {
            if !seen.insert(&donor_tc.worker) {
                continue;
            }
            donor_tc.start()?;
            for (index, reference) in paths.iter().enumerate() {
                let (path, roots, preserve, aliases) = match reference {
                    ReferenceInput::Distribution(path) => (path, Vec::new(), false, &no_aliases),
                    ReferenceInput::Upstream {
                        path,
                        vendor_sources,
                        preserve_source_bytes,
                        source_aliases,
                    } => (
                        path,
                        vendor_sources
                            .iter()
                            .map(|root| project_root.join(root))
                            .collect(),
                        *preserve_source_bytes,
                        source_aliases,
                    ),
                };
                if !aliases.is_empty() && !build::supports_source_aliases(donor_tc) {
                    continue;
                }
                let path = project_root.join(path);
                let (donor, upstream) =
                    build::stock_reference(donor_tc, &path, index, &roots, preserve, aliases)?;
                compare_reference(&donor, donor_tc, &upstream, true).with_context(|| {
                    format!(
                        "Match stock reference {} with {}",
                        path.display(),
                        donor_tc.worker
                    )
                })?;
            }
        }
    }
    let mut last_end = 0;
    let bodies = accepted
        .into_values()
        .filter(|body| {
            let disjoint = body.address >= last_end;
            if disjoint {
                last_end = body.physical_end;
            }
            disjoint
        })
        .collect();
    Ok(StockMatches {
        bodies,
        imports: import_matches.into_values().collect(),
        source: linked::Proofs::new(
            digest,
            &source.image_data,
            source_bindings,
            linked::evidence_key(project, index)?,
        ),
    })
}

// Catalog sections may be absent, but malformed evidence must never silently
// become an empty proof set. Borrow Value fields instead of cloning whole rows.
pub(super) fn address_value(row: &Value, field: &str) -> Result<u32> {
    Ok(u32::from_str_radix(
        string(row, field).trim_start_matches("0x"),
        16,
    )?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::matching::symbols::Evidence;
    use serde_json::json;

    #[test]
    fn conditional_exit_requires_an_independently_exact_destination() -> anyhow::Result<()> {
        let image = |base: u32, target: u32, result: u8| {
            let mut raw = vec![0x0f, 0x84];
            raw.extend_from_slice(&(target - 6).to_le_bytes());
            raw.push(0xc3);
            raw.resize(target as usize, 0x90);
            raw.extend_from_slice(&[0xb8, result, 0, 0, 0, 0xc3]);
            Image::fixture(base, raw, Vec::new())
        };
        let native = image(0x1000, 0x20, 3);
        let reference = image(0x2000, 0x28, 3);
        let drift = image(0x2000, 0x28, 4);
        let mut symbols = Symbols {
            evidence: Evidence {
                names: BTreeMap::from([(0x1020, "Probe.Helper".into())]),
                ..Evidence::default()
            },
            linked: BTreeMap::from([(0x2028, 0x1020)]),
            ..Symbols::fixture(&native, &reference)
        };
        let map = MapFile {
            symbols: vec![Symbol {
                address: 0x2028,
                name: "Probe.Helper".into(),
                section: 1,
            }],
            contributions: vec![(0x2000, 0x202e, "Probe".into())],
            storage: Vec::new(),
        };
        let code = map.symbols.iter().collect::<Vec<_>>();
        let candidates = BTreeMap::from([(
            0x1020,
            Candidate {
                unit: "probe".into(),
                third_party: false,
                name: "Probe.Helper".into(),
                extent: Extent {
                    end: 0x1026,
                    bytes: 6,
                    handler_bridges: Vec::new(),
                },
            },
        )]);
        let tails = TailDestinations {
            map: &map,
            code: &code,
            candidates: &candidates,
        };
        let decoder = Decoder::new()?;
        assert!(full_body(&symbols, &decoder, (0x1000, 0x1007), (0x2000, 0x2007), &[]).is_none());
        let prove = |symbols: &mut Symbols| {
            tails.prove(
                symbols,
                &decoder,
                (0x1000, 0x1007),
                (0x2000, 0x2007),
                |_| true,
            )
        };
        assert_eq!(prove(&mut symbols), Some(7));
        symbols.images[1] = &drift;
        assert_eq!(prove(&mut symbols), None);
        symbols.images[1] = &reference;
        symbols.linked.clear();
        assert_eq!(prove(&mut symbols), None);
        Ok(())
    }
    #[test]
    fn stock_case_catalog_rejects_malformed_optional_layouts() -> Result<()> {
        let parse = |value: &Value| CaseTable::catalog(&serde_json::from_value(value.clone())?);
        assert!(parse(&json!({}))?.is_empty());
        assert!(parse(&json!({"stock_case_tables": {}})).is_err());
        let row = json!({"routine":"0x1000", "dispatch":"0x1010", "slots": 3});
        assert_eq!(parse(&json!({"stock_case_tables":[row]}))?.len(), 1);
        for (name, value) in [
            ("index_bytes", json!(-1)),
            ("index_bytes", json!("4")),
            ("table_offset", json!(0x8000_0000u32)),
            ("table_bias", json!(true)),
            ("dormant_return", json!(1)),
        ] {
            let mut changed = row.clone();
            changed[name] = value;
            assert!(
                parse(&json!({"stock_case_tables":[changed]})).is_err(),
                "{name}"
            );
        }
        Ok(())
    }

    #[test]
    fn upstream_source_requires_reviewed_unit_and_third_party_ownership() {
        let installed = BTreeSet::from(["system".into(), "zlib".into()]);
        let local = BTreeSet::from(["system".into(), "synedit".into(), "recovered".into()]);
        let upstream = BTreeSet::from(["system".into(), "synedit".into()]);
        assert!(from_library("synedit", true, &installed, &local, &upstream));
        assert!(from_library("zlib", true, &installed, &local, &upstream));
        assert!(!from_library(
            "system", false, &installed, &local, &upstream
        ));
        assert!(!from_library(
            "recovered",
            true,
            &installed,
            &local,
            &upstream
        ));
    }

    #[test]
    fn stock_proof_checks_complete_extent_and_same_named_callee() -> Result<()> {
        let make = |base| {
            let mut code = vec![0xe8, 0x0b, 0x00, 0x00, 0x00, 0xc3];
            code.resize(0x20, 0xc3);
            Image::fixture(base, code, vec![])
        };
        let native = make(0x1000);
        let rebuilt = make(0x2000);
        let mut symbols = Symbols {
            linked: BTreeMap::from([(0x2010, 0x1010)]),
            ..Symbols::fixture(&native, &rebuilt)
        };
        symbols.evidence.names = BTreeMap::from([
            (0x1010, "Probe.Overload".into()),
            (0x1014, "Probe.Overload".into()),
        ]);
        let decoder = Decoder::new()?;
        assert_eq!(
            full_body(&symbols, &decoder, (0x1000, 0x1006), (0x2000, 0x2010), &[]),
            Some(6)
        );
        assert_eq!(
            full_body(&symbols, &decoder, (0x1000, 0x1007), (0x2000, 0x2010), &[]),
            None
        );
        assert_eq!(
            full_body(&symbols, &decoder, (0x1000, 0x1006), (0x2000, 0x2005), &[]),
            None
        );
        symbols.linked.insert(0x2010, 0x1014);
        assert_eq!(
            full_body(&symbols, &decoder, (0x1000, 0x1006), (0x2000, 0x2010), &[]),
            None
        );
        symbols.linked.clear();
        assert_eq!(
            full_body(&symbols, &decoder, (0x1000, 0x1006), (0x2000, 0x2010), &[]),
            None
        );
        Ok(())
    }

    #[test]
    fn finally_bridge_extends_the_proof_without_adding_coverage_bytes() -> Result<()> {
        let make = |base: u32, short: u8| {
            let mut code = vec![0x68]; // Relocated handler address.
            code.extend_from_slice(&(base + 7).to_le_bytes());
            code.extend_from_slice(&[0xeb, 7, 0xe9, 0x14, 0, 0, 0, 0xeb, short, 0xc3]);
            code.resize(0x21, 0xc3);
            Image::fixture(base, code, vec![base + 1])
        };
        let native = make(0x1000, 0);
        let rebuilt = make(0x2000, 0);
        let wrong_continuation = make(0x1000, 1);
        let owner = json!({"size": 8, "chunks": [[0x1000, 0x1007], [0x100e, 0x100f]]});
        let thunk = json!({"name": "j_HandleFinally", "size": 5, "chunks": [[0x1007, 0x100c]]});
        let inner = json!({"name": "Other", "size": 1, "chunks": [[0x100d, 0x100e]]});
        let mut functions = BTreeMap::from([(0x1000, &owner), (0x1007, &thunk)]);
        let handlers = Handlers {
            finally: BTreeSet::from([0x1020]),
            ..Handlers::default()
        };
        let extent =
            indexed_extent(&native, 0x1000, 0x1007, &owner, &functions, &handlers).unwrap();
        assert_eq!(extent.end, 0x100f);
        assert_eq!(extent.bytes, 8);
        assert_eq!(extent.handler_bridges, vec![0x1007]);
        assert!(
            indexed_extent(
                &wrong_continuation,
                0x1000,
                0x1007,
                &owner,
                &functions,
                &handlers
            )
            .is_none()
        );
        functions.insert(0x100d, &inner);
        assert!(indexed_extent(&native, 0x1000, 0x1007, &owner, &functions, &handlers).is_none());

        let mut symbols = Symbols {
            linked: BTreeMap::from([(0x2020, 0x1020)]),
            ..Symbols::fixture(&native, &rebuilt)
        };
        symbols
            .evidence
            .names
            .insert(0x1020, "System.@HandleFinally".into());
        assert_eq!(
            full_body(
                &symbols,
                &Decoder::new()?,
                (0x1000, extent.end),
                (0x2000, 0x2020),
                &extent.handler_bridges,
            ),
            Some(15)
        );

        let near_bridge = |base: u32| {
            let mut code = native.read(0x1000, 0x21).to_vec();
            code[1..5].copy_from_slice(&(base + 7).to_le_bytes());
            code[6] = 10;
            code[0xc..0x12].copy_from_slice(&[0xe9, 0, 0, 0, 0, 0xc3]);
            Image::fixture(base, code, vec![base + 1])
        };
        let near_native = near_bridge(0x1000);
        let near_reference = near_bridge(0x2000);
        let owner = json!({"size": 8, "chunks": [[0x1000, 0x1007], [0x1011, 0x1012]]});
        let functions = BTreeMap::from([(0x1000, &owner), (0x1007, &thunk)]);
        let extent =
            indexed_extent(&near_native, 0x1000, 0x1007, &owner, &functions, &handlers).unwrap();
        assert_eq!(extent.bytes, 8);
        assert_eq!(extent.handler_bridges, vec![0x1007]);
        symbols.images = [&near_native, &near_reference];
        assert_eq!(
            full_body(
                &symbols,
                &Decoder::new()?,
                (0x1000, extent.end),
                (0x2000, 0x2020),
                &extent.handler_bridges,
            ),
            Some(18)
        );
        Ok(())
    }

    #[test]
    fn separated_exception_handler_requires_a_relocated_frame_entry_and_disjoint_ownership()
    -> Result<()> {
        let image = |base: u32, relocated: bool| {
            let mut bytes = vec![0x68];
            bytes.extend_from_slice(&(base + 7).to_le_bytes());
            bytes.extend_from_slice(&[0xeb, 6, 0xe9, 0x14, 0, 0, 0, 0xc3, 0xc3]);
            bytes.resize(0x21, 0xc3);
            Image::fixture(base, bytes, if relocated { vec![base + 1] } else { vec![] })
        };
        let native = image(0x1000, true);
        let unrelocated = image(0x1000, false);
        let donor = image(0x2000, true);
        let owner = json!({"size": 8, "chunks": [[0x1000, 0x1007], [0x100d, 0x100e]]});
        let thunk = json!({"name":"j_HandleAnyException", "size":5, "chunks":[[0x1007,0x100c]]});
        let other = json!({"name":"Other", "size":1, "chunks":[[0x100c,0x100d]]});
        let mut functions = BTreeMap::from([(0x1000, &owner), (0x1007, &thunk)]);
        let handlers = Handlers {
            finally: BTreeSet::new(),
            any_exception: BTreeSet::from([0x1020]),
            ..Handlers::default()
        };
        let extent =
            indexed_extent(&native, 0x1000, 0x1007, &owner, &functions, &handlers).unwrap();
        assert_eq!(extent.handler_bridges, vec![0x1007]);
        assert_eq!(extent.bytes, 8);
        functions.insert(0x100c, &other);
        assert!(indexed_extent(&native, 0x1000, 0x1007, &owner, &functions, &handlers).is_none());
        let mut symbols = Symbols {
            evidence: Evidence {
                names: BTreeMap::from([(0x1020, "System.@HandleAnyException".into())]),
                ..Evidence::default()
            },
            linked: BTreeMap::from([(0x2020, 0x1020)]),
            ..Symbols::fixture(&native, &donor)
        };
        let decoder = Decoder::new()?;
        let prove = |symbols: &Symbols| {
            full_body(
                symbols,
                &decoder,
                (0x1000, extent.end),
                (0x2000, 0x2020),
                &extent.handler_bridges,
            )
        };
        assert_eq!(prove(&symbols), Some(14));
        symbols.images[0] = &unrelocated;
        assert_eq!(prove(&symbols), None);
        Ok(())
    }
}
