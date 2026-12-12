//! Candidate discovery before a program has reviewed native ranges and bindings.
//! Keep these hypotheses out of the verified project report and symbol catalog.
use crate::{
    compiler::staging::vendor_unit_names,
    native::{
        dccmap::{MapFile, Symbol},
        flow,
        image::{Image, Import},
        intervals, published, resources,
        x86::Decoder,
    },
    project::config::{Program, ProjectConfig},
};
use anyhow::{Context, Result, ensure};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs,
    path::Path,
};

type Edge = (u32, u32);
type Window = [u8; 12];

fn destination(base: u32, data: &[u8], i: usize, relative: bool) -> u32 {
    let value = u32::from_le_bytes(data[i..i + 4].try_into().unwrap());
    if relative {
        value.wrapping_add(base).wrapping_add(i as u32 + 4)
    } else {
        value
    }
}

/// A complete public MAP span including literal pools and padding. Only actual
/// HIGHLOW cells and decoded near transfers outside the span can move.
struct Span<'a> {
    start: u32,
    import: Option<&'a Import>,
    data: &'a [u8],
    cells: Vec<u32>,
    refs: Vec<(usize, bool)>,
}
impl<'a> Span<'a> {
    fn new(
        image: &'a Image,
        start: u32,
        end: u32,
        decoder: &Decoder,
        symbols: &MapSymbols,
    ) -> Result<Self> {
        let data = image.read_exact(start, (end - start) as usize)?;
        let cells: Vec<_> = image
            .fixups(start, data.len())
            .iter()
            .map(|a| a - start)
            .collect();
        let mut refs: Vec<_> = cells.iter().map(|&i| (i as usize, false)).collect();
        let code = flow::walk(image, decoder, start, &[(start, end)], symbols)?;
        for ins in code.instructions {
            if (ins.jump || ins.call) && ins.imm_size == 4 && ins.end() <= end {
                let offset = ins.address + u32::from(ins.imm_offset);
                let Some(disp) = image.u32(offset) else {
                    continue;
                };
                let addr = ins.end().wrapping_add(disp);
                if !(start..end).contains(&addr)
                    && executable(image, addr)
                    && !image.has_relocation(offset, 4)
                {
                    refs.push(((offset - start) as usize, true));
                }
            }
        }
        refs.sort_unstable();
        ensure!(
            refs.windows(2).all(|p| p[0].0 + 4 <= p[1].0)
                && refs.last().is_none_or(|r| r.0 + 4 <= data.len()),
            "Split fixup at {start:#x}"
        );
        Ok(Self {
            start,
            import: image.imported_target(start),
            data,
            cells,
            refs,
        })
    }

    fn key(&self) -> Option<(usize, Window)> {
        let mut begin = 0;
        for end in self.refs.iter().map(|r| r.0).chain([self.data.len()]) {
            if begin + 12 <= end {
                return Some((begin, self.data[begin..begin + 12].try_into().ok()?));
            }
            begin = (end + 4).next_multiple_of(4);
        }
        None
    }

    fn compare(&self, native: &Image, addr: u32) -> Option<Vec<Edge>> {
        let bytes = native.read(addr, self.data.len());
        if bytes.len() != self.data.len()
            || !executable(native, addr)
            || !same_import(self.import, native.imported_target(addr))
            || native
                .fixups(addr, bytes.len())
                .iter()
                .map(|x| x - addr)
                .ne(self.cells.iter().copied())
        {
            return None;
        }
        let mut edges = Vec::with_capacity(self.refs.len());
        let mut prev = 0;
        for &(i, relative) in &self.refs {
            if self.data[prev..i] != bytes[prev..i] {
                return None;
            }
            prev = i + 4;
            let x = destination(self.start, self.data, i, relative);
            let y = destination(addr, bytes, i, relative);
            if relative && !executable(native, y) {
                return None;
            }
            let a = x.wrapping_sub(self.start);
            let b = y.wrapping_sub(addr);
            if a.min(b) < bytes.len() as u32 && a != b {
                return None;
            }
            edges.push((x, y));
        }
        (self.data[prev..] == bytes[prev..]).then_some(edges)
    }
}

fn same_import(a: Option<&Import>, b: Option<&Import>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a.dll.eq_ignore_ascii_case(&b.dll) && a.name == b.name,
        (None, None) => true,
        _ => false,
    }
}

fn executable(image: &Image, addr: u32) -> bool {
    image
        .section(addr)
        .is_some_and(|s| s.flags & 0x20000000 != 0)
}

#[derive(Default)]
struct Links {
    // None marks a contradiction. Never discard contrary evidence to break a tie.
    forward: HashMap<u32, Option<u32>>,
    reverse: HashMap<u32, Option<u32>>,
}
impl Links {
    fn add(&mut self, (x, y): Edge) {
        for (map, a, b) in [(&mut self.forward, x, y), (&mut self.reverse, y, x)] {
            let item = map.entry(a).or_insert(Some(b));
            if *item != Some(b) {
                *item = None;
            }
        }
    }
    fn unique(&self, x: u32) -> Option<u32> {
        let y = self.forward.get(&x).copied().flatten()?;
        (self.reverse.get(&y) == Some(&Some(x))).then_some(y)
    }
    fn compatible(&self, (x, y): Edge) -> bool {
        self.forward.get(&x).is_none_or(|a| *a == Some(y))
            && self.reverse.get(&y).is_none_or(|b| *b == Some(x))
    }
}

struct Routine<'a> {
    unit: &'a str,
    name: &'a str,
    span: Span<'a>,
    stub: bool,
    known: Option<u32>,
    hit: Option<(u32, Vec<Edge>)>,
}

impl Routine<'_> {
    fn accept(&mut self, addr: u32, native: &Image, links: &mut Links) {
        if self.stub || self.known.is_some_and(|a| a != addr) {
            return;
        }
        if let Some(edges) = self.span.compare(native, addr) {
            links.add((self.span.start, addr));
            for &edge in &edges {
                links.add(edge);
            }
            self.hit = Some((addr, edges));
        }
    }

    fn verdict(&self, native: &Image, links: &Links) -> (&'static str, Option<u32>) {
        let addr = self.known.or_else(|| links.unique(self.span.start));
        if self.stub {
            return ("stub", addr);
        }
        let Some((a, edges)) = &self.hit else {
            return (
                if addr.is_some() {
                    "different"
                } else {
                    "unlocated"
                },
                addr,
            );
        };
        let status = if links.unique(self.span.start) != Some(*a)
            || edges.iter().any(|&(x, y)| links.unique(x) != Some(y))
        {
            "conflict"
        } else if native.read(*a, self.span.data.len()) == self.span.data {
            "raw"
        } else {
            "relinked"
        };
        (status, Some(*a))
    }
}

fn discover(native: &Image, routines: &mut [Routine], code: &[u8], base: u32) -> Links {
    let mut links = Links::default();
    let mut windows = HashMap::<Window, Vec<u32>>::new();
    for r in routines.iter() {
        if let Some(addr) = r.known {
            links.add((r.span.start, addr));
        } else if let Some((_, key)) = r.span.key() {
            windows.entry(key).or_default();
        }
    }
    const LIMIT: usize = 64;
    for (i, key) in code.windows(12).step_by(4).enumerate() {
        if let Some(hits) = windows.get_mut(key)
            && hits.len() <= LIMIT
        {
            hits.push(base + 4 * i as u32);
        }
    }
    for r in routines.iter_mut() {
        if let Some(addr) = r.known {
            r.accept(addr, native, &mut links);
        } else if let Some((i, key)) = r.span.key() {
            let hits = &windows[&key];
            if hits.len() > LIMIT {
                continue;
            }
            let mut candidates = hits
                .iter()
                .filter_map(|a| a.checked_sub(i as u32))
                .filter(|&a| r.span.compare(native, a).is_some());
            if let Some(addr) = candidates.next()
                && candidates.next().is_none()
            {
                r.accept(addr, native, &mut links);
            }
        }
    }
    let mut sites = None;
    loop {
        let mut changed = false;
        for r in routines.iter_mut().filter(|r| r.hit.is_none() && !r.stub) {
            if let Some(a) = links.unique(r.span.start) {
                r.accept(a, native, &mut links);
                changed |= r.hit.is_some();
            }
        }
        // A newly resolved callee can bracket another run of short routines.
        changed |= match_gaps(native, routines, &mut links);
        changed |= match_neighbors(native, routines, &mut links);
        if !changed
            && !match_callers(
                native,
                routines,
                &mut links,
                sites.get_or_insert_with(|| reference_sites(native, base, code)),
            )
        {
            break;
        }
    }
    links
}

// A short prefix or suffix has only one neighbor. Require both a contiguous
// matched span in this unit and an independent destination or literal match.
fn match_neighbors(native: &Image, routines: &mut [Routine], links: &mut Links) -> bool {
    let mut changed = false;
    for i in 0..routines.len() {
        let r = &routines[i];
        let x = r.span.start;
        if r.stub || r.hit.is_some() || r.known.is_some() || links.forward.contains_key(&x) {
            continue;
        }
        let mut candidate = None;
        for j in [i.wrapping_sub(1), i + 1] {
            let Some(other) = routines.get(j) else {
                continue;
            };
            if other.unit != r.unit || other.hit.is_none() {
                continue;
            }
            let (left, right) = if i < j { (r, other) } else { (other, r) };
            if right.span.start.wrapping_sub(left.span.start) != left.span.data.len() as u32 {
                continue;
            }
            let Some(y) = links.unique(other.span.start) else {
                continue;
            };
            let addr = x.wrapping_add(y.wrapping_sub(other.span.start));
            if candidate.is_some_and(|a| a != addr) {
                candidate = None;
                break;
            }
            candidate = Some(addr);
        }
        if let Some(addr) = candidate
            && !links.reverse.contains_key(&addr)
            && let Some(edges) = r.span.compare(native, addr)
            && edges.iter().all(|&edge| links.compatible(edge))
            && (edges.iter().any(|&(a, b)| links.unique(a) == Some(b))
                || (r.span.data.len() >= 12 && native.read(addr, r.span.data.len()) == r.span.data))
        {
            routines[i].accept(addr, native, links);
            changed = true;
        }
    }
    changed
}

// A unit containing a single cleanup routine often has no incoming reference
// except its finalizer. Check both startup-table entries and the complete
// cleanup unit at the displacement of the next identified MAP contribution.
fn match_cleanup_units(
    built: &Image,
    native: &Image,
    map: &MapFile,
    decoder: &Decoder,
    symbols: &MapSymbols,
    routines: &mut [Routine],
    links: &mut Links,
) -> Result<()> {
    let helpers = map
        .symbols
        .iter()
        .filter(|s| s.name.eq_ignore_ascii_case("SysInit.@InitExe"))
        .filter_map(|s| {
            Some(Symbol {
                address: links.unique(s.address)?,
                ..s.clone()
            })
        })
        .collect::<Vec<_>>();
    let (Ok(original), Ok(compiled)) = (
        super::unit_entries::startup_pairs(native, &helpers, decoder),
        super::unit_entries::startup_pairs(built, &map.symbols, decoder),
    ) else {
        return Ok(());
    };
    let original: HashSet<_> = original.into_iter().collect();
    let compiled: HashSet<_> = compiled.into_iter().collect();
    let mut next: Option<(u32, u32)> = None;
    for &(lo, hi, ref unit) in map.contributions.iter().rev() {
        let index = routines.partition_point(|r| r.span.start < lo);
        let Some(r) = routines.get_mut(index).filter(|r| r.span.start < hi) else {
            // Some intervening units contain only the compiler's entry pair.
            if let Some((following, delta)) = next.take()
                && following == hi
                && let Some((&init, _)) = symbols.names.range(lo..hi).next_back()
                && init > lo
                && compiled.contains(&(init, lo))
                && original.contains(&(init.wrapping_add(delta), lo.wrapping_add(delta)))
                && [(lo, init), (init, hi)].into_iter().all(|(a, b)| {
                    Span::new(built, a, b, decoder, symbols)
                        .ok()
                        .and_then(|s| s.compare(native, a.wrapping_add(delta)))
                        .is_some_and(|edges| edges.iter().all(|&e| links.compatible(e)))
                })
            {
                next = Some((lo, delta));
            }
            continue;
        };
        let x = r.span.start;
        if let Some((addr, _)) = r.hit.as_ref() {
            next = (links.unique(x) == Some(*addr)).then_some((lo, addr.wrapping_sub(x)));
            continue;
        }
        let Some((following, delta)) = next.take() else {
            continue;
        };
        let fini = x + r.span.data.len() as u32;
        if following != hi
            || x != lo
            || r.unit != unit
            || r.stub
            || r.known.is_some()
            || links.forward.contains_key(&x)
            || fini >= hi
        {
            continue;
        }
        let Some((&init, _)) = symbols.names.range(fini..hi).next_back() else {
            continue;
        };
        let at = |a: u32| a.wrapping_add(delta);
        if init <= fini
            || !compiled.contains(&(init, fini))
            || !original.contains(&(at(init), at(fini)))
        {
            continue;
        }
        let mut edges = Vec::new();
        for span in [
            &r.span,
            &Span::new(built, fini, init, decoder, symbols)?,
            &Span::new(built, init, hi, decoder, symbols)?,
        ] {
            let Some(matched) = span.compare(native, at(span.start)) else {
                edges.clear();
                break;
            };
            edges.extend(matched);
        }
        if edges.contains(&(x, at(x))) && edges.iter().all(|&edge| links.compatible(edge)) {
            for edge in edges {
                links.add(edge)
            }
            r.accept(at(x), native, links);
            next = Some((lo, delta));
        }
    }
    Ok(())
}

// Short routines may have no literal window and no known caller. Use an
// already bound destination to find its users, then check the entire span.
type Sites = HashMap<(bool, u32), Vec<u32>>;

fn reference_sites(native: &Image, base: u32, code: &[u8]) -> Sites {
    let mut sites = Sites::new();
    for &cell in native.fixups(base, code.len()) {
        if let Some(target) = native.u32(cell) {
            sites.entry((false, target)).or_default().push(cell);
        }
    }
    for (i, bytes) in code.windows(5).enumerate() {
        if matches!(bytes[0], 0xe8 | 0xe9)
            || (i > 0 && code[i - 1] == 0x0f && (0x80..=0x8f).contains(&bytes[0]))
        {
            let target = destination(base, code, i + 1, true);
            sites
                .entry((true, target))
                .or_default()
                .push(base + i as u32 + 1);
        }
    }
    sites
}

fn match_callers(
    native: &Image,
    routines: &mut [Routine],
    links: &mut Links,
    sites: &Sites,
) -> bool {
    let mut proposals = Links::default();
    for r in routines.iter().filter(|r| {
        r.hit.is_none()
            && !r.stub
            && r.known.is_none()
            && !links.forward.contains_key(&r.span.start)
    }) {
        let span = &r.span;
        let Some((offset, users)) = span
            .refs
            .iter()
            .filter_map(|&(i, relative)| {
                let target = links.unique(destination(span.start, span.data, i, relative))?;
                Some((i as u32, sites.get(&(relative, target))?))
            })
            .min_by_key(|(_, users)| users.len())
        else {
            continue;
        };
        let candidates = users
            .iter()
            .filter_map(|site| site.checked_sub(offset))
            .filter(|&addr| addr.is_multiple_of(4) && !links.reverse.contains_key(&addr))
            .filter(|&addr| {
                span.compare(native, addr)
                    .is_some_and(|edges| edges.into_iter().all(|edge| links.compatible(edge)))
            });
        for addr in candidates {
            proposals.add((span.start, addr));
        }
    }
    let mut changed = false;
    for r in routines {
        if let Some(addr) = proposals.unique(r.span.start) {
            r.accept(addr, native, links);
            changed |= r.hit.is_some();
        }
    }
    changed
}

fn match_gaps(native: &Image, routines: &mut [Routine], links: &mut Links) -> bool {
    let mut changed = false;
    // A run of short routines can be bracketed by two independent anchors,
    // but only if every span matches at the very same displacement.
    let mut last = None;
    for i in 0..routines.len() {
        let Some((addr, _)) = &routines[i].hit else {
            continue;
        };
        let delta = addr.wrapping_sub(routines[i].span.start);
        let unit = routines[i].unit;
        if let Some((prev, old, previous_unit)) = last
            && previous_unit == unit
            && old == delta
            && i > prev + 1
        {
            let gap = &mut routines[prev + 1..i];
            if gap.iter().all(|r| {
                let a = r.span.start.wrapping_add(delta);
                r.unit == unit
                    && !r.stub
                    && r.known.is_none_or(|k| k == a)
                    && r.span.compare(native, a).is_some()
            }) {
                for r in gap {
                    r.accept(r.span.start.wrapping_add(delta), native, links);
                    changed |= r.hit.is_some();
                }
            }
        }
        last = Some((i, delta, unit));
    }
    changed
}

struct Dispatch {
    slots: Vec<u32>,
    dynamic: BTreeMap<u16, u32>,
}

// Delphi stores dynamic and message handlers as a word count, followed
// by parallel arrays of 16-bit identifiers and relocated method pointers.
fn dynamic_methods(image: &Image, vmt: u32) -> Option<BTreeMap<u16, u32>> {
    let pointer = vmt.checked_sub(48)?;
    if !image.relocated(pointer) {
        return None;
    }
    let table = image.u32(pointer)?;
    let count = u32::from(u16::from_le_bytes(image.read(table, 2).try_into().ok()?));
    let ids = table.checked_add(2)?;
    let entries = ids.checked_add(2 * count)?;
    let mut methods = BTreeMap::new();
    for i in 0..count {
        let id = u16::from_le_bytes(image.read(ids + 2 * i, 2).try_into().ok()?);
        let cell = entries.checked_add(4 * i)?;
        let target = image.u32(cell)?;
        if !image.relocated(cell)
            || !executable(image, target)
            || methods.insert(id, target).is_some()
        {
            return None;
        }
    }
    Some(methods)
}

// Match dispatch entries only within an unambiguous class and layout.
// The compiler can reuse an inherited implementation in many classes.
// Require all evidence for the same method to agree in both directions.
fn dispatch(image: &Image) -> BTreeMap<(String, u32), Option<Dispatch>> {
    let classes = image.classes();
    let mut result = BTreeMap::new();
    for c in classes.values() {
        let key = (c.name.to_ascii_lowercase(), c.size);
        let mut slots = Vec::new();
        let mut cursor = c.vmt - 32;
        while image.relocated(cursor) {
            let Some(target) = image.u32(cursor).filter(|a| executable(image, *a)) else {
                break;
            };
            slots.push(target);
            let Some(next) = cursor.checked_add(4) else {
                break;
            };
            cursor = next;
        }
        result
            .entry(key)
            .and_modify(|v| *v = None)
            .or_insert_with(|| {
                Some(Dispatch {
                    slots,
                    dynamic: dynamic_methods(image, c.vmt).unwrap_or_default(),
                })
            });
    }
    result
}

fn anchors(built: &Image, native: &Image, symbols: &MapSymbols) -> Links {
    let mut links = Links::default();
    let imports = super::imports::physical_thunks(native);
    for (id, entries) in super::imports::physical_thunks(built) {
        if let ([x], Some([y])) = (entries.as_slice(), imports.get(&id).map(Vec::as_slice)) {
            links.add((*x, *y));
        }
    }
    let tables = dispatch(native);
    for (id, slots) in dispatch(built) {
        if let (Some(a), Some(Some(b))) = (slots, tables.get(&id))
            && a.slots.len() == b.slots.len()
        {
            let dynamic = a
                .dynamic
                .iter()
                .filter_map(|(id, &x)| Some((x, b.dynamic.get(id)?)));
            for (x, &y) in a.slots.into_iter().zip(&b.slots).chain(dynamic) {
                if symbols.names.contains_key(&x) {
                    links.add((x, y));
                }
            }
        }
    }
    links
}

#[derive(Default)]
struct Sources {
    local: HashSet<String>,
    shared: HashSet<String>,
    shared_forms: HashSet<String>,
    hints: HashMap<String, Option<u32>>,
    stubs: HashSet<String>,
}

impl Sources {
    fn load(root: &Path, p: &Program, staged: &Path) -> Result<Self> {
        let mut sources = Self::default();
        // Vendor implementations replace shared declarations during staging.
        // Program-local units are staged last and take precedence over both.
        let vendors = vendor_unit_names(root, &ProjectConfig::read(root)?.compiler);
        for dir in &p.units {
            for path in fs::read_dir(root.join(dir))? {
                let path = path?.path();
                if !path.is_file() {
                    continue;
                }
                let name = path
                    .file_stem()
                    .unwrap()
                    .to_string_lossy()
                    .to_ascii_lowercase();
                if path
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("dfm"))
                {
                    sources.shared_forms.insert(name);
                } else if path
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("pas"))
                    && !vendors.contains(&name)
                {
                    sources.shared.insert(name);
                }
            }
        }
        // Only private-unit addresses describe this binary. The shared tree
        // belongs to the primary target and may reuse all of its addresses.
        let pattern = regex::Regex::new(
            r"(?im)^[ \t]*(?:procedure|function|constructor|destructor)\s+([\w.]+)[^/\n]*(?:\n +\w+:[^/\n]*\);)? *// *@(addr +\$([a-f0-9]+)|unrecovered|scaffold)\b",
        )?;
        sources.local.insert(
            p.entry
                .file_stem()
                .unwrap()
                .to_string_lossy()
                .to_ascii_lowercase(),
        );
        for path in fs::read_dir(root.join(p.entry.parent().unwrap()))? {
            let path = path?.path();
            if !path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("pas"))
            {
                continue;
            }
            let unit = path
                .file_stem()
                .unwrap()
                .to_string_lossy()
                .to_ascii_lowercase();
            sources.local.insert(unit.clone());
            let file = staged.join(path.file_name().unwrap());
            if !file.is_file() {
                continue;
            }
            let bytes = fs::read(file)?;
            for m in pattern.captures_iter(&String::from_utf8_lossy(&bytes)) {
                let key = format!("{unit}.{}", m[1].to_ascii_lowercase());
                if let Some(value) = m.get(3) {
                    let addr = u32::from_str_radix(value.as_str(), 16)?;
                    let item = sources.hints.entry(key).or_insert(Some(addr));
                    if *item != Some(addr) {
                        *item = None;
                    }
                } else {
                    sources.stubs.insert(key);
                }
            }
        }
        Ok(sources)
    }
}

fn forms<'a>(file: &[u8], image: &'a Image) -> Result<BTreeMap<String, &'a [u8]>> {
    Ok(resources::read(file, image)?
        .into_iter()
        .filter_map(|r| {
            let resources::Key::Name(name) = r.name else {
                return None;
            };
            r.data
                .starts_with(b"TPF0")
                .then_some((name.to_ascii_uppercase(), r.data))
        })
        .collect())
}

#[derive(Default)]
struct Counts {
    total: usize,
    raw: usize,
    relinked: usize,
    stubs: usize,
    conflicts: usize,
    bytes: usize,
    found: usize,
}
impl Counts {
    fn record(&mut self, status: &str, size: usize) {
        self.total += 1;
        self.bytes += size;
        match status {
            "raw" => {
                self.raw += 1;
                self.found += size;
            }
            "relinked" => {
                self.relinked += 1;
                self.found += size;
            }
            "stub" => self.stubs += 1,
            "conflict" => self.conflicts += 1,
            _ => (),
        }
    }

    fn print(&self, unit: &str) {
        let other = self.total - self.raw - self.relinked - self.stubs - self.conflicts;
        println!(
            "{unit:26} {:6} {:9} {:9} {:6} {:7} {:7} {:9}/{:<8} {:6.2}%",
            self.raw,
            self.relinked,
            self.conflicts,
            self.stubs,
            other,
            self.total,
            self.found,
            self.bytes,
            100. * self.found as f64 / self.bytes.max(1) as f64
        );
    }
}

#[derive(Default)]
struct MapSymbols {
    names: BTreeMap<u32, String>,
    case_layouts: BTreeMap<u32, flow::CaseLayout>,
}

impl flow::Resolver for MapSymbols {
    fn name(&self, address: u32) -> String {
        self.names
            .get(&address)
            .map(|name| name.to_lowercase())
            .unwrap_or_default()
    }

    fn terminal(&self, _address: u32) -> bool {
        false
    }

    fn reviewed_case_layout(&self, address: u32) -> Option<flow::CaseLayout> {
        self.case_layouts.get(&address).copied()
    }
}

impl MapSymbols {
    fn read(root: &Path, map: &MapFile, entry: u32) -> Result<Self> {
        let mut symbols = MapSymbols::default();
        for s in &map.symbols {
            symbols.names.insert(s.address, s.name.clone());
        }
        symbols.names.insert(entry, "start".into());
        // Reuse reviewed assembler table layouts only for equal-size, named
        // library routines. The flow walker validates every relocated slot.
        let library =
            crate::project::library::Library::open(&root.join("reference/library_matches.json"))?;
        for table in super::stock::CaseTable::catalog(&library)? {
            let Some(row) = library.routines(true).find(|r| r.address == table.routine) else {
                continue;
            };
            let mut candidates = map.symbols.iter().filter(|s| {
                s.section == 1
                    && s.name.eq_ignore_ascii_case(&row.symbol)
                    && map
                        .unit_at(s.address)
                        .is_some_and(|u| u.eq_ignore_ascii_case(&row.unit))
            });
            if let Some(s) = candidates.next()
                && candidates.next().is_none()
                && let Some(len) = row.end.checked_sub(row.address)
                && table.dispatch < row.end
                && let Some(end) = s.address.checked_add(len)
                && symbols
                    .names
                    .range(s.address..)
                    .nth(1)
                    .is_some_and(|(&a, _)| a == end)
            {
                symbols
                    .case_layouts
                    .insert(s.address + (table.dispatch - table.routine), table.layout);
            }
        }
        Ok(symbols)
    }
}

fn whole_file(native: &[u8], built: &[u8]) -> String {
    let total = native.len().max(built.len());
    let identical = native.iter().zip(built).filter(|(a, b)| a == b).count();
    if identical == total {
        return format!("Whole file   {total} bytes identical");
    }
    let different = total - identical;
    let percent = 100.0 * identical as f64 / total as f64;
    format!(
        "Whole file   {identical}/{total} identical bytes ({percent:.5}%), {different} differing, original {} bytes, rebuilt {} bytes",
        native.len(),
        built.len()
    )
}

pub fn report(
    root: &Path,
    program: &Program,
    dir: &Path,
    image: Vec<u8>,
    map: &str,
    selectors: &[String],
    verbose: bool,
) -> Result<()> {
    let source = Sources::load(root, program, dir)?;
    let native_bytes = fs::read(root.join(&program.binary))?;
    let native = Image::parse(native_bytes.clone())?;
    let map = MapFile::parse_image(map, &image)?;
    let built = Image::parse(image.clone())?;
    let original_forms = forms(&native_bytes, &native)?;
    let rebuilt_forms = forms(&image, &built)?;
    let exact = original_forms
        .iter()
        .filter(|(k, v)| rebuilt_forms.get(*k) == Some(*v))
        .count();
    let mut published = HashSet::new();
    let mut methods = HashMap::new();
    for m in published::methods(&native) {
        let unit = m.unit.to_ascii_lowercase();
        if original_forms.contains_key(&m.class.to_ascii_uppercase())
            && (source.local.contains(&unit) || !source.shared_forms.contains(&unit))
        {
            published.insert(m.address);
        }
        methods.insert(
            format!("{}.{}.{}", m.unit, m.class, m.name).to_ascii_lowercase(),
            m.address,
        );
    }
    let decoder = Decoder::new()?;
    let symbols = MapSymbols::read(root, &map, built.entry)?;
    let bindings = anchors(&built, &native, &symbols);
    let mut routines = Vec::new();
    for (lo, hi, unit) in &map.contributions {
        let key = unit.to_ascii_lowercase();
        let mut names = symbols.names.range(*lo..*hi).peekable();
        while let Some((&start, full)) = names.next() {
            let name = full
                .strip_prefix(unit)
                .and_then(|s| s.strip_prefix('.'))
                .unwrap_or(full);
            if name == unit || matches!(name, "Initialization" | "Finalization") {
                continue;
            }
            let end = names.peek().map_or(*hi, |pair| *pair.0);
            let span = Span::new(&built, start, end, &decoder, &symbols)?;
            let id = format!("{key}.{}", name.to_ascii_lowercase());
            let simple = format!(
                "{key}.{}",
                name.rsplit('.').next().unwrap().to_ascii_lowercase()
            );
            let known = if start == built.entry {
                Some(native.entry)
            } else {
                methods
                    .get(&id)
                    .copied()
                    .or_else(|| {
                        source
                            .hints
                            .get(&id)
                            .or_else(|| source.hints.get(&simple))
                            .copied()
                            .flatten()
                    })
                    .or_else(|| bindings.unique(start))
            };
            let stub = source.stubs.contains(&id) || source.stubs.contains(&simple);
            routines.push(Routine {
                unit,
                name,
                span,
                stub,
                known,
                hit: None,
            });
        }
    }
    ensure!(!routines.is_empty(), "No project code in linked MAP");
    let section = native
        .section(native.entry)
        .context("Missing native code section")?;
    let code = native.read(section.address, section.virtual_size as usize);
    let mut links = discover(&native, &mut routines, code, section.address);
    match_cleanup_units(
        &built,
        &native,
        &map,
        &decoder,
        &symbols,
        &mut routines,
        &mut links,
    )?;
    let mut counts = BTreeMap::<&str, Counts>::new();
    let mut local = Counts::default();
    let mut shared = Counts::default();
    let mut project = Counts::default();
    let mut library = Counts::default();
    let mut linked = Counts::default();
    let mut project_ranges = Vec::new();
    let mut covered = Vec::new();
    let mut hits = HashSet::new();
    let mut selected = 0;
    println!(
        "{}   forms {exact}/{} identical",
        program.entry.display(),
        original_forms.len()
    );
    println!(
        "Discovery candidates from rebuilt MAP spans. Native ownership and reference identities remain unverified."
    );
    for r in &routines {
        let key = r.unit.to_ascii_lowercase();
        let local_unit = source.local.contains(&key);
        let project_unit = local_unit || source.shared.contains(&key);
        let (status, addr) = r.verdict(&native, &links);
        let size = r.span.data.len();
        if matches!(status, "raw" | "relinked") {
            let start = addr.unwrap();
            hits.insert(start);
            if native
                .section(start)
                .is_some_and(|s| s.address == section.address)
            {
                let offset = start - section.address;
                let end = offset.saturating_add(size as u32).min(section.virtual_size);
                if offset < end {
                    covered.push((offset, end));
                    if project_unit {
                        project_ranges.push((offset, end));
                    }
                }
            }
        }
        linked.record(status, size);
        if project_unit {
            project.record(status, size);
        }
        if local_unit {
            local.record(status, size);
            counts.entry(r.unit).or_default().record(status, size);
        } else if project_unit {
            shared.record(status, size);
        } else {
            library.record(status, size);
        }
        let name = format!("{}.{}", r.unit, r.name);
        let location = addr.map_or_else(|| "--------".into(), |a| format!("{a:08X}"));
        let selected_here = selectors.iter().any(|s| {
            name.to_ascii_lowercase().contains(&s.to_ascii_lowercase())
                || addr.is_some_and(|a| {
                    u32::from_str_radix(s.trim_start_matches("0x").trim_start_matches('$'), 16)
                        == Ok(a)
                })
        });
        if selected_here || (selectors.is_empty() && verbose) {
            selected += 1;
            println!(
                "{location}  {:08X}  {size:5}  {status:12}  {name}",
                r.span.start
            );
        }
    }
    ensure!(
        selectors.is_empty() || selected > 0,
        "No matching program routines"
    );
    println!(
        "{:26} {:>6} {:>9} {:>9} {:>6} {:>7} {:>7} {:>18} {:>7}",
        "Unit", "Raw", "Relinked", "Conflict", "Stubs", "Other", "Total", "Candidate bytes", "%"
    );
    for (name, c) in counts {
        c.print(name);
    }
    local.print("program");
    shared.print("shared");
    project.print("project");
    library.print("libraries");
    linked.print("linked");
    for (label, ranges) in [("project", project_ranges), ("linked", covered)] {
        let bytes: u64 = intervals::merge(ranges)?
            .into_iter()
            .map(|(a, b)| u64::from(b - a))
            .sum();
        println!(
            "Original CODE covered by {label} candidates   {bytes}/{} ({:.2}%)",
            section.virtual_size,
            100. * bytes as f64 / section.virtual_size as f64
        );
    }
    if !published.is_empty() {
        println!(
            "Original program form methods (published)   {}/{} candidates",
            published.intersection(&hits).count(),
            published.len()
        );
    }
    println!("{}", whole_file(&native_bytes, &image));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const BASE: u32 = 0x401000;

    #[test]
    fn shared_declarations_do_not_claim_vendor_code() -> Result<()> {
        let root = std::env::temp_dir().join(format!("pasmatch-discovery-{}", std::process::id()));
        for dir in ["shared", "private", "vendor/nested", "raw"] {
            fs::create_dir_all(root.join(dir))?;
        }
        fs::write(
            root.join("project.toml"),
            r#"
            [compiler]
            vendor_sources = ["vendor"]
            raw_vendor_sources = ["raw"]
            [programs.tool]
            entry = "private/Tool.dpr"
            binary = "tool.exe"
            units = ["shared"]
        "#,
        )?;
        for path in [
            "shared/Audio.pas",
            "vendor/nested/audio.pas",
            "shared/Text.pas",
            "raw/Text.pas",
            "shared/Game.pas",
            "private/Text.pas",
        ] {
            fs::write(root.join(path), "")?;
        }
        let config = ProjectConfig::read(&root)?;
        let sources = Sources::load(&root, &config.programs["tool"], &root.join("private"))?;
        assert_eq!(sources.shared, HashSet::from(["game".into()]));
        assert_eq!(sources.local, HashSet::from(["tool".into(), "text".into()]));
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn whole_file_counts_same_offsets_and_unpaired_tails() {
        assert_eq!(whole_file(b"abc", b"abc"), "Whole file   3 bytes identical");
        for (original, rebuilt) in [(b"abc".as_slice(), b"adce".as_slice()), (b"adce", b"abc")] {
            let summary = whole_file(original, rebuilt);
            assert!(summary.contains("2/4 identical bytes (50.00000%), 2 differing"));
        }
        assert!(whole_file(b"abc", b"xabc").contains("0/4 identical bytes"));
    }

    #[test]
    fn import_identity_survives_relinking_but_distinguishes_exports() -> Result<()> {
        use crate::native::image::ImportName;
        let thunk = |dll: &str, name: &str, cell: u32| {
            let mut data = vec![0xff, 0x25];
            data.extend(cell.to_le_bytes());
            let mut image = Image::fixture(BASE, data, vec![BASE + 2]);
            image.imports.insert(
                cell,
                Import {
                    dll: dll.into(),
                    name: ImportName::Name(name.into()),
                },
            );
            image
        };
        let built = thunk("Forms.dll", "Draw", BASE + 16);
        let s = span(&built, 0, 6)?;
        let other = thunk("forms.DLL", "Draw", BASE + 32);
        assert_eq!(
            anchors(&built, &other, &MapSymbols::default()).unique(BASE),
            Some(BASE)
        );
        assert_eq!(s.compare(&other, BASE), Some(vec![(BASE + 16, BASE + 32)]));
        for target in [
            thunk("forms.dll", "draw", BASE + 16),
            thunk("other.dll", "Draw", BASE + 16),
        ] {
            assert!(s.compare(&target, BASE).is_none());
            assert_eq!(
                anchors(&built, &target, &MapSymbols::default()).unique(BASE),
                None
            );
        }
        Ok(())
    }

    #[test]
    fn tiny_dispatch_entries_require_a_matching_class_and_dynamic_id() {
        let table = |size: u32, id: u16, offset: u32| {
            let mut data = vec![0; 160];
            for (index, value) in [
                (0, BASE + 76),
                (28, BASE + 88),
                (32, BASE + 80),
                (36, size),
                (44, BASE + offset),
                (92, BASE + offset + 4),
            ] {
                data[index..index + 4].copy_from_slice(&value.to_le_bytes());
            }
            data[80..86].copy_from_slice(b"\x05TView");
            data[88..90].copy_from_slice(&1u16.to_le_bytes());
            data[90..92].copy_from_slice(&id.to_le_bytes());
            Image::fixture(BASE, data, vec![BASE, BASE + 28, BASE + 44, BASE + 92])
        };
        let mut symbols = MapSymbols::default();
        symbols.names.insert(BASE + 100, "Destroy".into());
        symbols.names.insert(BASE + 104, "Paint".into());
        let built = table(32, 15, 100);
        let links = anchors(&built, &table(32, 15, 116), &symbols);
        assert_eq!(links.unique(BASE + 100), Some(BASE + 116));
        assert_eq!(links.unique(BASE + 104), Some(BASE + 120));
        assert_eq!(
            anchors(&built, &table(32, 16, 116), &symbols).unique(BASE + 104),
            None
        );
        assert_eq!(
            anchors(&built, &table(36, 15, 116), &symbols).unique(BASE + 100),
            None
        );
        let mut truncated = table(32, 15, 116);
        truncated.relocations.pop();
        assert_eq!(
            anchors(&built, &truncated, &symbols).unique(BASE + 104),
            None
        );
    }

    #[test]
    fn only_accepted_spans_contribute_candidate_bytes() {
        let mut counts = Counts::default();
        for (verdict, size) in [
            ("raw", 7),
            ("relinked", 8),
            ("stub", 4),
            ("conflict", 12),
            ("different", 3),
        ] {
            counts.record(verdict, size);
        }
        assert_eq!((counts.found, counts.bytes), (15, 34));
    }

    fn span(image: &Image, offset: u32, end: u32) -> Result<Span<'_>> {
        Span::new(
            image,
            BASE + offset,
            BASE + end,
            &Decoder::new()?,
            &MapSymbols::default(),
        )
    }

    fn routine(image: &Image, start: u32, end: u32) -> Result<Routine<'_>> {
        Ok(Routine {
            unit: "Test",
            name: "routine",
            span: span(image, start, end)?,
            stub: false,
            known: None,
            hit: None,
        })
    }

    fn call(code: &mut [u8], site: usize, target: usize) {
        code[site] = 0xe8;
        let disp = (target as i32 - site as i32 - 5).to_le_bytes();
        code[site + 1..site + 5].copy_from_slice(&disp);
    }

    #[test]
    fn cleanup_requires_both_startup_pairs_and_a_call_to_the_cleanup_routine() -> Result<()> {
        const NATIVE: u32 = BASE + 0x1000;
        let program = |base: u32| {
            let mut code = vec![0xc3; 68];
            // mov eax, startup; call SysInit.@InitExe
            code[0] = 0xb8;
            code[1..5].copy_from_slice(&(base + 16).to_le_bytes());
            call(&mut code, 5, 12);
            // The cleanup unit is followed by a unit with only entry points.
            let header = [2, base + 24];
            let cleanup = [base + 52, base + 44];
            let middle = [base + 60, base + 56];
            let words = header.into_iter().chain(cleanup).chain(middle);
            for (slot, word) in code[16..40].as_chunks_mut::<4>().0.iter_mut().zip(words) {
                slot.copy_from_slice(&word.to_le_bytes());
            }
            call(&mut code, 44, 40);
            code
        };
        let map = MapFile {
            symbols: vec![Symbol {
                name: "SysInit.@InitExe".into(),
                address: BASE + 12,
                section: 1,
            }],
            contributions: vec![
                (BASE + 40, BASE + 56, "Test".into()),
                (BASE + 56, BASE + 64, "Middle".into()),
                (BASE + 64, BASE + 68, "Next".into()),
            ],
            storage: vec![],
        };
        let mut symbols = MapSymbols::default();
        symbols.names.insert(BASE + 52, "Test.init".into());
        symbols.names.insert(BASE + 60, "Middle.init".into());
        let decoder = Decoder::new()?;
        let check = |compiled, original| -> Result<Option<u32>> {
            let built = Image::fixture(BASE, compiled, vec![]);
            let native = Image::fixture(NATIVE, original, vec![]);
            let mut routines = [routine(&built, 40, 44)?, routine(&built, 64, 68)?];
            routines[1].unit = "Next";
            let mut links = Links::default();
            links.add((BASE + 12, NATIVE + 12));
            routines[1].accept(NATIVE + 64, &native, &mut links);
            match_cleanup_units(
                &built,
                &native,
                &map,
                &decoder,
                &symbols,
                &mut routines,
                &mut links,
            )?;
            assert_eq!(links.unique(BASE + 64), Some(NATIVE + 64));
            assert_eq!(
                links.unique(BASE + 40),
                routines[0].hit.as_ref().map(|h| h.0)
            );
            Ok(links.unique(BASE + 40))
        };
        assert_eq!(check(program(BASE), program(NATIVE))?, Some(NATIVE + 40));
        // A missing startup call, wrong entry in either unit, or changed body
        // breaks the chain, even though the next unit remains a valid anchor.
        for offset in [5, 6, 24, 28, 32, 36, 40, 52, 56, 60] {
            let mut original = program(NATIVE);
            original[offset] ^= 1;
            assert_eq!(check(program(BASE), original)?, None, "native +{offset}");
            let mut compiled = program(BASE);
            compiled[offset] ^= 1;
            assert_eq!(check(compiled, program(NATIVE))?, None, "built +{offset}");
        }
        // Even identical finalizers are insufficient if they call another helper.
        let mut built = program(BASE);
        let mut native = program(NATIVE);
        call(&mut native, 44, 12);
        assert_eq!(check(program(BASE), native.clone())?, None);
        call(&mut built, 44, 12);
        assert_eq!(check(built, native)?, None);
        Ok(())
    }

    #[test]
    fn one_neighbor_requires_a_bound_reference_or_a_full_literal_window() -> Result<()> {
        let mut code = vec![0xc3; 32];
        call(&mut code, 0, 24);
        let built = Image::fixture(BASE, code.clone(), vec![]);
        call(&mut code, 0, 28);
        let native = Image::fixture(BASE, code, vec![]);
        let mut routines = [
            routine(&built, 0, 8)?,
            routine(&built, 8, 12)?,
            routine(&built, 12, 24)?,
        ];
        let mut links = Links::default();
        routines[1].accept(BASE + 8, &native, &mut links);
        assert!(match_neighbors(&native, &mut routines, &mut links));
        assert_eq!(
            routines[2].verdict(&native, &links),
            ("raw", Some(BASE + 12))
        );
        assert!(routines[0].hit.is_none());
        links.add((BASE + 24, BASE + 28));
        routines[0].unit = "Other";
        assert!(!match_neighbors(&native, &mut routines, &mut links));
        routines[0].unit = "Test";
        assert!(match_neighbors(&native, &mut routines, &mut links));
        assert_eq!(
            routines[0].verdict(&native, &links),
            ("relinked", Some(BASE))
        );
        Ok(())
    }

    #[test]
    fn conflicting_neighbor_displacements_do_not_select_a_copy() -> Result<()> {
        let image = Image::fixture(BASE, vec![0xc3; 24], vec![]);
        let mut routines = [
            routine(&image, 0, 4)?,
            routine(&image, 4, 16)?,
            routine(&image, 16, 20)?,
        ];
        let mut links = Links::default();
        routines[0].accept(BASE, &image, &mut links);
        routines[2].accept(BASE + 20, &image, &mut links);
        assert!(!match_neighbors(&image, &mut routines, &mut links));
        assert!(!links.forward.contains_key(&(BASE + 4)));
        assert!(routines[1].hit.is_none());
        Ok(())
    }

    #[test]
    fn callers_must_be_unique_in_both_directions_and_agree_on_all_references() -> Result<()> {
        let callers = |second: u32| {
            let mut code = vec![0xc3; 28];
            for (start, literal) in [(0, 0x500000), (12, second)] {
                call(&mut code, start, 24);
                code[start + 5] = 0x68;
                code[start + 6..start + 10].copy_from_slice(&literal.to_le_bytes());
            }
            Image::fixture(BASE, code, vec![BASE + 6, BASE + 18])
        };
        let built = callers(0x500000);
        let native = callers(0x600000);
        let sites = reference_sites(&native, BASE, native.read(BASE, 28));
        let mut routines = [routine(&built, 0, 12)?, routine(&built, 12, 24)?];
        let mut links = Links::default();
        links.add((BASE + 24, BASE + 24));
        // The known callee has two indistinguishable callers.
        assert!(!match_callers(
            &native,
            &mut routines[..1],
            &mut links,
            &sites
        ));
        // An existing binding rules out the second literal. Both rebuilt
        // callers now compete for the same remaining native address.
        links.add((0x700000, 0x600000));
        assert!(!match_callers(&native, &mut routines, &mut links, &sites));
        assert!(routines.iter().all(|r| r.hit.is_none()));
        assert!(match_callers(
            &native,
            &mut routines[..1],
            &mut links,
            &sites
        ));
        assert_eq!(routines[0].verdict(&native, &links), ("raw", Some(BASE)));
        assert_eq!(links.unique(0x500000), Some(0x500000));
        assert_eq!(links.unique(0x700000), Some(0x600000));
        assert!(!match_callers(&native, &mut routines, &mut links, &sites));
        Ok(())
    }

    #[test]
    fn external_calls_and_fixups_can_move_but_operands_and_trailing_bytes_must_match() -> Result<()>
    {
        let built = Image::fixture(
            BASE,
            vec![0x68, 0, 0, 80, 0, 0xe8, 2, 0, 0, 0, 0xc3, 0x90, 0xc3],
            vec![BASE + 1],
        );
        let s = span(&built, 0, 12)?;
        let mut bytes = vec![0x68, 0, 0, 96, 0, 0xe8, 3, 0, 0, 0, 0xc3, 0x90, 0x90, 0xc3];
        let target = Image::fixture(BASE, bytes.clone(), vec![BASE + 1]);
        assert_eq!(
            s.compare(&target, BASE),
            Some(vec![(0x500000, 0x600000), (BASE + 12, BASE + 13)])
        );
        assert!(
            s.compare(&Image::fixture(BASE, bytes.clone(), vec![]), BASE)
                .is_none()
        );
        bytes[11] = 0;
        assert!(
            s.compare(&Image::fixture(BASE, bytes, vec![BASE + 1]), BASE)
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn internal_jumps_and_pointers_cannot_change_target() -> Result<()> {
        let bytes = vec![0xe9, 5, 0, 0, 0, 0x68, 10, 16, 64, 0, 0xc3, 0xc3];
        let image = Image::fixture(BASE, bytes.clone(), vec![BASE + 6]);
        for offset in [1, 6] {
            let mut changed = bytes.clone();
            changed[offset] += 1;
            assert!(
                span(&image, 0, 12)?
                    .compare(&Image::fixture(BASE, changed, vec![BASE + 6]), BASE)
                    .is_none()
            );
        }
        Ok(())
    }

    #[test]
    fn contradictory_reference_to_a_stub_rejects_the_caller() -> Result<()> {
        let image = Image::fixture(BASE, vec![0xe8, 1, 0, 0, 0, 0xc3, 0xc3, 0xc3], vec![]);
        let target = Image::fixture(BASE, vec![0xe8, 2, 0, 0, 0, 0xc3, 0xc3, 0xc3], vec![]);
        let mut routines = [
            Routine {
                unit: "Test",
                name: "start",
                span: span(&image, 0, 6)?,
                stub: false,
                known: Some(BASE),
                hit: None,
            },
            Routine {
                unit: "Test",
                name: "Click",
                span: span(&image, 6, 7)?,
                stub: true,
                known: Some(BASE + 6),
                hit: None,
            },
        ];
        let links = discover(&target, &mut routines, target.read(BASE, 8), BASE);
        assert_eq!(routines[0].verdict(&target, &links).0, "conflict");
        assert_eq!(routines[1].verdict(&target, &links).0, "stub");
        Ok(())
    }

    #[test]
    fn a_callee_found_by_reference_can_bound_an_unreferenced_gap() -> Result<()> {
        let image = Image::fixture(BASE, vec![0xe8, 2, 0, 0, 0, 0xc3, 0xc3, 0xc3], vec![]);
        let mut routines = Vec::new();
        for (start, end) in [(0, 6), (6, 7), (7, 8)] {
            routines.push(Routine {
                unit: "Test",
                name: "routine",
                span: span(&image, start, end)?,
                stub: false,
                known: (start == 0).then_some(BASE),
                hit: None,
            });
        }
        let links = discover(&image, &mut routines, image.read(BASE, 8), BASE);
        assert_eq!(routines[1].verdict(&image, &links), ("raw", Some(BASE + 6)));
        Ok(())
    }

    #[test]
    fn tiny_unreferenced_body_needs_matching_neighbors_in_one_unit() -> Result<()> {
        let image = Image::fixture(BASE, vec![0xc3, 0x40, 0xc3, 0xc3], vec![]);
        for (opcode, status) in [(0x40, "raw"), (0x41, "unlocated")] {
            let target = Image::fixture(BASE, vec![0xc3, opcode, 0xc3, 0xc3], vec![]);
            let mut routines = [
                Routine {
                    unit: "Test",
                    name: "start",
                    span: span(&image, 0, 1)?,
                    stub: false,
                    known: Some(BASE),
                    hit: None,
                },
                Routine {
                    unit: "Test",
                    name: "increment",
                    span: span(&image, 1, 3)?,
                    stub: false,
                    known: None,
                    hit: None,
                },
                Routine {
                    unit: "Test",
                    name: "Click",
                    span: span(&image, 3, 4)?,
                    stub: false,
                    known: Some(BASE + 3),
                    hit: None,
                },
            ];
            let links = discover(&target, &mut routines, target.read(BASE, 4), BASE);
            assert_eq!(routines[1].verdict(&target, &links).0, status);
        }
        Ok(())
    }
}
