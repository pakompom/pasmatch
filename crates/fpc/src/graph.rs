//! Relate private smartlink objects through bounded layouts and independent relocation witnesses.
use super::*;
mod interval;
pub(super) use interval::{ReviewedObjects, verified_initializer};

pub(super) fn family(name: &str) -> Option<&str> {
    if !name.starts_with("RTTI_$") && !name.starts_with("INIT_$") {
        return None;
    }
    let (family, ordinal) = name.rsplit_once("_$$_DEF")?;
    definition_number(ordinal).map(|_| family)
}

fn definition_number(ordinal: &str) -> Option<i64> {
    if ordinal.is_empty() || !ordinal.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    ordinal.parse::<u32>().ok().map(i64::from)
}

#[derive(Default)]
pub(super) struct Addresses(BTreeMap<String, Binding>);

struct Binding {
    address: u32,
    size: u32,
    // A sole caller may establish a binding for other callers but never for itself.
    excluded: BTreeSet<Location>,
}

impl Addresses {
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }
    pub(super) fn independent(&self, name: &str) -> Option<(u32, u32)> {
        let b = self.0.get(name)?;
        b.excluded.is_empty().then_some((b.address, b.size))
    }
    fn ranges(&self) -> impl Iterator<Item = (u32, u32, &str)> {
        self.0
            .iter()
            .map(|(name, b)| (b.address, b.size, name.as_str()))
    }
    pub(super) fn target(
        &self,
        pair: &Pair,
        symbol: &Symbol,
        addend: u32,
        ins: Option<(&Instruction, u32)>,
    ) -> Option<u32> {
        let symbol = object_at(pair.built, symbol)?;
        if let Some(alias) = pair.bindings.aliases.get(&symbol.name.to_ascii_uppercase()) {
            let alias = alias.as_ref()?;
            return reference(
                pair.native.address(alias.location),
                alias.extent?,
                addend,
                ins,
            );
        }
        let b = self.0.get(&symbol.name)?;
        if pair.n.location.is_some_and(|n| b.excluded.contains(&n))
            || symbol.size != 0 && symbol.size != b.size
        {
            return None;
        }
        reference(b.address, b.size, addend, ins)
    }
}

fn reference(base: u32, size: u32, addend: u32, ins: Option<(&Instruction, u32)>) -> Option<u32> {
    if addend < size {
        return base.checked_add(addend);
    }
    // The additive constant is part of the object's relocation. An indexed
    // x86 memory displacement may encode a Pascal array's signed origin bias.
    let (i, field) = ins?;
    let bias = (addend as i32).checked_neg()?;
    (bias > 0
        && i.disp_size == 4
        && u32::from(i.disp_offset) == field
        && i.operands.iter().any(|o| {
            matches!(o.op_type, X86OperandType::Mem(m)
            if m.segment().0==0 && (m.base().0!=0 || m.index().0!=0))
        }))
    .then(|| base.checked_sub(bias as u32))?
}

fn object_at<'a>(image: &'a Image, s: &'a Symbol) -> Option<&'a Symbol> {
    if s.undefined {
        return matches!(s.kind, sym::STT_NOTYPE | sym::STT_OBJECT).then_some(s);
    }
    if s.kind == sym::STT_OBJECT && !s.name.is_empty() {
        return Some(s);
    }
    if s.kind != sym::STT_SECTION {
        return None;
    }
    let mut objects = image
        .aliases(s.location?)
        .filter(|o| o.kind == sym::STT_OBJECT && o.size > 0);
    let first = objects.next()?;
    objects
        .all(|o| o.name == first.name && o.size == first.size)
        .then_some(first)
}

#[derive(Clone, Copy)]
pub(super) struct Object<'a> {
    pub(super) image: &'a Image,
    pub(super) symbol: &'a Symbol,
    pub(super) start: Location,
}
pub(super) type Definitions<'a> = BTreeMap<&'a str, Object<'a>>;

fn definitions(images: &[Image]) -> Definitions<'_> {
    let mut entries = BTreeMap::new();
    for image in images.iter().filter(|i| i.relocatable) {
        for s in &image.symbols {
            let Some(start) = s.location else { continue };
            if s.kind != sym::STT_OBJECT
                || s.name.is_empty()
                || numbered_literal(&s.name)
                || s.name.starts_with('.')
            {
                continue;
            }
            let definition = (s.size > 0 && image.data(start)).then_some(Object {
                image,
                symbol: s,
                start,
            });
            entries
                .entry(s.name.as_str())
                .and_modify(|old| *old = None)
                .or_insert(definition);
        }
    }
    entries
        .into_iter()
        .filter_map(|(k, v)| Some((k, v?)))
        .collect()
}

impl Object<'_> {
    pub(super) fn fits(&self, native: &Image, loc: Location) -> bool {
        let align = self.image.alignment(self.start).max(1);
        let size = self.symbol.size;
        native.data(loc)
            && self.image.readonly_data(self.start) == native.readonly_data(loc)
            && self.image.writable_storage(self.start, true) == native.writable_storage(loc, true)
            && u64::from(native.address(loc)).is_multiple_of(align)
            && loc
                .1
                .checked_add(size)
                .is_some_and(|end| end <= native.section(loc).1)
            && !native.has_fixup(loc, size)
    }
    fn visible_extent(&self, native: &Image, loc: Location) -> bool {
        native.aliases(loc).any(|s| {
            s.kind == sym::STT_OBJECT
                && s.size == self.symbol.size
                && (self.symbol.name == s.name
                    || family(&self.symbol.name).is_some_and(|f| family(&s.name) == Some(f)))
        })
    }
}

fn named_object(context: &Bindings, obj: Object<'_>) -> Option<Location> {
    let dest = context.named(&obj.symbol.name)?;
    (obj.fits(context.native, dest) && obj.visible_extent(context.native, dest)).then_some(dest)
}

// Keep the companion independent of the native image: first apply each object's
// relocation to the companion, then use the corresponding field in the native
// parent to propose its child. Never treat an ELF ordinal as a stable identity.
fn edges<'a>(
    context: &Bindings,
    defs: &Definitions<'a>,
    obj: Object<'a>,
    dest: Location,
) -> Option<Vec<(&'a str, Location)>> {
    let native = context.native;
    if !obj.fits(native, dest) {
        return None;
    }
    if obj.image.writable_storage(obj.start, true) {
        return Some(Vec::new());
    }
    let input = relocations::Initializer::read(obj.image, obj.start, obj.symbol.size)?;
    let linked = context.linked;
    let companion = linked.and_then(|i| Some((i, *i.names.get(&obj.symbol.name)?.as_ref()?)));
    if let Some((link, at)) = companion {
        if link.has_fixup(at, obj.symbol.size) {
            return None;
        }
        input.verify(link.read(at, obj.symbol.size)?, |_, _| Some(()))?;
    }
    let mut out = Vec::new();
    input.verify(native.read(dest, obj.symbol.size)?, |f, ptr| {
        let target = object_at(obj.image, f.symbol).unwrap_or(f.symbol);
        if let Some((link, at)) = companion {
            let got = word(link.read((at.0, at.1.checked_add(f.offset as u32)?), 4)?);
            if let Some(t) = link.names.get(&target.name).copied().flatten()
                && link.address(t).wrapping_add(f.addend) != got
            {
                return None;
            }
        }
        if let Some(t) = context.named(&target.name) {
            return (native.address(t).wrapping_add(f.addend) == ptr).then_some(());
        }
        if let Some((address, size)) = context.objects.independent(&target.name) {
            return (f.addend < size && address.checked_add(f.addend)? == ptr).then_some(());
        }
        if target.location.is_some_and(|b| {
            native.location(ptr).is_some_and(|n| {
                equal_literal(
                    obj.image,
                    (b.0, b.1.wrapping_add(f.addend)),
                    native,
                    n,
                    None,
                )
            })
        }) {
            return Some(());
        }
        let (&name, t) = defs.get_key_value(target.name.as_str())?;
        if f.addend >= t.symbol.size {
            return None;
        }
        if context.aliases.contains_key(&name.to_ascii_uppercase()) {
            return None;
        }
        let original = native.location(ptr.checked_sub(f.addend)?)?;
        if !t.fits(native, original) {
            return None;
        }
        out.push((name, original));
        Some(())
    })?;
    Some(out)
}

// Require a one-to-one mapping throughout a rooted graph, including cycles.
// Pending child records must verify completely before any address is published.
fn rooted<'a>(
    context: &Bindings,
    defs: &Definitions<'a>,
    root: Object<'a>,
    dest: Location,
    placements: &BTreeMap<&str, Location>,
) -> Option<BTreeMap<&'a str, Location>> {
    let mut pending = edges(context, defs, root, dest)?;
    let mut found = BTreeMap::new();
    let mut occupied = BTreeMap::new();
    while let Some((name, n)) = pending.pop() {
        let o = defs[name];
        if let Some(old) = found.insert(name, n) {
            if old != n {
                return None;
            }
            continue;
        }
        if occupied.insert(n, name).is_some() || placements.get(name).is_some_and(|&p| p != n) {
            return None;
        }
        if family(name).is_some() {
            if !o.visible_extent(context.native, n) {
                return None;
            }
        } else if objects::overlaps_named_data(context.native, n, o.symbol.size) {
            return None;
        }
        // Uninitialized records with the same size may swap positions in a
        // registration list. Their independently delimited slot disambiguates them.
        if o.image.writable_storage(o.start, true) && placements.get(name) != Some(&n) {
            return None;
        }
        pending.extend(edges(context, defs, o, n)?);
    }
    let mut intervals: Vec<_> = found
        .iter()
        .map(|(&name, &n)| (context.native.address(n), defs[name].symbol.size))
        .collect();
    intervals.sort_unstable();
    if intervals
        .windows(2)
        .any(|p| u64::from(p[0].0) + u64::from(p[0].1) > u64::from(p[1].0))
    {
        return None;
    }
    Some(found)
}

fn overlapping<'a>(ranges: &mut [(u32, u32, &'a str)]) -> BTreeSet<&'a str> {
    let mut excluded = BTreeSet::new();
    ranges.sort_unstable();
    for (i, &(addr, size, name)) in ranges.iter().enumerate() {
        let end = u64::from(addr) + u64::from(size);
        for &(next, other_size, other) in &ranges[i + 1..] {
            if u64::from(next) >= end {
                break;
            }
            if other != name || next != addr || size != other_size {
                excluded.insert(other);
                excluded.insert(name);
            }
        }
    }
    excluded
}

impl Bindings<'_> {
    // A reviewed root reserves the same native extent as a discovered object.
    // String aliases to exported names have bounds in the native symbol table.
    fn occupied(&self) -> impl Iterator<Item = (u32, u32, &str)> {
        self.objects
            .ranges()
            .chain(self.aliases.iter().filter_map(|(name, alias)| {
                let a = alias.as_ref()?;
                Some((self.native.address(a.location), a.extent?, name.as_str()))
            }))
    }
    /// A name may have several proposed destinations. Keep all candidates
    /// during overlap checks so ambiguity cannot make another name look unique.
    fn accept(&mut self, defs: &Definitions, candidates: Candidates) {
        let mut ranges: Vec<_> = self.occupied().collect();
        for (&name, slots) in &candidates {
            ranges.extend(
                slots
                    .iter()
                    .map(|&n| (self.native.address(n), defs[name].symbol.size, name)),
            );
        }
        let rejected: BTreeSet<String> = overlapping(&mut ranges)
            .into_iter()
            .map(str::to_owned)
            .collect();
        for (name, slots) in candidates {
            if slots.len() == 1
                && !rejected.contains(name)
                && !self.aliases.contains_key(&name.to_ascii_uppercase())
            {
                let address = self.native.address(*slots.first().unwrap());
                self.objects
                    .0
                    .entry(name.to_owned())
                    .or_insert_with(|| Binding {
                        address,
                        size: defs[name].symbol.size,
                        excluded: BTreeSet::new(),
                    });
            }
        }
    }
}
pub(super) type Candidates<'a> = BTreeMap<&'a str, BTreeSet<Location>>;

fn data_graph<'a>(
    context: &Bindings,
    images: &'a [Image],
    defs: &Definitions<'a>,
    layout: &BTreeMap<&str, Location>,
    proposals: &mut Candidates<'a>,
    decoder: &Decoder,
) -> Result<()> {
    let mut originals = BTreeMap::<(&str, u32), BTreeSet<Location>>::new();
    for s in &context.native.symbols {
        if let Some(f) = family(&s.name)
            && let Some(n) = s.location
            && s.size > 0
            && s.kind == sym::STT_OBJECT
        {
            originals.entry((f, s.size)).or_default().insert(n);
        }
    }
    let mut alternatives = BTreeMap::<_, Vec<_>>::new();
    for (&name, &obj) in defs {
        if let Some(n) = named_object(context, obj) {
            if let Some(found) = rooted(context, defs, obj, n, layout) {
                for (child, pos) in found {
                    proposals.entry(child).or_default().insert(pos);
                }
            }
        } else if let Some(f) = family(name)
            && let Some(candidates) = originals.get(&(f, obj.symbol.size))
        {
            for &n in candidates {
                if edges(context, defs, obj, n).is_some_and(|v| v.is_empty()) {
                    alternatives.entry(name).or_default().push(n);
                }
            }
        }
    }
    let mut counts = BTreeMap::new();
    for slots in alternatives.values() {
        for n in slots {
            *counts.entry(*n).or_insert(0usize) += 1;
        }
    }
    for (name, slot) in owned_records(context, images, defs, &alternatives, layout, decoder)? {
        proposals.entry(name).or_default().insert(slot);
    }
    for (name, slots) in alternatives {
        if let [n] = slots.as_slice()
            && counts[n] == 1
        {
            proposals.entry(name).or_default().insert(*n);
        }
    }
    Ok(())
}

struct Caller<'a> {
    // Include contradictory targets from otherwise byte-identical bodies even
    // when a different operand in the same caller lacks a binding.
    sites: Vec<(&'a str, u32)>,
    witness: bool,
}

fn caller<'a>(
    pair: &Pair<'_>,
    defs: &Definitions<'a>,
    layout: &BTreeMap<&str, Location>,
    decoder: &Decoder,
) -> Option<Caller<'a>> {
    let b = pair.b.location?;
    let n = pair.n.location?;
    if pair.b.size != pair.n.size
        || pair.b.name != pair.n.name
        || !pair.built.relocatable
        || pair.native.has_fixup(n, pair.n.size)
    {
        return None;
    }
    let end = (b.0, b.1.checked_add(pair.b.size)?);
    let rels = || pair.built.relocations.range(b..end);
    if !rels().any(|(_, r)| {
        r.r_type == R_386_32
            && object_at(pair.built, &pair.built.symbols[r.r_sym]).is_some_and(|o| {
                defs.contains_key(o.name.as_str()) && pair.bindings.named(&o.name).is_none()
            })
    }) || pair
        .built
        .relocations
        .range((b.0, b.1.saturating_sub(3))..b)
        .next()
        .is_some()
    {
        return None;
    }
    let src = pair.built.read(b, pair.b.size)?;
    let dst = pair.native.read(n, pair.n.size)?;
    let code = decoder.decode_prefix(0, src).ok()?;
    let mut prev = 0;
    let mut sites = Vec::new();
    let mut witness = true;
    for (&(_, at), r) in rels() {
        let off = (at - b.1) as usize;
        if off < prev
            || !matches!(r.r_type, R_386_PC32 | R_386_PLT32 | R_386_32)
            || off + 4 > src.len()
            || src[prev..off] != dst[prev..off]
        {
            return None;
        }
        prev = off + 4;
        let mut addend = r.r_addend.map_or_else(|| word(&src[off..]), |v| v as u32);
        let mut target = word(&dst[off..]);
        if r.r_type != R_386_32 {
            addend = addend.wrapping_add(4);
            target = target
                .wrapping_add(pair.native.address(n))
                .wrapping_add(off as u32 + 4)
        }
        let ins = code
            .get(code.partition_point(|i| i.end() <= off as u32))
            .and_then(|i| {
                let field = (off as u32).checked_sub(i.address)?;
                (i.end() >= off as u32 + 4
                    && (i.disp_size == 4 && u32::from(i.disp_offset) == field
                        || address_immediate(i) && u32::from(i.imm_offset) == field))
                    .then_some((i, field))
            });
        if let Some(known) = pair.rel_target(r, addend, target, ins) {
            witness &= known;
            continue;
        }
        let reference = || {
            if r.r_type != R_386_32 || ins.is_none() {
                return None;
            }
            let var = object_at(pair.built, &pair.built.symbols[r.r_sym])?;
            let (&name, obj) = defs.get_key_value(var.name.as_str())?;
            if addend >= obj.symbol.size
                || pair
                    .bindings
                    .aliases
                    .contains_key(&name.to_ascii_uppercase())
            {
                return None;
            }
            let address = target.checked_sub(addend)?;
            let original = pair.native.location(address)?;
            if !obj.fits(pair.native, original) {
                return None;
            }
            if family(name).is_some() {
                if !obj.visible_extent(pair.native, original) {
                    return None;
                }
            } else if objects::overlaps_named_data(pair.native, original, obj.symbol.size) {
                return None;
            }
            if !edges(pair.bindings, defs, *obj, original)?.is_empty() {
                return None;
            }
            Some((name, address))
        };
        if let Some(site) = reference() {
            sites.push(site)
        } else {
            witness = false
        }
    }
    if src[prev..] != dst[prev..] || sites.is_empty() {
        return None;
    }
    // Only one unknown object per witness, unless every private operand has
    // a separately predicted position between bound layout anchors.
    witness &= sites.iter().all(|s| *s == sites[0])
        || sites.iter().all(|(name, address)| {
            layout
                .get(name)
                .is_some_and(|n| pair.native.address(*n) == *address)
        });
    Some(Caller { sites, witness })
}

fn callers(
    context: &mut Bindings,
    images: &[Image],
    defs: &Definitions,
    named: &discovery::NamedPairs,
    layout: &BTreeMap<&str, Location>,
    decoder: &Decoder,
) {
    let mut observed = BTreeMap::<&str, BTreeMap<u32, BTreeSet<Location>>>::new();
    for (&n, choices) in named {
        if choices.len() != 1 {
            continue;
        }
        let &(index, b) = choices.first().unwrap();
        let image = &images[index];
        let pair = Pair {
            built: image,
            b: &image.symbols[image.functions[&b]],
            native: context.native,
            n: &context.native.symbols[context.native.functions[&n]],
            bindings: context,
        };
        if let Some(c) = caller(&pair, defs, layout, decoder) {
            for (name, address) in c.sites {
                let sites = observed
                    .entry(name)
                    .or_default()
                    .entry(address)
                    .or_default();
                if c.witness {
                    sites.insert(n);
                }
            }
        }
    }
    let mut ranges: Vec<_> = context.occupied().collect();
    for (&name, slots) in &observed {
        for &address in slots.keys() {
            ranges.push((address, defs[name].symbol.size, name));
        }
    }
    let excluded: BTreeSet<String> = overlapping(&mut ranges)
        .into_iter()
        .map(str::to_owned)
        .collect();
    for (name, slots) in observed {
        if excluded.contains(name) || slots.len() != 1 || context.objects.0.contains_key(name) {
            continue;
        }
        let (address, witnesses) = slots.into_iter().next().unwrap();
        let placed = layout.get(name).map(|p| context.native.address(*p));
        if placed.is_some_and(|p| p != address)
            || witnesses.is_empty()
            || placed.is_none() && witnesses.len() < 2
        {
            continue;
        }
        // Two independent caller bodies agreeing on the same unplaced cell can
        // witness it for other routines; each contributor still needs another
        // two callers when no independently delimited slot corroborates it.
        let excluded_callers = if witnesses.len() <= 1 + usize::from(placed.is_none()) {
            witnesses
        } else {
            BTreeSet::new()
        };
        context.objects.0.insert(
            name.to_owned(),
            Binding {
                address,
                size: defs[name].symbol.size,
                excluded: excluded_callers,
            },
        );
    }
}

pub(super) fn discover(
    context: &mut Bindings,
    images: &[Image],
    named: &discovery::NamedPairs,
    decoder: &Decoder,
) -> Result<()> {
    let defs = definitions(images);
    context.accept(&defs, objects::constant_tables(context.native, &defs));
    let markers = context
        .linked
        .map(|linked| interval::empty_markers(images, linked, context.native))
        .unwrap_or_default();
    loop {
        let before = context.objects.len();
        let layout = interval::scan(context, &defs, &markers);
        let mut proposals = layout.verified;
        data_graph(
            context,
            images,
            &defs,
            &layout.predicted,
            &mut proposals,
            decoder,
        )?;
        context.accept(&defs, proposals);
        if before == context.objects.len() {
            callers(context, images, &defs, named, &layout.predicted, decoder);
            break;
        }
    }
    Ok(())
}

// Compiler-generated type descriptors carry a unit and kind, but their
// ordinal may change. Identify equal immutable records by the full set of
// named owners in each image. Unknown references disqualify the candidate;
// no particular field or displacement in the scored caller selects it.
type Owners<'a, K> = BTreeMap<K, Option<BTreeSet<&'a str>>>;

fn observe<'a, K: Ord>(seen: &mut Owners<'a, K>, key: K, owner: Option<&'a str>) {
    let entry = seen.entry(key).or_insert_with(|| Some(BTreeSet::new()));
    if let (Some(owners), Some(name)) = (entry.as_mut(), owner) {
        owners.insert(name);
    } else {
        *entry = None
    }
}

fn owned_records<'a>(
    context: &Bindings,
    images: &'a [Image],
    defs: &Definitions<'a>,
    choices: &BTreeMap<&'a str, Vec<Location>>,
    layout: &BTreeMap<&str, Location>,
    decoder: &Decoder,
) -> Result<BTreeMap<&'a str, Location>> {
    let native = context.native;
    use std::collections::HashMap;
    let mut originals = HashMap::new();
    let mut locations: BTreeMap<Location, u32> = BTreeMap::new();
    for (&name, slots) in choices {
        for &at in slots {
            locations.insert(at, defs[name].symbol.size);
        }
    }
    if locations.is_empty() || !native.executable {
        return Ok(BTreeMap::new());
    }
    let mut right = Owners::new();
    for (&loc, &size) in &locations {
        let address = native.address(loc);
        if native
            .aliases(loc)
            .any(|s| native.loader_references.contains(&s.name))
        {
            right.insert(loc, None);
        }
        for delta in 0..size {
            if let Some(old) = originals.insert(address + delta, loc)
                && old != loc
            {
                right.insert(old, None);
                right.insert(loc, None);
            }
        }
    }
    let mut left = Owners::new();
    for image in images {
        for (&at, r) in &image.relocations {
            let Some(s) = object_at(image, &image.symbols[r.r_sym]) else {
                continue;
            };
            let Some((&name, _)) = choices.get_key_value(s.name.as_str()) else {
                continue;
            };
            let offset = r
                .r_addend
                .map(|a| a as u32)
                .or_else(|| image.read(at, 4).map(word));
            let owner = (r.r_type == R_386_32
                && offset.is_some_and(|a| a < defs[name].symbol.size))
            .then(|| image.containing_function(at))
            .flatten()
            .map(|f| f.name.as_str());
            observe(&mut left, name, owner);
        }
    }
    let mut operands = BTreeMap::new();
    let mut recognized: BTreeMap<Location, BTreeSet<&str>> = BTreeMap::new();
    for (section, data) in native.program_bytes() {
        for (off, w) in data.windows(4).enumerate() {
            let Some(&loc) = originals.get(&word(w)) else {
                continue;
            };
            let at = (section, off as u32);
            let mut owner = None;
            if let Some(f) = native.containing_function(at) {
                let b = f.location.unwrap();
                if let std::collections::btree_map::Entry::Vacant(slot) = operands.entry(b) {
                    let mut fields = BTreeSet::new();
                    let code = native
                        .read(b, f.size)
                        .context("Unmapped caller of a private object")?;
                    for i in decoder.decode_prefix(b.1, code)? {
                        if address_immediate(&i) {
                            fields.insert(i.address + u32::from(i.imm_offset));
                        }
                        if i.disp_size == 4
                            && i.operands.iter().any(|o| {
                                matches!(o.op_type,
                            X86OperandType::Mem(m) if m.base().0==0 && m.segment().0==0)
                            })
                        {
                            fields.insert(i.address + u32::from(i.disp_offset));
                        }
                    }
                    slot.insert(fields);
                }
                if operands[&b].contains(&at.1) {
                    owner = Some(f.name.as_str());
                }
            }
            if let Some(name) = owner {
                recognized.entry(loc).or_default().insert(name);
            }
            observe(&mut right, loc, owner);
        }
    }
    let mut compatible = BTreeMap::new();
    let mut owners_per_slot = BTreeMap::new();
    for (&name, slots) in choices {
        let Some(Some(owners)) = left.get(name) else {
            continue;
        };
        for &slot in slots
            .iter()
            .filter(|n| right.get(n).and_then(Option::as_ref) == Some(owners))
        {
            *owners_per_slot.entry(slot).or_insert(0usize) += 1;
            compatible
                .entry(name)
                .and_modify(|v| *v = None)
                .or_insert(Some(slot));
        }
    }
    let mut found: BTreeMap<_, _> = compatible
        .into_iter()
        .filter_map(|(name, n)| {
            let n = n?;
            (owners_per_slot[&n] == 1).then_some((name, n))
        })
        .collect();
    // When one routine is the only owner of two otherwise identical records,
    // its own operand would be circular evidence. Independently named peers
    // must predict this assignment through the compiler's ordinal translation.
    fn ordinal(name: &str) -> Option<i64> {
        definition_number(name.rsplit_once("_$$_DEF")?.1)
    }
    // Classify a one-to-one ownership match only with a second source of
    // identity: two independently owned neighbours, a complete complement,
    // or a slot constrained by both ELF section boundaries.
    let mut corroborated = BTreeSet::new();
    let mut groups = BTreeMap::<&[Location], Vec<&str>>::new();
    for (&name, slots) in choices {
        groups.entry(slots).or_default().push(name);
    }
    for (slots, names) in groups {
        if slots.len() >= 2
            && slots.len() == names.len()
            && names.iter().all(|n| found.contains_key(n))
        {
            for &name in &names {
                if names.iter().all(|&other| {
                    other == name
                        || left[name]
                            .as_ref()
                            .unwrap()
                            .is_disjoint(left[other].as_ref().unwrap())
                }) {
                    corroborated.insert(name);
                }
            }
        }
    }
    let mut shifts = BTreeMap::<(&str, i64), Vec<&str>>::new();
    for (&name, &loc) in &found {
        let f = family(name).unwrap();
        let mut nums = native
            .aliases(loc)
            .filter(|n| family(&n.name) == Some(f))
            .filter_map(|s| ordinal(&s.name));
        let Some(value) = nums.next() else { continue };
        if nums.all(|n| n == value) {
            shifts
                .entry((f, value - ordinal(name).unwrap()))
                .or_default()
                .push(name);
        }
    }
    for (&name, slots) in choices {
        let Some(Some(owners)) = left.get(name) else {
            continue;
        };
        let f = family(name).unwrap();
        let num = ordinal(name).unwrap();
        let mut candidates = slots.iter().filter(|loc| {
            if native
                .aliases(**loc)
                .any(|s| native.loader_references.contains(&s.name))
                || recognized.get(loc) != Some(owners)
            {
                return false;
            }
            let Some(value) = native.aliases(**loc).find_map(|s| {
                (family(&s.name) == Some(f))
                    .then(|| ordinal(&s.name))
                    .flatten()
            }) else {
                return false;
            };
            let placed = layout.get(name) == Some(*loc);
            let peers = shifts.get(&(f, value - num));
            // The peer ordinals predict the target without using this
            // caller. An incidental unclassified word can invalidate an
            // ownership-only proof, but cannot change that prediction.
            placed
                || peers.is_some_and(|p| {
                    p.iter()
                        .filter(|&&other| owners.is_disjoint(left[other].as_ref().unwrap()))
                        .take(2)
                        .count()
                        == 2
                })
        });
        if let Some(&n) = candidates.next()
            && candidates.next().is_none()
            && found.get(name).is_none_or(|&old| old == n)
        {
            found.insert(name, n);
            corroborated.insert(name);
        }
    }
    found.retain(|name, _| corroborated.contains(name));
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reviewed_extent_reserves_its_interior_and_rejects_an_unbounded_addend() -> Result<()> {
        let mut input = Image::fixture(&[], &[9, 8, 7, 6, 6, 1], 0);
        let s = input.fixture_symbol("ROOT", sym::STT_OBJECT, (2, 0), 4);
        input.fixture_symbol("SECOND", sym::STT_OBJECT, (2, 4), 2);
        let native = Image::fixture(&[], &[9, 8, 7, 6, 1, 2, 3, 4], 0x1000);
        let mut ctx = Bindings::new(
            &native,
            BTreeMap::from([
                ("ROOT".into(), "0x2000".into()),
                ("SECOND".into(), "0x2003".into()),
            ]),
            std::slice::from_ref(&input),
            None,
        )?;
        input.fixture_symbol("INTERIOR", sym::STT_OBJECT, (2, 0), 1);
        input.fixture_symbol("AFTER", sym::STT_OBJECT, (2, 0), 2);
        input.fixture_symbol("ALTERNATIVES", sym::STT_OBJECT, (2, 0), 1);
        input.fixture_symbol("CONFLICT", sym::STT_OBJECT, (2, 0), 1);
        let defs = definitions(std::slice::from_ref(&input));
        ctx.accept(
            &defs,
            BTreeMap::from([
                ("INTERIOR", BTreeSet::from([(2, 3)])),
                ("AFTER", BTreeSet::from([(2, 4)])),
                ("ALTERNATIVES", BTreeSet::from([(2, 6), (2, 7)])),
                ("CONFLICT", BTreeSet::from([(2, 7)])),
            ]),
        );
        assert_eq!(ctx.objects.independent("ALTERNATIVES"), None);
        assert_eq!(ctx.objects.independent("CONFLICT"), None);
        assert_eq!(ctx.named("SECOND"), None);
        assert_eq!(ctx.objects.independent("INTERIOR"), None);
        assert_eq!(ctx.objects.independent("AFTER"), Some((0x2004, 2)));
        let pair = Pair {
            built: &input,
            b: &input.symbols[s],
            native: &native,
            n: &input.symbols[s],
            bindings: &ctx,
        };
        let rel = Reloc {
            r_sym: s,
            r_type: R_386_32,
            ..Default::default()
        };
        assert_eq!(pair.rel_target(&rel, 3, 0x2003, None), Some(true));
        assert_eq!(pair.rel_target(&rel, 4, 0x2004, None), None);
        Ok(())
    }

    #[test]
    fn private_storage_requires_independent_callers_and_rejects_disagreement() -> Result<()> {
        let name = "U_$UNIT_$$_PRIVATE";
        for (field_values, accepted) in [
            (vec![0xa010], vec![false]),
            (vec![0xa010, 0xa010], vec![false, false]),
            (vec![0xa010, 0xa010, 0xa010], vec![true, true, true]),
            (vec![0xa010, 0xa010, 0xa014], vec![false, false, false]),
        ] {
            let src = [0xa1, 0, 0, 0, 0, 0xc3];
            let mut object = Image::fixture(&src.repeat(field_values.len()), &[0; 32], 0);
            let section = object.fixture_bss_section(".bss.n_U_$UNIT_$$_PRIVATE", 4, 4);
            let var = object.fixture_symbol(name, sym::STT_OBJECT, (section, 0), 4);
            let mut code = Vec::new();
            for &addr in &field_values {
                code.push(0xa1);
                code.extend(u32::to_le_bytes(addr));
                code.push(0xc3);
            }
            let mut native = Image::fixture(&code, &[0; 32], 0x9000);
            native.fixture_storage(".bss", true);
            let mut pairs = discovery::NamedPairs::new();
            for i in 0..field_values.len() {
                let at = (1, i as u32 * 6);
                let label = format!("UNIT_$$_READER{i}");
                object.fixture_symbol(&label, sym::STT_FUNC, at, 6);
                native.fixture_symbol(&label, sym::STT_FUNC, at, 6);
                object.relocations.insert(
                    (1, at.1 + 1),
                    Reloc {
                        r_sym: var,
                        r_type: R_386_32,
                        r_offset: u64::from(at.1 + 1),
                        ..Default::default()
                    },
                );
                pairs.entry(at).or_default().insert((0, at));
            }
            let images = [object];
            let mut context = Bindings::new(&native, BTreeMap::new(), &images, None)?;
            let decoder = Decoder::new()?;
            discover(&mut context, &images, &pairs, &decoder)?;
            for (idx, expected) in accepted.iter().enumerate() {
                let loc = (1, idx as u32 * 6);
                let pair = Pair {
                    built: &images[0],
                    native: &native,
                    b: &images[0].symbols[images[0].functions[&loc]],
                    n: &native.symbols[native.functions[&loc]],
                    bindings: &context,
                };
                assert_eq!(
                    pair.compare(&decoder)?.status == Status::Relocated,
                    *expected
                );
            }
        }
        Ok(())
    }
}
