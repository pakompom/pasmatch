//! Project bounded gaps from the linked companion into the native image.
//! A predicted layout can corroborate a caller. Publishing a constant also
//! requires unique aligned bytes and a verified initializer throughout the gap.
use super::*;

/// Explicit roots may identify repeated mutable leaves through their pointer
/// fields. Preserve object sharing and disjoint extents across every root.
#[derive(Clone, Default)]
pub(crate) struct ReviewedObjects(BTreeMap<Location, (Location, u32)>);

impl ReviewedObjects {
    pub(crate) fn bind(&mut self, left: Location, right: Location, size: u32) -> Option<()> {
        let end = left.1.checked_add(size)?;
        let original_end = right.1.checked_add(size)?;
        if size == 0 {
            return None;
        }
        for (&l, &(r, len)) in &self.0 {
            let overlap = l.0 == left.0 && l.1 < end && left.1 < l.1.checked_add(len)?
                || r.0 == right.0 && r.1 < original_end && right.1 < r.1.checked_add(len)?;
            if overlap && (l, r, len) != (left, right, size) {
                return None;
            }
        }
        self.0.insert(left, (right, size));
        Some(())
    }
}

/// Reviewed address bindings still verify the entire initializer against both
/// the object and its linked companion, including every referenced object.
pub(crate) fn verified_initializer(
    context: &Bindings<'_>,
    image: &Image,
    symbol: &Symbol,
    original: Location,
    reviewed: &mut ReviewedObjects,
) -> bool {
    let mut check = || -> Option<()> {
        let linked = context.linked?;
        let left = linked.names.get(&symbol.name).copied().flatten()?;
        let start = symbol.location?;
        if linked.has_fixup(left, symbol.size)
            || !linked
                .aliases(left)
                .any(|s| s.name == symbol.name && s.kind == symbol.kind && s.size == symbol.size)
        {
            return None;
        }
        let span = Interval {
            linked,
            native: context.native,
            left,
            original,
            len: symbol.size,
        };
        reviewed.bind(left, original, symbol.size)?;
        let input = relocations::Initializer::read(image, start, symbol.size)?;
        let built = linked.read(left, symbol.size)?;
        input.verify_pair(
            built,
            context.native.read(original, symbol.size)?,
            |field, l, n| {
                if numbered_literal(&field.symbol.name)
                    && field
                        .symbol
                        .location
                        .is_some_and(|at| image.writable_storage(at, false))
                {
                    span.reviewed_literal(image, field, (l, n), reviewed)
                } else {
                    span.pointer(context, image, field.symbol, field.addend, l, n)
                }
            },
        )
    };
    check().is_some()
}

struct Interval<'a> {
    linked: &'a Image,
    native: &'a Image,
    left: Location,
    original: Location,
    len: u32,
}

fn c_literal<'a>(image: &'a Image, symbol: &Symbol, addend: u32) -> Option<(&'a [u8], usize)> {
    let at = symbol.location?;
    let (section, size) = image.section(at);
    if !numbered_literal(&symbol.name)
        || image.names.get(&symbol.name) != Some(&Some(at))
        || at.1.checked_add(addend)? != 0
        || !section.starts_with(".data.n_")
        || !section.ends_with(&symbol.name)
        || !image.writable_storage(at, false)
        || image.has_fixup(at, size)
    {
        return None;
    }
    let data = image.read(at, size)?;
    let nul = data.iter().position(|&b| b == 0)?;
    (nul > 0
        && data[..nul]
            .iter()
            .all(|b| b.is_ascii_graphic() || *b == b' ')
        && data[nul..].iter().all(|&b| b == 0))
    .then_some((data, nul))
}

fn unique(bytes: &[u8], value: &[u8]) -> bool {
    !value.is_empty()
        && bytes
            .windows(value.len())
            .filter(|w| *w == value)
            .take(2)
            .count()
            == 1
}

/// Smartlink objects may end with zero fill up to the next input boundary.
/// A short value occurring inside a neighbor or in unaligned padding cannot
/// start this complete input section at that address.
fn unique_section(
    input: Object,
    interval: &Interval,
    at: usize,
    linked: &[u8],
    native: &[u8],
) -> Option<()> {
    let start = input.start;
    let size = input.image.section(start).1;
    let value_size = input.symbol.size;
    if start.1 != 0
        || size < value_size
        || size == 0
        || input
            .image
            .at
            .range((start.0, value_size)..(start.0, size))
            .next()
            .is_some()
        || size > value_size
            && input
                .image
                .has_fixup((start.0, value_size), size - value_size)
    {
        return None;
    }
    let padding = input.image.read((start.0, value_size), size - value_size)?;
    if padding.iter().any(|&c| c != 0) {
        return None;
    }
    for (bytes, base) in [
        (linked, interval.linked.address(interval.left)),
        (native, interval.native.address(interval.original)),
    ] {
        let end = at.checked_add(size as usize)?;
        let needle = bytes.get(at..end)?;
        if needle.get(value_size as usize..)? != padding {
            return None;
        }
        let count = bytes
            .windows(size as usize)
            .enumerate()
            .filter(|(off, w)| {
                (u64::from(base) + *off as u64)
                    .is_multiple_of(input.image.alignment(input.start).max(1))
                    && *w == needle
            })
            .take(2)
            .count();
        if count != 1 {
            return None;
        }
    }
    Some(())
}

impl Interval<'_> {
    fn reviewed_literal(
        &self,
        object: &Image,
        field: &relocations::Field<'_>,
        (l, n): (u32, u32),
        reviewed: &mut ReviewedObjects,
    ) -> Option<()> {
        let s = field.symbol;
        let (data, _) = c_literal(object, s, field.addend)?;
        let size = u32::try_from(data.len()).ok()?;
        let left = self.linked.names.get(&s.name).copied().flatten()?;
        let right = self.native.location(n)?;
        if self.linked.address(left) != l {
            return None;
        }
        for (image, pos) in [(self.linked, left), (self.native, right)] {
            if image.section(pos).0 != ".data"
                || !image.writable_storage(pos, false)
                || image.has_fixup(pos, size)
                || image.read(pos, size)? != data
                || !image
                    .aliases(pos)
                    .any(|s| s.kind == sym::STT_OBJECT && s.size == 0 && numbered_literal(&s.name))
                || image
                    .at
                    .range((pos.0, pos.1.checked_add(1)?)..(pos.0, pos.1.checked_add(size)?))
                    .next()
                    .is_some()
            {
                return None;
            }
        }
        reviewed.bind(left, right, size)
    }

    /// Some source literals precede the interval containing their pointer.
    /// The exported assembler label, both surrounding data symbols and the
    /// complete bytes from the lower bound through the literal must agree.
    fn external_literal(
        &self,
        context: &Bindings,
        object: &Image,
        name: &str,
        l: Location,
        n: Location,
        bytes: &[u8],
    ) -> Option<()> {
        let len = u32::try_from(bytes.len()).ok()?;
        let end = n.1.checked_add(len)?;
        if self.native.section(n).0 != ".data"
            || self.linked.section(l).0 != ".data"
            || self.native.names.get(name) != Some(&Some(n))
            || !self
                .native
                .aliases(n)
                .any(|s| s.name == name && s.kind == sym::STT_OBJECT && s.size == 0)
            || self.native.read(n, len)? != bytes
            || self.linked.read(l, len)? != bytes
        {
            return None;
        }
        let anchor = |at: Location| -> Option<(Location, u32)> {
            let s = self.native.aliases(at).find(|s| {
                s.kind == sym::STT_OBJECT && s.size > 0 && context.named(&s.name) == Some(at)
            })?;
            let pos = self.linked.names.get(&s.name).copied().flatten()?;
            (pos.0 == l.0
                && self
                    .linked
                    .aliases(pos)
                    .any(|v| v.name == s.name && v.kind == s.kind && v.size == s.size))
            .then_some((pos, s.size))
        };
        let (&lo, (left, size)) = self
            .native
            .at
            .range((n.0, 0)..n)
            .rev()
            .find_map(|(at, _)| Some((at, anchor(*at)?)))?;
        let (&hi, (right, _)) = self
            .native
            .at
            .range((n.0, end)..=(n.0, u32::MAX))
            .find_map(|(at, _)| Some((at, anchor(*at)?)))?;
        let start = lo.1.checked_add(size)?;
        let left_start = left.1.checked_add(size)?;
        let count = end.checked_sub(start)?;
        if n.1.checked_sub(start)? != l.1.checked_sub(left_start)?
            || hi.1.checked_sub(n.1)? != right.1.checked_sub(l.1)?
            || self.native.has_fixup((n.0, start), count)
            || self.linked.has_fixup((l.0, left_start), count)
        {
            return None;
        }
        let value = bytes.get(..=bytes.iter().position(|&b| b == 0)?)?;
        if !unique(
            self.native.read((n.0, start), hi.1.checked_sub(start)?)?,
            value,
        ) || !unique(
            self.linked
                .read((l.0, left_start), right.1.checked_sub(left_start)?)?,
            value,
        ) {
            return None;
        }
        if self.native.read((n.0, start), count)? == self.linked.read((l.0, left_start), count)? {
            return Some(());
        }
        let section_size =
            self.vmt_tail(context, object, lo, left, size, n.1.checked_sub(lo.1)?)?;
        let start = lo.1.checked_add(section_size)?;
        let left_start = left.1.checked_add(section_size)?;
        let remaining = end.checked_sub(start)?;
        (self.native.read((n.0, start), remaining)?
            == self.linked.read((l.0, left_start), remaining)?)
        .then_some(())
    }

    /// FPC appends the class name and implemented-interface tables after
    /// the VMT symbol in the same input section. Check each tail relocation
    /// before using the section end as the start of a literal run.
    fn vmt_tail(
        &self,
        context: &Bindings,
        object: &Image,
        lo: Location,
        left: Location,
        size: u32,
        limit: u32,
    ) -> Option<u32> {
        let name = self
            .native
            .aliases(lo)
            .find(|s| s.name.starts_with("VMT_$") && s.size == size)?
            .name
            .as_str();
        let loc = object.names.get(name).copied().flatten()?;
        let (section, section_size) = object.section(loc);
        if loc.1 != 0
            || !object
                .aliases(loc)
                .any(|s| s.name == name && s.size == size && s.kind == sym::STT_OBJECT)
            || !section.strip_prefix(".data.n_")?.eq_ignore_ascii_case(name)
            || !(size < section_size && section_size <= limit)
        {
            return None;
        }
        let tail = section_size.checked_sub(size)?;
        let input = relocations::Initializer::read(object, (loc.0, size), tail)?;
        let built = self
            .linked
            .read((left.0, left.1.checked_add(size)?), tail)?;
        let original = self.native.read((lo.0, lo.1.checked_add(size)?), tail)?;
        input.verify_pair(built, original, |field, bptr, nptr| {
            let target = field.symbol;
            let addend = field.addend;
            if target.kind == sym::STT_SECTION && target.location == Some(loc) {
                (addend < section_size
                    && self.linked.address(left).checked_add(addend)? == bptr
                    && self.native.address(lo).checked_add(addend)? == nptr)
                    .then_some(())
            } else {
                if numbered_literal(&target.name) {
                    return None;
                }
                self.pointer(context, object, field.symbol, addend, bptr, nptr)
            }
        })?;
        Some(section_size)
    }

    /// A private pointer in an FPC initializer can refer to a named routine,
    /// an immutable managed string, or a separate C literal inside this same
    /// bounded interval. The object relocation identifies its kind and addend.
    fn pointer(
        &self,
        context: &Bindings,
        image: &Image,
        s: &Symbol,
        addend: u32,
        l: u32,
        n: u32,
    ) -> Option<()> {
        if let Some(at) = s.location
            && numbered_literal(&s.name)
            && image.names.get(&s.name) == Some(&Some(at))
        {
            let (section, size) = image.section(at);
            let data = image.read((at.0, 0), size)?;
            if !section.ends_with(&s.name) || image.has_fixup((at.0, 0), size) {
                return None;
            }
            let offset = at.1.checked_add(addend)?;
            let linked_label = self.linked.names.get(&s.name).copied().flatten()?;
            if self.linked.address(linked_label).checked_add(addend)? != l {
                return None;
            }
            if image.readonly_data(at) && section.starts_with(".rodata.n_") && offset == 12 {
                let record = objects::string_record(data)?;
                for (image, ptr) in [(self.linked, l), (self.native, n)] {
                    let head = image.location(ptr.checked_sub(offset)?)?;
                    if !image.readonly_data(head)
                        || image.has_fixup(head, record.len() as u32)
                        || image.read(head, record.len() as u32) != Some(record)
                    {
                        return None;
                    }
                }
                return Some(());
            }
            let (data, nul) = c_literal(image, s, addend)?;
            // The two identical C strings must occupy the same unique position
            // between the known bounds. A numbered assembler label alone is unstable.
            let pos = self.linked.location(l)?;
            let end = pos.1.checked_add(size)?;
            if pos.0 != self.left.0
                || pos.1 < self.left.1
                || end > self.left.1.checked_add(self.len)?
                || self
                    .native
                    .address(self.original)
                    .checked_add(pos.1.checked_sub(self.left.1)?)?
                    != n
            {
                return self.external_literal(
                    context,
                    image,
                    &s.name,
                    pos,
                    self.native.location(n)?,
                    data,
                );
            }
            for (image, base, ptr) in [(self.linked, self.left, l), (self.native, self.original, n)]
            {
                if image.read(image.location(ptr)?, size) != Some(data)
                    || !unique(image.read(base, self.len)?, &data[..=nul])
                {
                    return None;
                }
            }
            return Some(());
        }
        if s.name.is_empty() || s.name.starts_with('.') || numbered_literal(&s.name) {
            return None;
        }
        let lt = self.linked.names.get(&s.name).copied().flatten()?;
        let nt = context.named(&s.name).or_else(|| {
            let (address, _) = context.objects.independent(&s.name)?;
            self.native.location(address)
        })?;
        if s.kind == sym::STT_OBJECT
            && s.size == 0
            && let Some(at) = s.location
        {
            // FPC exports its interface GUID and GUID-string labels with
            // zero symbol size. Each occupies a complete read-only section.
            let (section, size) = image.section(at);
            if at.1 != 0
                || addend >= size
                || !image.readonly_data(at)
                || !section
                    .strip_prefix(".rodata.n_")?
                    .eq_ignore_ascii_case(&s.name)
                || image.has_fixup(at, size)
            {
                return None;
            }
            let value = image.read(at, size)?;
            for (image, loc, ptr) in [(self.linked, lt, l), (self.native, nt, n)] {
                if !image.readonly_data(loc)
                    || image.has_fixup(loc, size)
                    || !image
                        .aliases(loc)
                        .any(|v| v.name == s.name && v.kind == s.kind && v.size == 0)
                    || image.address(loc).checked_add(addend)? != ptr
                    || image.read(loc, size)? != value
                {
                    return None;
                }
            }
            return Some(());
        }
        let typed = self.linked.aliases(lt).any(|ls| {
            ls.name == s.name
                && ls.size > 0
                && (ls.kind == sym::STT_FUNC && addend == 0
                    || ls.kind == sym::STT_OBJECT && addend < ls.size)
                && (s.undefined || s.kind == ls.kind)
                && (self.native.aliases(nt).any(|ns| {
                    ns.kind == ls.kind && ns.size > 0 && (addend == 0 || ns.size == ls.size)
                }) || ls.kind == sym::STT_OBJECT
                    && context.objects.independent(&s.name)
                        == Some((self.native.address(nt), ls.size)))
        });
        if !typed
            || self.linked.address(lt).checked_add(addend)? != l
            || self.native.address(nt).checked_add(addend)? != n
        {
            return None;
        }
        Some(())
    }

    /// Verify the complete input initializer in both links. Every byte outside
    /// an object relocation must agree with its original input value.
    fn initializer(
        &self,
        context: &Bindings,
        input: Object,
        linked: &[u8],
        native: &[u8],
    ) -> Option<()> {
        let data = relocations::Initializer::read(input.image, input.start, input.symbol.size)?;
        data.verify_pair(linked, native, |field, l, n| {
            self.pointer(context, input.image, field.symbol, field.addend, l, n)
        })
    }
}

/// FPC emits some boundary labels in a smartlink section containing zero
/// bytes. They can coincide with the beginning of the next data allocation.
/// Require the original, companion and input to identify the same empty label.
pub(super) type Markers<'a> = BTreeMap<&'a str, (Location, Location)>;

pub(super) fn empty_markers<'a>(
    inputs: &'a [Image],
    linked: &Image,
    native: &Image,
) -> Markers<'a> {
    let mut markers = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for image in inputs.iter().filter(|i| i.relocatable) {
        for s in image
            .symbols
            .iter()
            .filter(|s| s.kind == sym::STT_OBJECT && !s.name.is_empty() && s.location.is_some())
        {
            let name = s.name.as_str();
            if !seen.insert(name) {
                markers.remove(name);
                continue;
            }
            let at = s.location.unwrap();
            if s.size != 0
                || at.1 != 0
                || image.section(at).1 != 0
                || !image.section(at).0.starts_with(".data.n_")
                || !image.writable_storage(at, false)
                || image
                    .relocations
                    .range(at..=(at.0, u32::MAX))
                    .next()
                    .is_some()
            {
                continue;
            }
            let label = |image: &Image| {
                let loc = image.names.get(name).copied().flatten()?;
                (image.writable_storage(loc, false)
                    && image
                        .aliases(loc)
                        .any(|v| v.name == name && v.size == 0 && v.kind == sym::STT_OBJECT))
                .then_some(loc)
            };
            if let (Some(l), Some(n)) = (label(linked), label(native)) {
                markers.insert(name, (l, n));
            }
        }
    }
    markers
}

fn unoccupied(
    native: &Image,
    markers: &Markers,
    linked: Location,
    at: Location,
    size: u32,
) -> bool {
    let Some(end) = at.1.checked_add(size) else {
        return false;
    };
    for (&pos, _) in native.at.range((at.0, 0)..(at.0, end)) {
        for s in native.aliases(pos) {
            if pos.1 < at.1 {
                if s.kind == sym::STT_OBJECT && pos.1.saturating_add(s.size) > at.1 {
                    return false;
                }
            } else if pos != at
                || s.kind != sym::STT_OBJECT
                || s.size != 0
                || markers.get(s.name.as_str()) != Some(&(linked, at))
            {
                return false;
            }
        }
    }
    true
}

/// Both maps use names of unique relocatable input definitions. Only
/// verified objects may become anchors in the next round.
#[derive(Default)]
pub(super) struct Layout<'a> {
    pub(super) predicted: BTreeMap<&'a str, Location>,
    pub(super) verified: Candidates<'a>,
}

pub(super) fn scan<'a>(
    context: &Bindings,
    defs: &Definitions<'a>,
    markers: &Markers,
) -> Layout<'a> {
    let mut layout = Layout::default();
    let Some(linked) = context.linked else {
        return layout;
    };
    let native = context.native;
    let mut anchors = BTreeMap::new();
    for s in &linked.symbols {
        let Some(at) = s.location else { continue };
        if s.kind != sym::STT_OBJECT
            || s.size == 0
            || !linked.data(at)
            || linked.names.get(&s.name) != Some(&Some(at))
        {
            continue;
        }
        let original = context
            .named(&s.name)
            .filter(|&n| {
                native
                    .aliases(n)
                    .any(|v| v.kind == sym::STT_OBJECT && v.size == s.size)
            })
            .or_else(|| {
                let (base, size) = context.objects.independent(&s.name)?;
                (size == s.size).then(|| native.location(base))?
            });
        let Some(n) = original.filter(|&n| linked.section(at).0 == native.section(n).0) else {
            continue;
        };
        let value = Some((n, s.size));
        anchors
            .entry(at)
            .and_modify(|v| {
                if *v != value {
                    *v = None;
                }
            })
            .or_insert(value);
    }
    for ((&a, &lo), (&b, &hi)) in anchors.iter().zip(anchors.iter().skip(1)) {
        let (Some((lo, size)), Some((hi, _))) = (lo, hi) else {
            continue;
        };
        if a.0 != b.0
            || lo.0 != hi.0
            || hi.1.checked_sub(lo.1) != Some(b.1 - a.1)
            || b.1 - a.1 <= size
        {
            continue;
        }
        let interval = Interval {
            linked,
            native,
            left: (a.0, a.1 + size),
            original: (lo.0, lo.1 + size),
            len: b.1 - a.1 - size,
        };
        if linked.has_fixup(interval.left, interval.len)
            || native.has_fixup(interval.original, interval.len)
        {
            continue;
        }
        let layout_allowed = !linked.has_fixup(a, size) && !native.has_fixup(lo, size);
        interval.scan(context, defs, markers, layout_allowed, &mut layout);
    }
    layout
}

impl Interval<'_> {
    fn scan<'a>(
        &self,
        context: &Bindings,
        defs: &Definitions<'a>,
        markers: &Markers,
        mut layout_allowed: bool,
        output: &mut Layout<'a>,
    ) {
        let (link, native) = (self.linked, self.native);
        let end = self.left.1 + self.len;
        let bss = link.writable_storage(self.left, true);
        let mut bytes = (link.section(self.left).0 == ".data")
            .then(|| {
                link.read(self.left, self.len)
                    .zip(native.read(self.original, self.len))
            })
            .flatten();
        let mut predicted = Vec::new();
        let mut verified = Vec::new();
        let mut previous = self.left.1;
        let mut compared = 0;
        for (&at, _) in link.at.range(self.left..(self.left.0, end)) {
            let mut objects = link
                .aliases(at)
                .filter(|s| s.kind == sym::STT_OBJECT && s.size > 0);
            let Some(s) = objects.next() else { continue };
            if s.size > end - at.1
                || objects.any(|v| v.size != s.size || v.name != s.name)
                || at.1 < previous
            {
                // Contradictory symbol bounds invalidate both uses of this gap.
                return;
            }
            let previous_end = previous;
            previous = at.1 + s.size;
            let Some((&name, &obj)) = defs.get_key_value(s.name.as_str()) else {
                layout_allowed &= !bss;
                continue;
            };
            let offset = (at.1 - self.left.1) as usize;
            let n = (self.original.0, self.original.1 + offset as u32);
            let typed = family(name).is_some();
            if link.names.get(name) != Some(&Some(at)) || obj.symbol.size != s.size {
                layout_allowed = false;
                continue;
            }
            if typed && !obj.visible_extent(native, n) {
                return;
            }
            if layout_allowed {
                let align = obj.image.alignment(obj.start).max(1);
                layout_allowed = obj.fits(native, n)
                    && (typed || !objects::overlaps_named_data(native, n, s.size))
                    && (!bss
                        || align.is_power_of_two()
                            && u64::from(link.address((at.0, previous_end)))
                                .checked_next_multiple_of(align)
                                == Some(u64::from(link.address(at))));
                predicted.push((name, n));
            }
            let Some((built, original)) = bytes else {
                continue;
            };
            if context.objects.independent(name).is_some()
                || context.aliases.contains_key(&name.to_ascii_uppercase())
            {
                continue;
            }
            if typed {
                let (section, total) = obj.image.section(obj.start);
                if obj.start.1 != 0
                    || total < s.size
                    || !obj.image.writable_storage(obj.start, false)
                    || !section
                        .strip_prefix(".data.n_")
                        .is_some_and(|label| label.eq_ignore_ascii_case(name))
                {
                    continue;
                }
            } else if !name.starts_with("TC_$")
                || native.names.contains_key(name)
                || objects::cell(obj.image, obj.symbol).is_none()
            {
                continue;
            }
            let to = offset + s.size as usize;
            let value = &original[offset..to];
            if self
                .initializer(context, obj, &built[offset..to], value)
                .is_none()
            {
                continue;
            }
            if built[compared..offset] != original[compared..offset] {
                bytes = None;
                continue;
            }
            compared = to;
            // A byte-identical anonymous descriptor may verify a neighboring
            // constant without assigning an identity to either ordinal.
            let align = obj.image.alignment(obj.start).max(1);
            if !typed
                && u64::from(native.address(n)).is_multiple_of(align)
                && u64::from(link.address(at)).is_multiple_of(align)
                && unoccupied(native, markers, at, n, s.size)
                && (unique(original, value) && unique(built, &built[offset..to])
                    || unique_section(obj, self, offset, built, original).is_some()
                        && unoccupied(native, markers, at, n, obj.image.section(obj.start).1))
            {
                verified.push((name, n));
            }
        }
        if layout_allowed {
            output.predicted.extend(predicted);
        }
        if bytes.is_some_and(|(a, b)| a[compared..] == b[compared..]) {
            for (name, n) in verified {
                output.verified.entry(name).or_default().insert(n);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bindings(
        context: &Bindings,
        linked: &Image,
        images: &[Image],
    ) -> BTreeMap<String, (u32, u32)> {
        let context = Bindings {
            linked: Some(linked),
            native: context.native,
            aliases: context.aliases.clone(),
            objects: Addresses::default(),
        };
        let defs = definitions(images);
        let markers = empty_markers(images, linked, context.native);
        scan(&context, &defs, &markers)
            .verified
            .into_iter()
            .filter(|(_, slots)| slots.len() == 1)
            .map(|(name, slots)| {
                (
                    name.to_owned(),
                    (
                        context.native.address(*slots.first().unwrap()),
                        defs[name].symbol.size,
                    ),
                )
            })
            .collect()
    }

    #[test]
    fn private_initializer_dependencies_propagate_between_independent_intervals() -> Result<()> {
        const FIRST: &str = "TC_$U_$$_FIRST";
        const SECOND: &str = "TC_$U_$$_SECOND";
        let first = [1, 3, 5, 7];
        let mut input = Image::fixture(&[], &first, 0);
        input.fixture_storage(&format!(".data.n_{FIRST}"), false);
        let target = input.fixture_symbol(FIRST, sym::STT_OBJECT, (2, 0), 4);
        let section = input.fixture_data_section(
            &format!(".data.n_{SECOND}"),
            0,
            &[0, 0, 0, 0, 11, 13, 17, 19],
        );
        input.fixture_symbol(SECOND, sym::STT_OBJECT, (section, 0), 8);
        input.relocations.insert(
            (section, 0),
            Reloc {
                r_type: R_386_32,
                r_sym: target,
                ..Default::default()
            },
        );
        let make = |base: u32, original: bool, wrong_target: bool| {
            let mut bytes = [0; 52];
            bytes[8..12].copy_from_slice(&first);
            bytes[32..36].copy_from_slice(&(base + 0x1008 + u32::from(wrong_target)).to_le_bytes());
            bytes[36..40].copy_from_slice(&[11, 13, 17, 19]);
            let mut image = Image::fixture(&[], &bytes, base);
            image.fixture_storage(".data", false);
            for (name, offset) in [("LEFT", 0), ("MIDDLE", 16), ("RIGHT", 48)] {
                image.fixture_symbol(name, sym::STT_OBJECT, (2, offset), 4);
            }
            if !original {
                image.fixture_symbol(FIRST, sym::STT_OBJECT, (2, 8), 4);
                image.fixture_symbol(SECOND, sym::STT_OBJECT, (2, 32), 8);
            }
            image
        };
        for wrong_target in [false, true] {
            let linked = make(0x1000, false, false);
            let native = make(0x9000, true, wrong_target);
            let mut context = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            context.linked = Some(&linked);
            let first_pass = bindings(&context, &linked, std::slice::from_ref(&input));
            assert_eq!(first_pass.get(FIRST), Some(&(0xa008, 4)));
            assert!(!first_pass.contains_key(SECOND));
            graph::discover(
                &mut context,
                std::slice::from_ref(&input),
                &BTreeMap::new(),
                &Decoder::new()?,
            )?;
            assert_eq!(
                context.objects.independent(SECOND).as_ref(),
                (!wrong_target).then_some(&(0xa020, 8))
            );
        }
        Ok(())
    }

    #[test]
    fn a_short_constant_needs_a_unique_aligned_section_with_its_original_padding() -> Result<()> {
        const NAME: &str = "TC_$UNIT_$$_SMALL";
        let check = |change: &str| -> Result<bool> {
            let mut input = Image::fixture(&[], &[7, 0, 0, 0], 0);
            input.fixture_storage(".data.n_tc_$unit_$$_small", false);
            input.fixture_alignment(2, 4);
            input.fixture_symbol(NAME, sym::STT_OBJECT, (2, 0), 1);
            if change == "padding symbol" {
                input.fixture_symbol("NEIGHBOR", sym::STT_OBJECT, (2, 2), 1);
            }
            let make = |base, original: bool| {
                let mut bytes = [0; 32];
                bytes[8] = 7;
                bytes[if change == "second aligned section" {
                    16
                } else {
                    17
                }] = 7;
                if change == "changed padding" {
                    bytes[10] = 1;
                }
                let mut image = Image::fixture(&[], &bytes, base);
                image.fixture_storage(".data", false);
                image.fixture_symbol("LEFT", sym::STT_OBJECT, (2, 0), 4);
                image.fixture_symbol("RIGHT", sym::STT_OBJECT, (2, 28), 4);
                if !original {
                    image.fixture_symbol(NAME, sym::STT_OBJECT, (2, 8), 1);
                }
                image
            };
            let linked = make(0x1000, false);
            let native = make(0x9000, true);
            let context = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            Ok(bindings(&context, &linked, &[input]).get(NAME) == Some(&(0xa008, 1)))
        };
        assert!(check("")?);
        for change in [
            "second aligned section",
            "padding symbol",
            "changed padding",
        ] {
            assert!(!check(change)?, "{change}");
        }
        Ok(())
    }

    #[test]
    fn initializer_pointers_require_both_targets_and_every_neighbor_byte() -> Result<()> {
        const TABLE: &str = "TC_$U_$$_TABLE";
        const OTHER: &str = "TC_$U_$$_OTHER";
        const CSTR: &str = "_$U$_Ld1";
        const STR: &str = "_$U$_Ld2";
        let check = |change: &str| -> Result<bool> {
            let literal = b"marker\0\0";
            let record = [0, 0, 1, 0, 255, 255, 255, 255, 2, 0, 0, 0, b'O', b'K', 0, 0];
            let other = [4, 5, 6, 7];
            let mut raw = vec![0; 16];
            raw[12..].copy_from_slice(&[11, 12, 13, 14]);
            let mut input = Image::fixture(&[0xc3; 2], &raw, 0);
            input.fixture_storage(".data.n_tc_$u_$$_table", false);
            input.fixture_symbol(TABLE, sym::STT_OBJECT, (2, 0), 16);
            let rs = input.fixture_data_section(".rodata.n__$U$_Ld2", 0, &record);
            let cs = input.fixture_data_section(".data.n__$U$_Ld1", 0, literal);
            let os = input.fixture_data_section(".data.n_tc_$u_$$_other", 0, &other);
            input.fixture_symbol(OTHER, sym::STT_OBJECT, (os, 0), 4);
            let targets = [
                input.fixture_symbol("CALLBACK", sym::STT_FUNC, (1, 0), 1),
                input.fixture_symbol(STR, sym::STT_OBJECT, (rs, 12), 0),
                input.fixture_symbol(CSTR, sym::STT_OBJECT, (cs, 0), 0),
            ];
            for (index, t) in targets.into_iter().enumerate() {
                input.relocations.insert(
                    (2, 4 * index as u32),
                    Reloc {
                        r_sym: t,
                        r_type: R_386_32,
                        r_addend: (change == "wrong addend" && index == 1).then_some(1),
                        ..Default::default()
                    },
                );
            }
            let snapshot = |base: u32, original: bool| {
                let data = base + 0x1000;
                let ro = base + 0x2000;
                let mut bytes = vec![0; 64];
                bytes[4..12].copy_from_slice(literal);
                bytes[20..24].copy_from_slice(
                    &(base + u32::from(original && change == "wrong routine")).to_le_bytes(),
                );
                bytes[24..28].copy_from_slice(&(ro + 12).to_le_bytes());
                bytes[28..32].copy_from_slice(&(data + 4).to_le_bytes());
                bytes[32..36].copy_from_slice(&raw[12..]);
                bytes[40..44].copy_from_slice(&other);
                if change == "duplicate C literal" {
                    bytes[44..52].copy_from_slice(literal);
                }
                if original && change == "changed neighbor" {
                    bytes[56] = 1;
                }
                let mut text = record;
                if original && change == "wrong string header" {
                    text[0] = 1;
                }
                let mut image = Image::fixture(&[0xc3; 2], &bytes, base);
                image.fixture_storage(".data", false);
                image.fixture_symbol("LEFT", sym::STT_OBJECT, (2, 0), 4);
                image.fixture_symbol("RIGHT", sym::STT_OBJECT, (2, 60), 4);
                image.fixture_symbol("CALLBACK", sym::STT_FUNC, (1, 0), 1);
                image.fixture_symbol("OTHERPROC", sym::STT_FUNC, (1, 1), 1);
                let section = image.fixture_data_section(".rodata", ro, &text);
                if !original {
                    image.fixture_symbol(TABLE, sym::STT_OBJECT, (2, 20), 16);
                    image.fixture_symbol(OTHER, sym::STT_OBJECT, (2, 40), 4);
                    image.fixture_symbol(CSTR, sym::STT_OBJECT, (2, 4), 0);
                    image.fixture_symbol(STR, sym::STT_OBJECT, (section, 12), 0);
                }
                image
            };
            let native = snapshot(0x9000, true);
            let linked = snapshot(0x1000, false);
            let context = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            let bound = bindings(&context, &linked, &[input]);
            Ok(bound.get(TABLE) == Some(&(0xa014, 16)) && bound.get(OTHER) == Some(&(0xa028, 4)))
        };
        assert!(check("")?);
        for change in [
            "wrong addend",
            "wrong routine",
            "wrong string header",
            "duplicate C literal",
            "changed neighbor",
        ] {
            assert!(!check(change)?, "{change}");
        }
        Ok(())
    }

    #[test]
    fn an_exported_literal_outside_the_pointer_interval_needs_both_bounds_and_the_full_prefix()
    -> Result<()> {
        const NAME: &str = "_$U$_Ld4";
        let check = |change: &str| -> Result<bool> {
            let make = |base, original| {
                let mut bytes = [0; 40];
                bytes[12..16].copy_from_slice(b"tag\0");
                if change == "duplicate" {
                    bytes[4..8].copy_from_slice(b"tag\0");
                }
                if original && change == "prefix" {
                    bytes[8] = 1;
                }
                let mut image = Image::fixture(&[], &bytes, base);
                image.fixture_storage(".data", false);
                image.fixture_symbol("LEFT", sym::STT_OBJECT, (2, 0), 4);
                image.fixture_symbol(
                    "RIGHT",
                    sym::STT_OBJECT,
                    (
                        2,
                        if original && change == "right" {
                            24
                        } else {
                            20
                        },
                    ),
                    4,
                );
                if !(original && change == "missing") {
                    image.fixture_symbol(
                        NAME,
                        sym::STT_OBJECT,
                        (
                            2,
                            if original && change == "offset" {
                                8
                            } else {
                                12
                            },
                        ),
                        0,
                    );
                }
                if original && change == "loader" {
                    image.relocations.insert((2, 9), Reloc::default());
                }
                image
            };
            let linked = make(0x1000, false);
            let native = make(0x9000, true);
            let ctx = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            let span = Interval {
                linked: &linked,
                native: &native,
                left: (2, 24),
                original: (2, 24),
                len: 12,
            };
            let mut object = Image::fixture(&[], &[], 0);
            let sec = object.fixture_data_section(&format!(".data.n_{NAME}"), 0, b"tag\0");
            let symbol = object.fixture_symbol(NAME, sym::STT_OBJECT, (sec, 0), 0);
            let target = &object.symbols[symbol];
            Ok(span
                .pointer(&ctx, &object, target, 0, 0x200c, 0xa00c)
                .is_some())
        };
        assert!(check("")?);
        for invalid in [
            "prefix",
            "right",
            "missing",
            "offset",
            "loader",
            "duplicate",
        ] {
            assert!(!check(invalid)?, "{invalid}");
        }
        Ok(())
    }

    #[test]
    fn a_vmt_tail_needs_its_original_interface_methods_and_internal_offsets() -> Result<()> {
        const VMT: &str = "VMT_$U_$$_CLASS";
        let check = |change: &str| -> Result<bool> {
            let mut raw = [0; 16];
            raw[4..8].copy_from_slice(b"name");
            raw[8] = 12;
            let mut obj = Image::fixture(&[0xc3; 2], &raw, 0);
            obj.fixture_storage(&format!(".data.n_{VMT}"), false);
            obj.fixture_symbol(VMT, sym::STT_OBJECT, (2, 0), 4);
            let local = obj.fixture_symbol("", sym::STT_SECTION, (2, 0), 0);
            let method = obj.fixture_symbol("METHOD", sym::STT_FUNC, (1, 0), 1);
            for (off, symbol) in [(8, local), (12, method)] {
                obj.relocations.insert(
                    (2, off),
                    Reloc {
                        r_sym: symbol,
                        r_type: R_386_32,
                        ..Default::default()
                    },
                );
            }
            let make = |base: u32, original: bool| {
                let mut bytes = raw;
                bytes[8..12].copy_from_slice(
                    &(base + 0x1000 + 12 + u32::from(original && change == "offset")).to_le_bytes(),
                );
                bytes[12..16].copy_from_slice(
                    &(base + u32::from(original && change == "method")).to_le_bytes(),
                );
                if original && change == "class name" {
                    bytes[5] = 0;
                }
                let mut img = Image::fixture(&[0xc3; 2], &bytes, base);
                img.fixture_storage(".data", false);
                img.fixture_symbol(VMT, sym::STT_OBJECT, (2, 0), 4);
                img.fixture_symbol("METHOD", sym::STT_FUNC, (1, 0), 1);
                img
            };
            let linked = make(0x1000, false);
            let native = make(0x9000, true);
            let ctx = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            let span = Interval {
                linked: &linked,
                native: &native,
                left: (2, 0),
                original: (2, 0),
                len: 16,
            };
            let limit = if change == "overlap" { 15 } else { 16 };
            Ok(span.vmt_tail(&ctx, &obj, (2, 0), (2, 0), 4, limit) == Some(16))
        };
        assert!(check("")?);
        for change in ["offset", "method", "overlap", "class name"] {
            assert!(!check(change)?, "{change}");
        }
        Ok(())
    }

    #[test]
    fn a_zero_sized_named_label_requires_the_whole_static_read_only_object() -> Result<()> {
        const NAME: &str = "IID_$U_$$_ITYPE";
        let check = |change: &str| -> Result<bool> {
            let mut object = Image::fixture(&[], &[], 0);
            let value = [1, 2, 3, 4];
            let sec = object.fixture_data_section(&format!(".rodata.n_{NAME}"), 0, &value);
            let symbol = object.fixture_symbol(NAME, sym::STT_OBJECT, (sec, 0), 0);
            let make = |base, original| {
                let mut img = Image::fixture(&[], &[], base);
                let mut data = value;
                if original && change == "last byte" {
                    data[3] = 0;
                }
                let sec = img.fixture_data_section(
                    if original && change == "writable" {
                        ".data"
                    } else {
                        ".rodata"
                    },
                    base + 0x2000,
                    &data,
                );
                img.fixture_symbol(NAME, sym::STT_OBJECT, (sec, 0), 0);
                if original && change == "loader" {
                    img.relocations.insert((sec, 0), Reloc::default());
                }
                img
            };
            let linked = make(0x1000, false);
            let native = make(0x9000, true);
            let ctx = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            let span = Interval {
                linked: &linked,
                native: &native,
                left: (2, 0),
                original: (2, 0),
                len: 0,
            };
            let target = &object.symbols[symbol];
            Ok(span
                .pointer(&ctx, &object, target, 0, 0x3000, 0xb000)
                .is_some())
        };
        assert!(check("")?);
        for change in ["last byte", "writable", "loader"] {
            assert!(!check(change)?, "{change}");
        }
        Ok(())
    }

    #[test]
    fn a_pointer_to_a_named_data_field_requires_the_same_object_size_and_addend() -> Result<()> {
        let make = |base, size| {
            let mut img = Image::fixture(&[0xc3; 4], &[0; 24], base);
            img.fixture_storage(".data", false);
            img.fixture_symbol("DATA", sym::STT_OBJECT, (2, 4), size);
            img.fixture_symbol("FUNC", sym::STT_FUNC, (1, 0), 4);
            img
        };
        let check = |name: &str, size, addend, delta| -> Result<bool> {
            let native = make(0x9000, size);
            let linked = make(0x1000, 16);
            let object = make(0, 16);
            let sym = object.symbols.iter().position(|s| s.name == name).unwrap();
            let target = &object.symbols[sym];
            let ctx = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            let span = Interval {
                linked: &linked,
                native: &native,
                left: (2, 0),
                original: (2, 0),
                len: 4,
            };
            let base = if name == "FUNC" { 0 } else { 0x1004 };
            Ok(span
                .pointer(
                    &ctx,
                    &object,
                    target,
                    addend,
                    0x1000 + base + addend,
                    0x9000 + base + delta,
                )
                .is_some())
        };
        assert!(check("DATA", 16, 4, 4)?);
        assert!(!check("DATA", 16, 16, 16)?);
        assert!(!check("DATA", 12, 4, 4)?);
        assert!(!check("DATA", 16, 4, 8)?);
        assert!(!check("FUNC", 16, 1, 1)?);
        Ok(())
    }

    #[test]
    fn duplicate_type_records_can_verify_the_neighbors_of_a_private_value() -> Result<()> {
        const VALUE: &str = "TC_$U_$$_VALUE";
        const TYP: &str = "RTTI_$U_$$_DEF8";
        let check = |change: &str| -> Result<bool> {
            let mut obj = Image::fixture(&[], &[5, 7, 11, 13], 0);
            obj.fixture_storage(&format!(".data.n_{VALUE}"), false);
            obj.fixture_symbol(VALUE, sym::STT_OBJECT, (2, 0), 4);
            let sec = obj.fixture_data_section(&format!(".data.n_{TYP}"), 0, &[0; 4]);
            obj.fixture_symbol(TYP, sym::STT_OBJECT, (sec, 0), 4);
            let symbol = obj.fixture_symbol("TARGET", sym::STT_OBJECT, (2, 8), 4);
            obj.relocations.insert(
                (sec, 0),
                Reloc {
                    r_type: R_386_32,
                    r_sym: symbol,
                    ..Default::default()
                },
            );
            let make = |base: u32, original| {
                let mut bytes = [0; 40];
                bytes[8..12].copy_from_slice(&[5, 7, 11, 13]);
                bytes[16..20].copy_from_slice(
                    &(base + 0x1000 + 36 + u32::from(original && change == "target")).to_le_bytes(),
                );
                let mut image = Image::fixture(&[], &bytes, base);
                image.fixture_storage(".data", false);
                image.fixture_symbol("LEFT", sym::STT_OBJECT, (2, 0), 4);
                image.fixture_symbol("RIGHT", sym::STT_OBJECT, (2, 24), 4);
                image.fixture_symbol("TARGET", sym::STT_OBJECT, (2, 36), 4);
                let name = if !original {
                    TYP
                } else if change == "unit" {
                    "RTTI_$V_$$_DEF7"
                } else {
                    "RTTI_$U_$$_DEF7"
                };
                image.fixture_symbol(name, sym::STT_OBJECT, (2, 16), 4);
                image.fixture_symbol(name, sym::STT_OBJECT, (2, 16), 4);
                if !original {
                    image.fixture_symbol(VALUE, sym::STT_OBJECT, (2, 8), 4);
                }
                image
            };
            let linked = make(0x1000, false);
            let native = make(0x9000, true);
            let ctx = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            Ok(bindings(&ctx, &linked, &[obj]).get(VALUE) == Some(&(0xa008, 4)))
        };
        assert!(check("")?);
        assert!(!check("target")?);
        assert!(!check("unit")?);
        Ok(())
    }

    #[test]
    fn private_value_requires_the_object_and_a_unique_place_in_the_complete_linked_interval()
    -> Result<()> {
        const NAME: &str = "TC_$UNIT_$$_PRIVATE";
        let check = |change: &str| -> Result<bool> {
            let mut input = Image::fixture(&[], &[1, 3, 5, 7], 0);
            input.fixture_storage(".data.n_tc_$unit_$$_private", false);
            input.fixture_symbol(NAME, sym::STT_OBJECT, (2, 0), 4);
            if change == "input relocation" {
                input.relocations.insert((2, 0), Reloc::default());
            }
            let mut bytes = vec![0; 24];
            bytes[8..12].copy_from_slice(&[1, 3, 5, 7]);
            if change == "duplicate" {
                bytes[12..16].copy_from_slice(&[1, 3, 5, 7]);
            }
            let mut linked = Image::fixture(&[], &bytes, 0x1000);
            linked.fixture_storage(".data", false);
            linked.fixture_symbol(NAME, sym::STT_OBJECT, (2, 8), 4);
            if change == "damaged member" {
                bytes[9] = 0;
            }
            if change == "damaged neighbor" {
                bytes[15] ^= 1;
            }
            let mut native = Image::fixture(&[], &bytes, 0x9000);
            native.fixture_storage(".data", false);
            for (name, at) in [("LEFT", 0), ("RIGHT", 20)] {
                linked.fixture_symbol(name, sym::STT_OBJECT, (2, at), 4);
                if name != "RIGHT" || change != "missing anchor" {
                    let offset = if name == "RIGHT" && change == "different spacing" {
                        19
                    } else {
                        at
                    };
                    native.fixture_symbol(name, sym::STT_OBJECT, (2, offset), 4);
                }
            }
            if change == "conflicting anchor alias" {
                linked.fixture_symbol("ALIAS", sym::STT_OBJECT, (2, 0), 4);
                native.fixture_symbol("ALIAS", sym::STT_OBJECT, (2, 1), 4);
            }
            if change == "overlapping linked objects" {
                linked.fixture_symbol("NESTED", sym::STT_OBJECT, (2, 9), 2);
            }
            if change == "duplicate definition" {
                let sec = input.fixture_data_section(".data.n_duplicate", 0, &[]);
                input.fixture_symbol(NAME, sym::STT_OBJECT, (sec, 0), 0);
            }
            if change == "occupied" {
                native.fixture_symbol("OTHER", sym::STT_OBJECT, (2, 8), 4);
            }
            if change == "loader fixup" {
                native.relocations.insert((2, 14), Reloc::default());
            }
            if change.starts_with("marker") {
                const MARKER: &str = "DEBUGINFO_$UNIT";
                let storage: &[u8] = if change == "marker owns bytes" {
                    &[0]
                } else {
                    &[]
                };
                let section = input.fixture_data_section(".data.n_UNIT", 0, storage);
                input.fixture_symbol(MARKER, sym::STT_OBJECT, (section, 0), 0);
                linked.fixture_symbol(
                    MARKER,
                    sym::STT_OBJECT,
                    (2, if change == "marker moved" { 9 } else { 8 }),
                    0,
                );
                native.fixture_symbol(MARKER, sym::STT_OBJECT, (2, 8), 0);
                if change == "marker competing symbol" {
                    native.fixture_symbol("OTHER", sym::STT_OBJECT, (2, 8), 1);
                }
            }
            let context = Bindings::new(&native, BTreeMap::new(), &[], None)?;
            Ok(bindings(&context, &linked, &[input]).get(NAME) == Some(&(0xa008, 4)))
        };
        assert!(check("")?);
        assert!(check("marker")?);
        for change in [
            "conflicting anchor alias",
            "overlapping linked objects",
            "duplicate definition",
            "marker owns bytes",
            "marker moved",
            "marker competing symbol",
            "duplicate",
            "input relocation",
            "damaged member",
            "damaged neighbor",
            "missing anchor",
            "different spacing",
            "occupied",
            "loader fixup",
        ] {
            assert!(!check(change)?, "{change}");
        }
        Ok(())
    }
}
