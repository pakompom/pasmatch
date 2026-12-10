//! Corroborate a renamed callee through direct calls in independently named callers.
use super::*;

#[derive(Serialize)]
pub(crate) struct CallerSuggestion<'a> {
    #[serde(flatten)]
    pub(crate) rebuilt: Rebuilt<'a>,
    pub(super) callee_comparison: Outcome,
    pub(crate) named_witness_count: usize,
    witnesses: Vec<Witness<'a>>,
}

#[derive(Serialize)]
struct Witness<'a> {
    caller: &'a str,
    native_caller_address: u32,
    call_offset: u32,
}

type Definitions<'a> = BTreeMap<&'a str, Option<RebuiltLocation>>;

// Undefined references use the defining object's full ELF name. A local
// section relocation must land precisely at a declared function start.
fn call_definition(
    image: &Image,
    i: usize,
    symbol: &Symbol,
    addend: u32,
    defs: &Definitions,
) -> Option<RebuiltLocation> {
    if symbol.kind == sym::STT_SECTION {
        let (section, offset) = symbol.location?;
        let target = (section, offset.wrapping_add(addend));
        return image.functions.contains_key(&target).then_some((i, target));
    }
    if addend != 0 || !matches!(symbol.kind, sym::STT_FUNC | sym::STT_NOTYPE) {
        return None;
    }
    if let Some(loc) = symbol.location {
        return image.functions.contains_key(&loc).then_some((i, loc));
    }
    defs.get(symbol.name.as_str()).copied().flatten()
}

struct Site {
    corroborates: bool,
    offset: u32,
    source: Option<RebuiltLocation>,
    target: Option<Location>,
}

fn call_offsets(code: &[u8], decoder: &Decoder) -> Result<BTreeSet<u32>> {
    Ok(decoder
        .decode_prefix(0, code)?
        .into_iter()
        .filter(|ins| {
            ins.call
                && ins.bytes.first() == Some(&0xe8)
                && ins.bytes.len() == 5
                && ins.imm_offset == 1
                && ins.imm_size == 4
        })
        .map(|ins| ins.address)
        .collect())
}

fn caller_sites(
    pair: &Pair,
    image_index: usize,
    defs: &Definitions,
    named: &NamedPairs,
    decoder: &Decoder,
) -> Result<Vec<Site>> {
    let b = pair.b.location.unwrap();
    let n = pair.n.location.unwrap();
    let size = pair.b.size;
    if size != pair.n.size
        || pair.native.has_fixup(n, size)
        || pair
            .built
            .relocations
            .range((b.0, b.1.saturating_sub(3))..b)
            .next()
            .is_some()
    {
        return Ok(Vec::new());
    }
    let src = pair.built.read(b, size).context("Unmapped caller object")?;
    let dst = pair
        .native
        .read(n, size)
        .context("Unmapped native caller")?;
    let mut last = 0;
    let mut sites = Vec::new();
    let mut known_references_agree = true;
    for (loc, r) in pair.built.relocations.range(b..(b.0, b.1 + size)) {
        let p = (loc.1 - b.1) as usize;
        if !matches!(r.r_type, R_386_32 | R_386_PC32)
            || p < last
            || p + 4 > src.len()
            || src[last..p] != dst[last..p]
        {
            return Ok(Vec::new());
        }
        last = p + 4;
        let mut addend = r.r_addend.map_or_else(|| word(&src[p..]), |x| x as u32);
        let mut dest = word(&dst[p..]);
        if r.r_type == R_386_PC32 {
            addend = addend.wrapping_add(4);
            dest = dest
                .wrapping_add(pair.native.address(n))
                .wrapping_add(p as u32 + 4);
        }
        // A contradictory known reference disqualifies this caller as a
        // witness. Its aligned call sites can still contradict another proposal.
        if pair.rel_target(r, addend, dest, None) == Some(false) {
            known_references_agree = false;
        }
        if r.r_type == R_386_PC32 && p > 0 && src[p - 1] == 0xe8 && dst[p - 1] == 0xe8 {
            let symbol = &pair.built.symbols[r.r_sym];
            let target = pair
                .native
                .location(dest)
                .filter(|n| pair.native.functions.contains_key(n));
            // A call to an already paired native function can still contradict
            // an unknown source. Only skip when both names agree independently.
            if target.is_some_and(|n| {
                named.contains_key(&n) && pair.native.names.get(&symbol.name) == Some(&Some(n))
            }) {
                continue;
            }
            sites.push(Site {
                corroborates: false,
                offset: (p - 1) as u32,
                source: call_definition(pair.built, image_index, symbol, addend, defs),
                target,
            });
        }
    }
    if sites.is_empty() || src[last..] != dst[last..] {
        return Ok(Vec::new());
    }
    // E8 may be an immediate byte, displacement or data. Decode both sides to
    // require the same whole instruction and the relocation on its rel32 field.
    let from = call_offsets(src, decoder)?;
    let to = call_offsets(dst, decoder)?;
    sites.retain_mut(|s| {
        s.corroborates = known_references_agree;
        from.contains(&s.offset) && to.contains(&s.offset)
    });
    Ok(sites)
}

pub(super) fn discover<'a>(
    native: &'a Image,
    built: &'a [Image],
    files: &[&'a Path],
    named: &NamedPairs,
    bindings: &Bindings,
    decoder: &Decoder,
    bodies: &mut BTreeMap<Location, Suggestion<'a>>,
) -> Result<BTreeMap<Location, CallerSuggestion<'a>>> {
    let mut defs = Definitions::new();
    for (i, image) in built.iter().enumerate() {
        for &loc in image.functions.keys() {
            for name in names(image, loc).into_keys() {
                defs.entry(name)
                    .and_modify(|d| {
                        if *d != Some((i, loc)) {
                            *d = None;
                        }
                    })
                    .or_insert(Some((i, loc)));
            }
        }
    }
    let mut from = BTreeMap::<RebuiltLocation, BTreeSet<Option<Location>>>::new();
    let mut to = BTreeMap::<Location, BTreeSet<Option<RebuiltLocation>>>::new();
    let mut witnesses = BTreeMap::<(RebuiltLocation, Location), BTreeMap<&str, Witness>>::new();
    let named_built: BTreeSet<_> = named.values().flatten().copied().collect();
    for (&nloc, sources) in named {
        let Some(&(i, bloc)) = sources.first().filter(|_| sources.len() == 1) else {
            continue;
        };
        let image = &built[i];
        let b = &image.symbols[image.functions[&bloc]];
        let n = &native.symbols[native.functions[&nloc]];
        if b.name != n.name
            || defs.get(b.name.as_str()) != Some(&Some((i, bloc)))
            || native.names.get(&n.name) != Some(&Some(nloc))
            || !names(image, bloc).keys().copied().eq([b.name.as_str()])
            || !names(native, nloc).keys().copied().eq([n.name.as_str()])
        {
            continue;
        }
        let pair = Pair {
            built: image,
            b,
            native,
            n,
            bindings,
        };
        for site in caller_sites(&pair, i, &defs, named, decoder)? {
            if let Some(source) = site.source {
                from.entry(source).or_default().insert(site.target);
            }
            if let Some(target) = site.target {
                to.entry(target).or_default().insert(site.source);
            }
            if let (Some(source), Some(target)) = (site.source, site.target)
                && site.corroborates
                && !named_built.contains(&source)
                && !named.contains_key(&target)
            {
                witnesses
                    .entry((source, target))
                    .or_default()
                    .entry(&n.name)
                    .or_insert(Witness {
                        caller: &n.name,
                        native_caller_address: native.address(nloc),
                        call_offset: site.offset,
                    });
            }
        }
    }
    let consistent = |source, target| {
        from.get(&source)
            .is_none_or(|s| s.len() == 1 && s.contains(&Some(target)))
            && to
                .get(&target)
                .is_none_or(|s| s.len() == 1 && s.contains(&Some(source)))
    };
    let body_sources: BTreeMap<_, _> = bodies
        .iter()
        .map(|(&loc, s)| (s.rebuilt.symbol, loc))
        .collect();
    let mut out = BTreeMap::new();
    for ((source, target), callers) in witnesses {
        let (i, loc) = source;
        let image = &built[i];
        let b = &image.symbols[image.functions[&loc]];
        let n = &native.symbols[native.functions[&target]];
        if callers.len() < 2
            || !consistent(source, target)
            || family(&b.name).is_none()
            || family(&b.name) != family(&n.name)
            || defs.get(b.name.as_str()) != Some(&Some(source))
            || native.names.get(&n.name) != Some(&Some(target))
            || !names(image, loc).keys().copied().eq([b.name.as_str()])
            || !names(native, target).keys().copied().eq([n.name.as_str()])
            || native.names.contains_key(&b.name)
            || bindings.aliases.contains_key(&b.name.to_ascii_uppercase())
            || body_sources
                .get(b.name.as_str())
                .is_some_and(|&loc| loc != target)
            || bodies
                .get(&target)
                .is_some_and(|s| s.rebuilt.symbol != b.name)
        {
            continue;
        }
        let evidence = Pair {
            built: image,
            b,
            native,
            n,
            bindings,
        }
        .compare(decoder)?;
        out.insert(
            target,
            CallerSuggestion {
                rebuilt: Rebuilt {
                    file: files[i],
                    symbol: &b.name,
                    bytes: b.size,
                },
                callee_comparison: evidence,
                named_witness_count: callers.len(),
                witnesses: callers.into_values().collect(),
            },
        );
    }
    bodies.retain(|&target, s| {
        defs[s.rebuilt.symbol].is_some_and(|source| consistent(source, target))
    });
    Ok(out)
}
