//! Audit the selected libraries in the real smart-linked image, not an old probe.
use super::*;
use pasmatch::matching::{self, Comparison, ExactBody};

#[derive(Serialize)]
pub(super) struct LibraryRoutine {
    pub unit: String,
    pub name: String,
    pub native: u32,
    pub native_bytes: usize,
    pub indexed_chunks: Vec<(u32, u32)>,
    pub candidates: Vec<u32>,
    pub rebuilt: Option<u32>,
    pub status: String,
    pub indexed_encoding_agrees: bool,
    pub comparison: Option<Comparison>,
    pub issue: Option<String>,
}
#[derive(Serialize)]
pub(super) struct Libraries {
    pub counts: BTreeMap<String, usize>,
    pub bytes: BTreeMap<String, usize>,
    pub routines: Vec<LibraryRoutine>,
    pub reference_pairs: Vec<references::ReferencePair>,
    pub uncatalogued: Vec<Value>,
}
#[allow(clippy::too_many_arguments)]
pub(super) fn audit(
    project: &Project,
    index: &NativeIndex,
    map: &MapFile,
    symbols: &Symbols,
    decoder: &Decoder,
    native_file: &[u8],
    rebuilt_file: &[u8],
    ownership: &Value,
) -> Result<Libraries> {
    let mut reverse = BTreeMap::<u32, BTreeSet<u32>>::new();
    let code: BTreeSet<_> = map
        .symbols
        .iter()
        .filter(|s| s.section == 1)
        .map(|s| s.address)
        .collect();
    for (&linked, &native) in &symbols.linked {
        if code.contains(&linked) {
            reverse.entry(native).or_default().insert(linked);
        }
    }
    let code: Vec<_> = code.into_iter().collect();
    let mut routines = Vec::new();
    let mut suggestions = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for row in project.library.routines(false) {
        let native = row.address;
        if !seen.insert(native) {
            continue;
        }
        let ranges = index
            .ranges
            .get(&native)
            .map_or_else(Vec::new, |r| r.spans());
        let native_bytes = ranges
            .iter()
            .find(|(a, _)| *a == native)
            .map_or(0, |(a, b)| (b - a) as usize);
        let candidates = reverse.get(&native);
        let rebuilt = candidates
            .filter(|c| c.len() == 1)
            .and_then(|c| c.first())
            .copied();
        let mut routine = LibraryRoutine {
            unit: row.unit.clone(),
            name: row.symbol.clone(),
            native,
            native_bytes,
            indexed_chunks: ranges.clone(),
            candidates: candidates.into_iter().flatten().copied().collect(),
            rebuilt,
            status: String::new(),
            indexed_encoding_agrees: false,
            comparison: None,
            issue: None,
        };
        routine.status = if ranges.is_empty() {
            "unindexed"
        } else if let Some(rebuilt) = rebuilt {
            let following = code
                .get(code.partition_point(|a| *a <= rebuilt))
                .copied()
                .unwrap_or(symbols.images[1].section_end(rebuilt)?);
            if let Some(&(_, end)) = ranges.iter().find(|(start, _)| *start == native) {
                routine.indexed_encoding_agrees = references::encoding(
                    native,
                    rebuilt,
                    end,
                    following,
                    symbols,
                    decoder,
                    &mut suggestions,
                )
                .unwrap_or(false);
            }
            let result = (|| -> Result<Comparison> {
                let original = matching::function(0, native, &ranges, symbols, decoder, false)?;
                if let Some(result) = ExactBody::from_function(&original)
                    .and_then(|b| b.compare(&routine.name, native, rebuilt, following, symbols))
                {
                    return Ok(result);
                }
                let original = matching::function(0, native, &ranges, symbols, decoder, true)?;
                let recovered = matching::function(
                    1,
                    rebuilt,
                    &[(rebuilt, following)],
                    symbols,
                    decoder,
                    true,
                )?;
                Ok(matching::compare(&routine.name, &original, &recovered))
            })();
            match result {
                Ok(result) => {
                    let status = if result.exact {
                        "exact"
                    } else if routine.indexed_encoding_agrees {
                        "reference-or-boundary"
                    } else if !result.unresolved.is_empty() {
                        "unresolved"
                    } else {
                        "different"
                    };
                    routine.comparison = Some(result);
                    status
                }
                Err(error) => {
                    routine.issue = Some(error.to_string());
                    "unresolved"
                }
            }
        } else if candidates.is_some_and(|c| c.len() > 1) {
            "ambiguous"
        } else {
            "unmapped"
        }
        .into();
        routines.push(routine);
    }
    routines.sort_by_key(|r| r.native);
    let mut counts = BTreeMap::new();
    let mut bytes = BTreeMap::new();
    for r in &routines {
        *counts.entry(r.status.clone()).or_default() += 1;
        *bytes.entry(r.status.clone()).or_default() += r.native_bytes;
    }
    Ok(Libraries {
        counts,
        bytes,
        uncatalogued: array(ownership, "functions")
            .iter()
            .filter(|f| {
                string(f, "category") == "stdlib"
                    && !seen.contains(&pasmatch::inspect::coverage::n(f, "ea"))
            })
            .cloned()
            .collect(),
        routines,
        reference_pairs: references::summarize(
            suggestions,
            symbols,
            map,
            native_file,
            rebuilt_file,
        )?,
    })
}
