//! Generate target overlays without rewriting maintained source annotations.
use super::{features, model::*};
use anyhow::{Context, Result, ensure};
use pasmatch::{
    native::{
        image::Image,
        resources::{self, Key, PackageInfo},
        x86::{Decoder, Instruction},
    },
    project::bindings::{library_references, references},
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[derive(clap::Args)]
pub struct Args {
    /// Native baseline-to-target comparison, never a reconstructed build pair.
    report: PathBuf,
    #[arg(long)]
    source: PathBuf,
    #[arg(long)]
    library: Option<PathBuf>,
    #[arg(long)]
    left_functions: PathBuf,
    #[arg(long)]
    right_functions: PathBuf,
    /// Compose a previous baseline-to-left overlay when walking older releases.
    #[arg(long)]
    previous: Option<PathBuf>,
    #[arg(short, long)]
    output: PathBuf,
}

#[derive(Default, Deserialize, Serialize)]
struct Overlay {
    version: u32,
    baseline: String,
    target: String,
    #[serde(default)]
    sha256: [String; 2],
    #[serde(default)]
    validation: String,
    addresses: BTreeMap<String, Option<u32>>,
    #[serde(default)]
    symbols: BTreeMap<String, Option<u32>>,
    /// Reviewed native identities survive regeneration of automatic candidates.
    #[serde(default)]
    overrides: BTreeMap<String, Option<u32>>,
    #[serde(default)]
    end_overrides: BTreeMap<String, Option<u32>>,
    /// Target-local, instruction-verified thunks are not composed across versions.
    #[serde(default)]
    aliases: BTreeMap<String, u32>,
    /// Native-only library rows need fresh proof when moving to another target.
    #[serde(default)]
    library_matches: Vec<Value>,
    #[serde(default)]
    ends: BTreeMap<String, Option<u32>>,
    #[serde(default)]
    owners: BTreeMap<String, u32>,
    #[serde(default)]
    evidence: BTreeMap<String, String>,
}

#[derive(Default)]
struct Votes(BTreeMap<u32, BTreeMap<u32, BTreeSet<u32>>>);
impl Votes {
    fn add(&mut self, source: u32, target: u32, parent: u32) {
        self.0
            .entry(source)
            .or_default()
            .entry(target)
            .or_default()
            .insert(parent);
    }
    fn unique(&self, source: u32) -> Option<u32> {
        let candidates = self.0.get(&source)?;
        (candidates.len() == 1).then(|| *candidates.first_key_value().unwrap().0)
    }
}

fn decode(decoder: &Decoder, image: &Image, function: &Boundary) -> Result<Vec<Instruction>> {
    let entry_end = function
        .chunks
        .iter()
        .find(|(a, _)| *a == function.ea)
        .context("Missing entry chunk")?
        .1;
    let mut heads = function.instructions.clone();
    heads.sort_unstable();
    heads.dedup();
    heads.sort_by_key(|(a, _)| (!(*a >= function.ea && *a < entry_end), *a));
    let mut result = Vec::new();
    for (ea, size) in heads {
        result.extend(decoder.decode(ea, image.read_exact(ea, size as usize)?)?);
    }
    Ok(result)
}

/// Exact pair fingerprints retain opcode/register bytes. Recheck each physical
/// instruction after masking encoded image pointers and relative branch targets
/// before transferring its operands or sites; a normalized score alone cannot
/// justify address arithmetic within changed functions.
fn equivalent(left: &Image, a: &Instruction, right: &Image, b: &Instruction) -> bool {
    let normalize = |image: &Image, ins: &Instruction| {
        let mut bytes = ins.bytes.clone();
        for (offset, _) in features::absolute_operands(image, ins) {
            bytes[offset..offset + 4].fill(0);
        }
        if (ins.call || ins.jump) && ins.imm_size != 0 {
            let start = ins.imm_offset as usize;
            let end = start + ins.imm_size as usize;
            if end <= bytes.len() {
                bytes[start..end].fill(0);
            }
        }
        bytes
    };
    a.id == b.id && normalize(left, a) == normalize(right, b)
}

fn source_files(path: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if path.is_dir() {
        for entry in fs::read_dir(path)? {
            source_files(&entry?.path(), out)?;
        }
    } else if matches!(
        path.extension().and_then(|s| s.to_str()),
        Some("pas" | "dpr")
    ) {
        out.push(path.to_owned());
    }
    Ok(())
}

fn map_key(map: &BTreeMap<String, Option<u32>>) -> Result<BTreeMap<u32, Option<u32>>> {
    map.iter()
        .map(|(k, v)| Ok((parse_address(k)?, *v)))
        .collect()
}

fn package_units(data: &[u8], image: &Image) -> Result<Option<BTreeSet<String>>> {
    let Ok(resources) = resources::read(data, image) else {
        return Ok(None);
    };
    let Some(package) = resources
        .iter()
        .find(|r| matches!(&r.name,Key::Name(name) if name.eq_ignore_ascii_case("PACKAGEINFO")))
    else {
        return Ok(None);
    };
    Ok(Some(
        PackageInfo::parse(package.data)?
            .units
            .into_iter()
            .map(|u| u.name.to_ascii_lowercase())
            .collect(),
    ))
}

fn preserve_reviewed(out: &mut Overlay, saved: Overlay) -> Result<()> {
    ensure!(
        saved.version == out.version
            && saved.sha256 == out.sha256
            && saved.baseline == out.baseline
            && saved.target == out.target,
        "Existing output bindings describe a different baseline/target; choose a new output path"
    );
    out.symbols.extend(saved.symbols);
    out.overrides = saved.overrides;
    out.end_overrides = saved.end_overrides;
    out.aliases = saved.aliases;
    out.library_matches = saved.library_matches;
    for (key, target) in &out.overrides {
        let key = address(parse_address(key)?);
        out.addresses.insert(key.clone(), *target);
        out.evidence
            .insert(key, "reviewed native identity override".into());
    }
    for (key, target) in &out.end_overrides {
        let key = address(parse_address(key)?);
        out.ends.insert(key.clone(), *target);
        out.evidence.insert(
            format!("end:{key}"),
            "reviewed native exclusive end override".into(),
        );
    }
    Ok(())
}

pub fn run(args: Args) -> Result<()> {
    let report: Report = serde_json::from_slice(&fs::read(&args.report)?)?;
    let left_inventory: Inventory = serde_json::from_slice(&fs::read(args.left_functions)?)?;
    let right_inventory: Inventory = serde_json::from_slice(&fs::read(args.right_functions)?)?;
    ensure!(
        left_inventory.sha256 == report.sha256[0] && right_inventory.sha256 == report.sha256[1],
        "Comparison and function inventories describe different binaries"
    );
    let left_data = fs::read(&report.binaries[0])?;
    let right_data = fs::read(&report.binaries[1])?;
    ensure!(
        features::digest(&left_data) == report.sha256[0]
            && features::digest(&right_data) == report.sha256[1],
        "Comparison binaries changed since indexing"
    );
    let (left, _) = features::image(&left_data)?;
    let (right, _) = features::image(&right_data)?;
    let absent_units = match (
        package_units(&left_data, &left)?,
        package_units(&right_data, &right)?,
    ) {
        (Some(a), Some(b)) => a.difference(&b).cloned().collect::<BTreeSet<_>>(),
        _ => BTreeSet::new(),
    };
    let left_functions: BTreeMap<_, _> =
        left_inventory.functions.iter().map(|f| (f.ea, f)).collect();
    let right_functions: BTreeMap<_, _> = right_inventory
        .functions
        .iter()
        .map(|f| (f.ea, f))
        .collect();
    let previous: Option<Overlay> = args
        .previous
        .as_ref()
        .map(|p| -> Result<_> { Ok(serde_json::from_slice(&fs::read(p)?)?) })
        .transpose()?;
    if let Some(old) = &previous {
        ensure!(old.version == 1, "Unsupported previous binding format");
        ensure!(
            old.sha256[1] == report.sha256[0],
            "Previous overlay target is not this comparison's left binary"
        );
    }
    let previous_addresses = previous
        .as_ref()
        .map(|p| map_key(&p.addresses))
        .transpose()?;
    let previous_ends = previous.as_ref().map(|p| map_key(&p.ends)).transpose()?;
    let left_address = |old: u32, end: bool| -> Option<u32> {
        match &previous_addresses {
            None => Some(old),
            Some(points) => {
                if end {
                    previous_ends
                        .as_ref()
                        .and_then(|ends| ends.get(&old))
                        .copied()
                        .flatten()
                } else {
                    points.get(&old).copied().flatten()
                }
            }
        }
    };

    let mut files = Vec::new();
    source_files(&args.source, &mut files)?;
    files.sort();
    let mut required = BTreeSet::new();
    for path in files {
        for r in references(&fs::read_to_string(&path)?, &path.to_string_lossy())? {
            required.insert((r.address, r.end));
        }
    }
    if let Some(path) = &args.library {
        for r in library_references(&serde_json::from_slice(&fs::read(path)?)?) {
            required.insert((r.address, r.end));
        }
    }
    let wanted: BTreeSet<_> = required
        .iter()
        .filter_map(|(ea, end)| left_address(*ea, *end))
        .collect();
    let mut points = BTreeMap::<u32, u32>::new();
    let mut basis = BTreeMap::<u32, String>::new();
    let mut rejected = BTreeMap::<u32, String>::new();
    let mut end_votes = Votes::default();
    let mut operands = Votes::default();
    let mut sites = Votes::default();
    let mut class_votes = Votes::default();
    let by_name = |image: &Image| {
        let mut names = BTreeMap::<String, Vec<u32>>::new();
        for (ea, class) in image.classes() {
            names.entry(class.name).or_default().push(ea);
        }
        names
    };
    let target_classes = by_name(&right);
    for (name, addresses) in by_name(&left) {
        if let (Some(&a), Some(targets)) = (
            addresses.first().filter(|_| addresses.len() == 1),
            target_classes.get(&name),
        ) && let [b] = targets.as_slice()
        {
            class_votes.add(a, *b, a);
        }
    }
    let decoder = Decoder::new()?;
    let mut exact_decoded = 0;
    let mut unavailable = 0;
    for row in &report.rows {
        let (Some(target), Some(kind)) = (&row.target, row.kind) else {
            continue;
        };
        // A lineage relation is not a function identity and must not bind source.
        if kind == Kind::Lineage {
            continue;
        }
        if absent_units.contains(&row.unit.to_ascii_lowercase()) {
            rejected.insert(
                row.source,
                format!(
                    "native unit {} absent from target PACKAGEINFO; moved identity needs review",
                    row.unit
                ),
            );
            continue;
        }
        let target = parse_address(target)?;
        points.insert(row.source, target);
        basis.insert(
            row.source,
            format!(
                "native function candidate: {}",
                serde_json::to_value(kind)?.as_str().unwrap()
            ),
        );
        let (Some(a), Some(b)) = (
            left_functions.get(&row.source),
            right_functions.get(&target),
        ) else {
            continue;
        };
        if a.chunks.len() == 1 && b.chunks.len() == 1 {
            end_votes.add(a.chunks[0].1, b.chunks[0].1, row.source);
        }
        if kind != Kind::Exact {
            continue;
        }
        let (Ok(ai), Ok(bi)) = (decode(&decoder, &left, a), decode(&decoder, &right, b)) else {
            unavailable += 1;
            continue;
        };
        if ai.len() != bi.len()
            || !ai
                .iter()
                .zip(&bi)
                .all(|(a, b)| equivalent(&left, a, &right, b))
        {
            continue;
        }
        exact_decoded += 1;
        for (a, b) in ai.iter().zip(&bi) {
            if wanted.contains(&a.address) {
                sites.add(a.address, b.address, row.source);
            }
            if wanted.contains(&a.end()) {
                end_votes.add(a.end(), b.end(), row.source);
            }
            let ap = features::absolute_operands(&left, a);
            let bp: BTreeMap<_, _> = features::absolute_operands(&right, b).into_iter().collect();
            for (offset, av) in ap {
                if let Some(&bv) = bp.get(&offset) {
                    operands.add(av, bv, row.source);
                }
            }
        }
    }
    // Delphi global-reference cells store absolute pointers. Their matched
    // instruction uses identify the cells; the native pointer values identify
    // the underlying globals without relying on names or a fixed layout delta.
    let mut referents = Votes::default();
    for &cell in operands.0.keys() {
        let Some(target) = operands.unique(cell) else {
            continue;
        };
        if !left.absolute_pointer(cell) || !right.absolute_pointer(target) {
            continue;
        }
        if let (Some(a), Some(b)) = (left.u32(cell), right.u32(target))
            && left.section(a).is_some()
            && right.section(b).is_some()
        {
            referents.add(a, b, cell);
        }
    }
    let mut combined = Votes::default();
    for votes in [&sites, &operands, &referents, &class_votes] {
        for (&source, targets) in &votes.0 {
            for (&target, parents) in targets {
                for &parent in parents {
                    combined.add(source, target, parent);
                }
            }
        }
    }
    for &source in combined.0.keys() {
        if points.contains_key(&source) || rejected.contains_key(&source) {
            continue;
        }
        if let Some(target) = combined.unique(source) {
            points.insert(source, target);
            let label = if sites.0.contains_key(&source) {
                "instruction site in exact body"
            } else if class_votes.0.contains_key(&source) {
                "unique native VMT class identity"
            } else if operands.0.contains_key(&source) {
                "absolute operand in exact body"
            } else {
                "pointer in matched native reference cell"
            };
            basis.insert(source, label.into());
        }
    }
    // Preserve all function identities for the next neighboring-version pass.
    if previous.is_none() {
        required.extend(report.rows.iter().map(|r| (r.source, false)));
    } else if let Some(old) = &previous_addresses {
        required.extend(old.keys().map(|ea| (*ea, false)));
    }
    let id = |i: usize| {
        Path::new(&report.binaries[i])
            .file_stem()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned()
    };
    let mut out = Overlay {
        version: 1,
        baseline: previous.as_ref().map_or_else(|| id(0), |p| p.baseline.clone()),
        target: id(1),
        sha256: [previous.as_ref().map_or_else(|| report.sha256[0].clone(), |p| p.sha256[0].clone()),report.sha256[1].clone()],
        validation: "Native identity candidates; normalized-exact pairs are not source rebuild byte-match certificates.".into(),
        ..Overlay::default()
    };
    if let Some(old) = &previous {
        for (name, previous_target) in &old.symbols {
            out.symbols.insert(
                name.clone(),
                previous_target.and_then(|ea| points.get(&ea).copied()),
            );
        }
    }
    for (old, end) in required {
        let left_ea = left_address(old, end);
        let mapped = left_ea.and_then(|a| {
            if end {
                end_votes.unique(a)
            } else {
                points.get(&a).copied()
            }
        });
        let key = address(old);
        if end {
            out.ends.insert(key.clone(), mapped);
        } else {
            out.addresses.insert(key.clone(), mapped);
        }
        let explanation = left_ea
            .and_then(|a| {
                if end {
                    mapped.map(|_| "exclusive function/instruction end".into())
                } else {
                    basis.get(&a).or_else(|| rejected.get(&a)).cloned()
                }
            })
            .unwrap_or_else(|| {
                if left_ea.is_none() {
                    "unresolved in previous target"
                } else {
                    "no unique native correspondence"
                }
                .into()
            });
        out.evidence.insert(
            if end {
                format!("end:{key}")
            } else {
                key.clone()
            },
            explanation,
        );
        if let Some(ea) = left_ea
            && let Some(owner) = left_inventory
                .functions
                .iter()
                .find(|f| f.chunks.iter().any(|(a, b)| *a <= ea && ea < *b))
        {
            let baseline_owner = if let Some(old_points) = &previous_addresses {
                old_points
                    .iter()
                    .find_map(|(old, new)| (*new == Some(owner.ea)).then_some(*old))
            } else {
                Some(owner.ea)
            };
            if let Some(owner) = baseline_owner {
                out.owners.insert(key, owner);
            }
        }
    }
    if args.output.exists() {
        let saved: Overlay = serde_json::from_slice(&fs::read(&args.output)?)
            .context("Read existing binding overlay before preserving reviewed identities")?;
        preserve_reviewed(&mut out, saved)?;
    }
    let assigned = out.addresses.values().filter(|v| v.is_some()).count();
    let unresolved = out.addresses.len() - assigned;
    super::write_json(&args.output, &out)?;
    println!(
        "{assigned} mapped addresses; {unresolved} unresolved; {} exclusive ends; {exact_decoded} exact bodies inspected; {unavailable} unreadable pairs",
        out.ends.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn conflicting_native_uses_do_not_choose_the_majority() {
        let mut votes = Votes::default();
        votes.add(0x100, 0x200, 1);
        votes.add(0x100, 0x200, 2);
        assert_eq!(votes.unique(0x100), Some(0x200));
        votes.add(0x100, 0x300, 3);
        assert_eq!(votes.unique(0x100), None);
    }
    #[test]
    fn reviewed_overrides_are_hash_pinned_and_keep_ends_separate() -> Result<()> {
        let mut output = Overlay {
            version: 1,
            baseline: "a".into(),
            target: "b".into(),
            sha256: ["left".into(), "right".into()],
            ..Overlay::default()
        };
        output.addresses.insert("0x00001000".into(), Some(0x2000));
        let mut saved = Overlay {
            version: 1,
            baseline: "a".into(),
            target: "b".into(),
            sha256: ["left".into(), "right".into()],
            ..Overlay::default()
        };
        saved.overrides.insert("0x1000".into(), Some(0x3000));
        saved.end_overrides.insert("0x1000".into(), Some(0x2ff0));
        saved.symbols.insert("Unit.NativeOnly".into(), Some(0x4000));
        saved.aliases.insert("0x5000".into(), 0x4000);
        saved.library_matches.push(serde_json::json!({"unit":"Types","symbol":"Types.NativeOnly","address":"0x6000","end":"0x6010"}));
        preserve_reviewed(&mut output, saved)?;
        assert_eq!(output.addresses["0x00001000"], Some(0x3000));
        assert_eq!(output.ends["0x00001000"], Some(0x2ff0));
        assert_eq!(output.symbols["Unit.NativeOnly"], Some(0x4000));
        assert_eq!(output.aliases["0x5000"], 0x4000);
        assert_eq!(output.library_matches[0]["symbol"], "Types.NativeOnly");
        let wrong = Overlay {
            version: 1,
            baseline: "a".into(),
            target: "b".into(),
            sha256: ["left".into(), "changed".into()],
            ..Overlay::default()
        };
        assert!(preserve_reviewed(&mut output, wrong).is_err());
        assert_eq!(output.addresses["0x00001000"], Some(0x3000));
        Ok(())
    }
    #[test]
    fn instruction_sites_require_identical_register_and_constant_bytes() -> Result<()> {
        let image = Image::fixture(0x1000, vec![0; 128], vec![]);
        let decoder = Decoder::new()?;
        let a = decoder.decode(0x1000, &[0xb8, 1, 0, 0, 0])?;
        let b = decoder.decode(0x1020, &[0xb8, 2, 0, 0, 0])?;
        let c = decoder.decode(0x1020, &[0xb9, 1, 0, 0, 0])?;
        assert!(!equivalent(&image, &a[0], &image, &b[0]));
        assert!(!equivalent(&image, &a[0], &image, &c[0]));
        Ok(())
    }
}
