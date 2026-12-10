//! Reusable cross-version research, separate from byte-identical build matching.
mod apply;
mod bindings;
mod features;
mod identity;
mod matcher;
mod model;
mod ordering;
mod presentation;
mod remap;
mod retrieval;
mod sequence;

use anyhow::{Context, Result, ensure};
use clap::{Args, Subcommand};
use model::*;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
};

#[derive(Args)]
pub struct Command {
    #[command(subcommand)]
    action: Action,
}

#[derive(Subcommand)]
enum Action {
    /// Cache binary features, importing boundaries from IDA once.
    Index(IndexArgs),
    /// Name a cached version without reindexing or matching.
    Label { index: PathBuf, name: String },
    /// Refresh readable output from saved matches, without running matching.
    Export {
        report: PathBuf,
        /// Read version names from their labeled indexes.
        #[arg(long, num_args=1..)]
        indexes: Vec<PathBuf>,
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Transfer assigned source names and match evidence to a target IDA database.
    Apply(apply::Args),
    /// Inventory or remap native address comments using an explicit crosswalk.
    Remap(remap::Args),
    /// Generate a target-address overlay from native matches, preserving source.
    Bindings(bindings::Args),
    /// Match two cached binaries and write matches.json / matches.csv.
    Pair {
        left: PathBuf,
        right: PathBuf,
        /// Use an intermediate version to recover additional correspondences.
        #[arg(long)]
        via: Option<PathBuf>,
        #[arg(short, long)]
        output: Option<PathBuf>,
        #[command(flatten)]
        tuning: Tuning,
    },
    /// Compare every pair and measure agreement through third versions.
    Matrix {
        #[arg(required=true, num_args=2..)]
        indexes: Vec<PathBuf>,
        #[arg(short, long, default_value = ".local/compare/matrix")]
        output: PathBuf,
        #[command(flatten)]
        tuning: Tuning,
    },
    /// Inspect a function by name or address in a saved comparison.
    Show {
        report: PathBuf,
        query: Option<String>,
        #[arg(long)]
        details: bool,
    },
    /// Evaluate matches against unique MAP names or an address mapping.
    Validate {
        report: PathBuf,
        left: PathBuf,
        right: PathBuf,
        #[arg(long)]
        truth: Option<PathBuf>,
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
}

#[derive(Args)]
struct IndexArgs {
    binary: PathBuf,
    /// Readable version name, such as "SR2HD 2026-08-11 (O+)".
    #[arg(long)]
    label: Option<String>,
    #[arg(long, conflicts_with = "db")]
    functions: Option<PathBuf>,
    #[arg(long)]
    db: Option<PathBuf>,
    /// Detailed DCC32 MAP for this binary.
    #[arg(long)]
    map: Option<PathBuf>,
    /// Original MAP when indexing a rebuild with a different layout.
    #[arg(long, requires = "map")]
    baseline_map: Option<PathBuf>,
    /// Pascal tree containing native routine annotations.
    #[arg(long)]
    source: Option<PathBuf>,
    /// Target overlay for source labels; otherwise use the source project's configuration.
    #[arg(long, requires = "source")]
    bindings: Option<PathBuf>,
    #[arg(short, long)]
    output: Option<PathBuf>,
}

#[derive(Args, Clone)]
struct Tuning {
    #[arg(short, long)]
    verbose: bool,
    #[arg(long, default_value_t=64, value_parser=clap::value_parser!(u32).range(4..=512))]
    candidates: u32,
    #[arg(long, default_value_t=10, value_parser=clap::value_parser!(u32).range(1..=30))]
    rounds: u32,
    /// Exact pairs to exclude from seed and virtual-role hints for evaluation.
    #[arg(long, default_value_t = 0)]
    holdout: usize,
    #[arg(long, default_value_t=6, value_parser=clap::value_parser!(u32).range(1..=64))]
    jobs: u32,
}
impl Tuning {
    fn options(&self) -> matcher::Options {
        matcher::Options {
            candidates: self.candidates as usize,
            rounds: self.rounds as usize,
            holdout: self.holdout,
            verbose: self.verbose,
        }
    }
}

fn read_index(path: &Path) -> Result<Index> {
    let index: Index = serde_json::from_slice(
        &fs::read(path).with_context(|| format!("Read index {}", path.display()))?,
    )?;
    ensure!(
        index.version == INDEX_VERSION,
        "Index {} needs rebuilding with compare index",
        path.display()
    );
    ensure!(!index.functions.is_empty(), "Empty function index");
    ensure!(
        index.functions.windows(2).all(|w| w[0].ea < w[1].ea),
        "Unsorted or duplicate function entries"
    );
    ensure!(
        index
            .functions
            .iter()
            .all(|f| f.coarse.len() == f.fine.len() && f.coarse.len() == f.ops.len()),
        "Inconsistent feature sequences"
    );
    Ok(index)
}

fn write_json(path: &Path, value: &impl serde::Serialize) -> Result<()> {
    if let Some(p) = path.parent()
        && !p.as_os_str().is_empty()
    {
        fs::create_dir_all(p)?;
    }
    // Write beside the destination so interrupted indexing never leaves a cache
    // that appears complete. Concurrent writers use different temporary names.
    let temporary = path.with_extension(format!("{}.tmp", std::process::id()));
    let mut writer = BufWriter::new(fs::File::create(&temporary)?);
    serde_json::to_writer(&mut writer, value)?;
    writer.write_all(b"\n")?;
    writer.flush()?;
    fs::rename(temporary, path)?;
    Ok(())
}

fn export_inventory(root: &Path, binary: &Path, db: Option<&Path>, hash: &str) -> Result<Vec<u8>> {
    let path = root.join(format!(".local/compare/inventories/{hash}.json"));
    if path.exists() && db.is_none() {
        return Ok(fs::read(path)?);
    }
    let database = db
        .map(Path::to_path_buf)
        .unwrap_or_else(|| root.join(format!(".local/compare/databases/{hash}.i64")));
    let snapshot = if database.exists() {
        pasmatch::inspect::ida::raw(root, &database, "comparison", serde_json::json!({}))?
    } else {
        ensure!(
            db.is_none(),
            "Database {} does not exist",
            database.display()
        );
        eprintln!("Analyzing {} with IDA", binary.display());
        pasmatch::inspect::ida::from_binary(
            root,
            binary,
            &database,
            "comparison",
            serde_json::json!({}),
        )?
    };
    write_json(&path, &snapshot)?;
    Ok(serde_json::to_vec(&snapshot)?)
}

struct BindingInput {
    path: PathBuf,
    target_hash: Option<String>,
    library_hash: Option<String>,
}

fn source_bindings(source: &Path, explicit: Option<&Path>) -> Result<Option<BindingInput>> {
    use pasmatch::project::{config::ProjectConfig, library::Library};
    let source = source.canonicalize()?;
    let directory = if source.is_dir() {
        source.as_path()
    } else {
        source.parent().context("Source directory missing")?
    };
    for root in directory.ancestors() {
        if !root.join("project.toml").is_file() {
            continue;
        }
        let config = ProjectConfig::read(root)?;
        let Some(tree) = config.project.source else {
            continue;
        };
        let tree = root.join(tree);
        if !tree.is_dir() || !source.starts_with(tree.canonicalize()?) {
            continue;
        }
        let path = explicit
            .map(Path::to_path_buf)
            .or_else(|| config.project.bindings.map(|p| root.join(p)));
        return path
            .map(|path| -> Result<_> {
                Ok(BindingInput {
                    path,
                    target_hash: if explicit.is_none() {
                        config.target.sha256
                    } else {
                        None
                    },
                    library_hash: Library::open(&root.join("reference/library_matches.json"))?
                        .input_sha256,
                })
            })
            .transpose();
    }
    Ok(explicit.map(|path| BindingInput {
        path: path.to_owned(),
        target_hash: None,
        library_hash: None,
    }))
}

fn index(root: &Path, args: IndexArgs) -> Result<()> {
    let IndexArgs {
        binary,
        label,
        functions,
        db,
        map,
        baseline_map,
        source,
        bindings,
        output,
    } = args;
    let (inventory, db, map, baseline, source, output) = (
        functions.as_deref(),
        db.as_deref(),
        map.as_deref(),
        baseline_map.as_deref(),
        source.as_deref(),
        output.as_deref(),
    );
    let binary = binary.canonicalize()?;
    let data = fs::read(&binary)?;
    let hash = features::digest(&data);
    let functions = if let Some(path) = inventory {
        fs::read(path)?
    } else {
        export_inventory(root, &binary, db, &hash)?
    };
    let binding_path = source
        .map(|source| source_bindings(source, bindings.as_deref()))
        .transpose()?
        .flatten();
    let bindings = binding_path
        .as_ref()
        .map(|input| -> Result<_> {
            let bindings = pasmatch::project::bindings::TargetBindings::open(&input.path)?;
            bindings
                .validate_inputs(input.target_hash.as_deref(), input.library_hash.as_deref())?;
            if baseline.is_none() {
                bindings.validate_inputs(Some(&hash), None)?;
            }
            Ok(bindings)
        })
        .transpose()?;
    let labels = features::Labels::load(map, baseline, source, bindings.as_ref())?;
    let mut inputs = serde_json::to_vec(&labels)?;
    inputs.extend_from_slice(hash.as_bytes());
    inputs.extend_from_slice(&INDEX_VERSION.to_le_bytes());
    // Semantic extraction changes also invalidate caches whose serialized feature
    // schema is unchanged (including dumped PEs and overlay-aware source labels).
    inputs.extend_from_slice(b"native-labels-and-dump-layout-v1");
    if let Some(input) = &binding_path {
        inputs.extend_from_slice(features::digest(&fs::read(&input.path)?).as_bytes());
    }
    inputs.extend_from_slice(features::digest(&functions).as_bytes());
    let recipe = features::digest(&inputs);
    let out = output.map(Path::to_path_buf).unwrap_or_else(|| {
        root.join(format!(
            ".local/compare/indexes/{}-{}.json",
            binary.file_stem().unwrap().to_string_lossy(),
            &hash[..12]
        ))
    });
    let cached = out.exists().then(|| read_index(&out).ok()).flatten();
    let label = label.or_else(|| cached.as_ref().map(|i| i.label.clone()));
    if let Some(mut cached) = cached
        && cached.recipe == recipe
    {
        if let Some(label) = label
            && cached.label != label
        {
            cached.label = label;
            write_json(&out, &cached)?;
        }
        println!(
            "{}: {} functions (cached)\nIndex: {}",
            cached.display_name(),
            cached.functions.len(),
            out.display()
        );
        return Ok(());
    }
    let start = std::time::Instant::now();
    let inventory: Inventory = serde_json::from_slice(&functions)?;
    let mut result = features::extract(&binary, &data, inventory, labels, recipe)?;
    result.label = label.unwrap_or_default();
    write_json(&out, &result)?;
    println!(
        "{}\n{} functions, {} instructions, {} classes · {:.1} s\nIndex: {}",
        result.display_name(),
        presentation::count(result.functions.len()),
        presentation::count(
            result
                .functions
                .iter()
                .map(|f| f.coarse.len())
                .sum::<usize>()
        ),
        result.vmts.len(),
        start.elapsed().as_secs_f64(),
        out.display()
    );
    if !result.unavailable_directories.is_empty() {
        println!(
            "Unavailable PE directories: {:?}",
            result.unavailable_directories
        );
    }
    if !result.unavailable_functions.is_empty() {
        println!(
            "Functions omitted because bytes are unavailable: {}",
            result.unavailable_functions.len()
        );
    }
    Ok(())
}

fn quote(s: &str) -> String {
    if s.contains([',', '"', '\r', '\n']) {
        format!("\"{}\"", s.replace('"', "\"\""))
    } else {
        s.into()
    }
}

fn write_report(dir: &Path, report: &Report) -> Result<()> {
    fs::create_dir_all(dir)?;
    write_json(&dir.join("matches.json"), report)?;
    fs::write(
        dir.join("summary.txt"),
        presentation::summary(report, false),
    )?;
    let mut out = BufWriter::new(fs::File::create(dir.join("matches.csv"))?);
    writeln!(
        out,
        "Function,Match,Unit,In source,From version,From address,To version,To address,From instructions,To instructions,From body covered,To body covered,Shared calls,Shared strings"
    )?;
    let labels = report.display_names();
    for r in &report.rows {
        let e = r.evidence;
        let fields = [
            r.name.clone(),
            presentation::status(r).into(),
            r.unit.clone(),
            if r.maintained { "Yes" } else { "No" }.into(),
            labels[0].clone(),
            address(r.source),
            labels[1].clone(),
            r.target.clone().unwrap_or_default(),
            r.instructions.to_string(),
            r.target
                .as_ref()
                .map_or_else(String::new, |_| r.target_instructions.to_string()),
            format!("{:.1}%", e.left_coverage * 100.),
            format!("{:.1}%", e.right_coverage * 100.),
            e.shared_edges.to_string(),
            r.shared_strings.join(" | "),
        ];
        writeln!(
            out,
            "{}",
            fields
                .iter()
                .map(|s| quote(s))
                .collect::<Vec<_>>()
                .join(",")
        )?;
    }
    out.flush()?;
    Ok(())
}

fn relabel(report: &mut Report, labels: &BTreeMap<String, String>) {
    for i in 0..2 {
        if let Some(label) = labels.get(&report.sha256[i]) {
            report.labels[i] = label.clone();
        }
    }
    if let Some(via) = &report.via
        && let Some(label) = labels.get(&via[1])
    {
        report.via_label = Some(label.clone());
    }
}

fn export(path: &Path, indexes: &[PathBuf], output: Option<&Path>) -> Result<()> {
    let labels: BTreeMap<_, _> = indexes
        .iter()
        .map(|p| {
            let i = read_index(p)?;
            Ok((i.sha256.clone(), i.display_name()))
        })
        .collect::<Result<_>>()?;
    let value: serde_json::Value = serde_json::from_slice(&fs::read(path)?)?;
    let out = output.unwrap_or_else(|| path.parent().unwrap_or(Path::new(".")));
    if value.get("rows").is_some() {
        let mut report: Report = serde_json::from_value(value)?;
        relabel(&mut report, &labels);
        write_report(out, &report)?;
        print!("{}", presentation::summary(&report, false));
    } else {
        let mut matrix = value;
        let mut reports = Vec::new();
        let mut versions = BTreeMap::new();
        for pair in matrix["pairs"]
            .as_array_mut()
            .context("Expected a comparison or matrix report")?
        {
            let dir = PathBuf::from(pair["result"].as_str().context("Missing pair results")?);
            let mut report: Report = serde_json::from_slice(&fs::read(dir.join("matches.json"))?)?;
            relabel(&mut report, &labels);
            let a = pair["left"].as_u64().context("Missing source version")?;
            let b = pair["right"].as_u64().context("Missing target version")?;
            let names = report.display_names();
            versions.insert(a, names[0].clone());
            versions.insert(b, names[1].clone());
            let dir = out.join(format!("{a}--{b}"));
            write_report(&dir, &report)?;
            pair["result"] = serde_json::json!(dir);
            pair["labels"] = serde_json::json!(names);
            reports.push(report);
        }
        matrix["versions"] = serde_json::json!(versions);
        write_json(&out.join("matrix.json"), &matrix)?;
        let text = presentation::matrix(&reports);
        fs::write(out.join("summary.txt"), &text)?;
        print!("{text}");
    }
    println!("\nSaved: {}", out.display());
    Ok(())
}

fn pair(left: &Index, right: &Index, via: Option<&Index>, options: matcher::Options) -> Report {
    let mut matcher = matcher::Matcher::new(left, right, options);
    matcher.fit();
    if let Some(via) = via {
        let mut a = matcher::Matcher::new(
            left,
            via,
            matcher::Options {
                holdout: 0,
                ..options
            },
        );
        a.fit();
        let first = a.assigned.clone();
        drop(a);
        let mut b = matcher::Matcher::new(
            via,
            right,
            matcher::Options {
                holdout: 0,
                ..options
            },
        );
        b.fit();
        let proposals: Vec<_> = first
            .iter()
            .enumerate()
            .filter_map(|(i, a)| {
                let a = (*a)?;
                let b = b.assigned[a.target]?;
                Some((i, b.target))
            })
            .collect();
        drop(b);
        let added = matcher.add_lineage(&proposals);
        eprintln!(
            "Using {}: +{} matches",
            via.display_name(),
            presentation::count(added)
        );
    }
    let mut report = matcher.report();
    report.via = via.map(|index| [index.binary.clone(), index.sha256.clone()]);
    report.via_label = via.map(Index::display_name);
    report
}

fn validate(
    report: &Report,
    left: &Index,
    right: &Index,
    truth: Option<&Path>,
) -> Result<Validation> {
    ensure!(
        report.sha256 == [left.sha256.clone(), right.sha256.clone()],
        "Report and validation indexes refer to different binaries"
    );
    let left_eas: BTreeSet<_> = left.functions.iter().map(|f| f.ea).collect();
    let right_eas: BTreeSet<_> = right.functions.iter().map(|f| f.ea).collect();
    let truth: BTreeMap<u32, u32> = if let Some(path) = truth {
        let values: BTreeMap<String, serde_json::Value> = serde_json::from_slice(&fs::read(path)?)?;
        values
            .into_iter()
            .map(|(a, b)| {
                Ok((
                    parse_address(&a)?,
                    if let Some(n) = b.as_u64() {
                        u32::try_from(n)?
                    } else {
                        parse_address(b.as_str().context("Expected address")?)?
                    },
                ))
            })
            .collect::<Result<_>>()?
    } else {
        let mut names: [BTreeMap<&str, BTreeSet<u32>>; 2] = Default::default();
        for (s, d) in [left, right].into_iter().enumerate() {
            for f in &d.functions {
                for name in f.name.split(" | ") {
                    if name.contains('.') && !name.starts_with("sub_") {
                        names[s].entry(name).or_default().insert(f.ea);
                    }
                }
            }
        }
        let mut proposals = BTreeMap::<u32, BTreeSet<u32>>::new();
        for (name, aa) in &names[0] {
            if aa.len() == 1
                && let Some(bb) = names[1].get(name)
                && bb.len() == 1
            {
                proposals
                    .entry(*aa.first().unwrap())
                    .or_default()
                    .insert(*bb.first().unwrap());
            }
        }
        proposals
            .into_iter()
            .filter(|(_, js)| js.len() == 1)
            .map(|(i, js)| (i, *js.first().unwrap()))
            .collect()
    };
    let rows: BTreeMap<_, _> = report.rows.iter().map(|r| (r.source, r)).collect();
    let mut validation = Validation::default();
    for (a, b) in truth {
        if left_eas.contains(&a) && right_eas.contains(&b) {
            validation.total += 1;
            if let Some(row) = rows.get(&a)
                && row.kind.is_some()
            {
                let found = parse_address(row.target.as_ref().unwrap())?;
                validation.matched += 1;
                if found == b {
                    validation.correct += 1;
                } else {
                    validation
                        .wrong
                        .push([address(a), address(b), address(found)]);
                }
            }
        }
    }
    Ok(validation)
}

pub fn run(root: &Path, command: Command) -> Result<i32> {
    match command.action {
        Action::Index(args) => index(root, args)?,
        Action::Apply(args) => apply::run(root, args)?,
        Action::Remap(args) => remap::run(args)?,
        Action::Bindings(args) => bindings::run(args)?,
        Action::Label { index, name } => {
            ensure!(!name.trim().is_empty(), "Version name cannot be empty");
            let mut data = read_index(&index)?;
            data.label = name.trim().into();
            write_json(&index, &data)?;
            println!("{}: {}", index.display(), data.label);
        }
        Action::Export {
            report,
            indexes,
            output,
        } => export(&report, &indexes, output.as_deref())?,
        Action::Pair {
            left,
            right,
            via,
            output,
            tuning,
        } => {
            let left = read_index(&left)?;
            let right = read_index(&right)?;
            let via = via.as_deref().map(read_index).transpose()?;
            let report = rayon::ThreadPoolBuilder::new()
                .num_threads(tuning.jobs as usize)
                .build()?
                .install(|| pair(&left, &right, via.as_ref(), tuning.options()));
            let out = output.unwrap_or_else(|| {
                root.join(format!(
                    ".local/compare/results/{}--{}",
                    &left.sha256[..12],
                    &right.sha256[..12]
                ))
            });
            write_report(&out, &report)?;
            print!("{}", presentation::summary(&report, tuning.verbose));
            println!("\nSaved: {}", out.display());
        }
        Action::Matrix {
            indexes,
            output,
            tuning,
        } => {
            let data: Vec<_> = indexes
                .iter()
                .map(|p| read_index(p))
                .collect::<Result<_>>()?;
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(tuning.jobs as usize)
                .build()?;
            let mut mappings = BTreeMap::<(usize, usize), BTreeMap<u32, u32>>::new();
            let mut results = Vec::new();
            let mut reports = Vec::new();
            for a in 0..data.len() {
                for b in a + 1..data.len() {
                    eprintln!(
                        "Comparing {} → {}",
                        data[a].display_name(),
                        data[b].display_name()
                    );
                    let report = pool.install(|| pair(&data[a], &data[b], None, tuning.options()));
                    let dir = output.join(format!("{a}--{b}"));
                    write_report(&dir, &report)?;
                    if tuning.verbose {
                        print!("{}", presentation::summary(&report, true));
                    }
                    let map: BTreeMap<_, _> = report
                        .rows
                        .iter()
                        .filter(|r| r.kind.is_some())
                        .map(|r| Ok((r.source, parse_address(r.target.as_ref().unwrap())?)))
                        .collect::<Result<_>>()?;
                    mappings.insert((b, a), map.iter().map(|(i, j)| (*j, *i)).collect());
                    mappings.insert((a, b), map);
                    results.push(serde_json::json!({"left":a,"right":b,"matched":report.matched,"functions":report.functions,"seconds":report.seconds,"by_kind":report.by_kind,"holdout":report.holdout,"labels":report.display_names(),"result":dir}));
                    reports.push(report);
                }
            }
            let mut triangles = Vec::new();
            for a in 0..data.len() {
                for b in a + 1..data.len() {
                    for c in b + 1..data.len() {
                        let (mut agree, mut conflict) = (0, Vec::new());
                        for (i, j) in &mappings[&(a, b)] {
                            if let (Some(k), Some(kk)) =
                                (mappings[&(b, c)].get(j), mappings[&(a, c)].get(i))
                            {
                                if k == kk {
                                    agree += 1;
                                } else {
                                    conflict.push([
                                        address(*i),
                                        address(*j),
                                        address(*k),
                                        address(*kk),
                                    ]);
                                }
                            }
                        }
                        triangles.push(serde_json::json!({"versions":[a,b,c],"agree":agree,"conflicts":conflict}));
                    }
                }
            }
            write_json(
                &output.join("matrix.json"),
                &serde_json::json!({"indexes":indexes,"versions":data.iter().enumerate().map(|(i,d)|(i.to_string(),d.display_name())).collect::<BTreeMap<_,_>>(),"pairs":results,"triangles":triangles}),
            )?;
            let text = presentation::matrix(&reports);
            fs::write(output.join("summary.txt"), &text)?;
            print!("{text}");
            println!("\nSaved: {}", output.display());
        }
        Action::Show {
            report,
            query,
            details,
        } => {
            let report: Report = serde_json::from_slice(&fs::read(report)?)?;
            if let Some(query) = query {
                let ea = parse_address(&query).ok();
                let query = query.to_lowercase();
                let mut found = false;
                for r in report
                    .rows
                    .iter()
                    .filter(|r| ea == Some(r.source) || r.name.to_lowercase().contains(&query))
                {
                    if found {
                        println!();
                    }
                    print!("{}", presentation::function(&report, r, details));
                    found = true;
                }
                ensure!(found, "No function matching {query}");
            } else {
                print!("{}", presentation::summary(&report, details));
            }
        }
        Action::Validate {
            report,
            left,
            right,
            truth,
            output,
        } => {
            let report: Report = serde_json::from_slice(&fs::read(report)?)?;
            let left = read_index(&left)?;
            let right = read_index(&right)?;
            let result = validate(&report, &left, &right, truth.as_deref())?;
            ensure!(
                result.total > 0,
                "No common validation identities; supply --truth"
            );
            println!(
                "{} correct, {} wrong, {} unresolved / {} known pairs",
                result.correct,
                result.wrong.len(),
                result.total - result.matched,
                result.total
            );
            if let Some(path) = output {
                write_json(&path, &result)?;
            } else {
                for row in &result.wrong {
                    println!("{} expected {} found {}", row[0], row[1], row[2]);
                }
            }
            return Ok(i32::from(!result.wrong.is_empty()));
        }
    }
    Ok(0)
}
