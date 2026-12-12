//! Public command interface; every compiler/matcher path is native Rust.
use anyhow::{Context, Result, ensure};
use clap::{Args, Parser, Subcommand};
use pasmatch::{
    compiler::build,
    compiler::worker::Toolchain,
    inspect::coverage,
    inspect::ida,
    matching::report::number,
    matching::session,
    project::Project,
    util::{array, string},
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};
#[derive(Parser)]
#[command(
    name = "pasmatch",
    version,
    about = "Shared Delphi reconstruction toolchain"
)]
pub struct Cli {
    /// Project directory containing project.toml (defaults to the working directory).
    #[arg(short = 'C', long, global = true)]
    project: Option<PathBuf>,
    #[command(subcommand)]
    command: Command,
}
#[derive(Subcommand)]
enum Command {
    /// Extract PE resources and verified text Delphi forms, retaining native RTTI.
    Resources {
        binary: PathBuf,
        #[arg(long)]
        source: PathBuf,
        #[arg(long)]
        reference: PathBuf,
        #[arg(long, default_value = "windows-1251")]
        codepage: String,
    },
    /// Read original Delphi FB09 locals, source lines and class declarations.
    Td32 {
        binary: PathBuf,
        selector: String,
        #[arg(long = "type")]
        types: bool,
        #[arg(long)]
        lines: bool,
        /// Include assembly annotated with original source lines, locals and calls.
        #[arg(long)]
        asm: bool,
        #[arg(long)]
        json: bool,
        /// Compare selected procedure metadata with another FB09 executable.
        #[arg(long, value_name = "REBUILT", conflicts_with_all = ["types", "lines", "asm"])]
        compare: Option<PathBuf>,
    },
    /// Explain a mismatch using the stock D7 trace and both complete instruction streams.
    Explain {
        routine: String,
        #[arg(long)]
        worker: Option<String>,
        #[arg(long)]
        refresh: bool,
        /// Trace writes to a compiler-process byte from process startup (hex address).
        #[arg(long)]
        watch: Option<String>,
        /// Trace the full executable build without retained-address helpers.
        #[arg(long)]
        layout: bool,
        /// Trace a full -B compilation, including the preceding arena history.
        #[arg(long)]
        rebuild: bool,
        #[arg(long)]
        json: bool,
    },
    /// Index and match functions across game versions and compiler settings.
    Compare(pasmatch_compare::Command),
    /// Validate declarations and recovered bodies.
    Check,
    /// Refresh native function ranges from the annotated database.
    Index,
    /// Synchronize declarations with IDA.
    Sync(SyncArgs),
    /// Start, inspect or stop the persistent compiler.
    Worker {
        #[arg(value_parser=["start","status","stop","list"])]
        action: String,
        #[arg(long)]
        worker: Option<String>,
    },
    /// Compile the complete reconstruction project.
    Build {
        /// Build a named entry from [programs] with the project's shared units.
        #[arg(long)]
        program: Option<String>,
        #[arg(long)]
        worker: Option<String>,
    },
    /// Verify the whole executable against the pinned target.
    Verify,
    /// Export a progress report using the project's configured verification.
    Report {
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Audit full-file accounting, linked libraries, physical order and resources.
    Layout {
        #[arg(long)]
        worker: Option<String>,
        /// Audit an existing executable and its sibling .map without compiling.
        #[arg(long, conflicts_with = "worker")]
        executable: Option<PathBuf>,
        /// Inspect a native hexadecimal address and its byte/reference evidence.
        #[arg(long)]
        at: Option<String>,
        #[arg(long)]
        unit: Option<String>,
        #[arg(long)]
        details: bool,
        #[arg(long)]
        json: bool,
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Compile standalone Pascal into a private build directory.
    Compile {
        source: PathBuf,
        /// Compile a staged ANSI IDE tree in place inside the project cache.
        #[arg(long, conflicts_with = "units")]
        prepared: bool,
        #[arg(long)]
        units: Vec<PathBuf>,
        #[arg(long)]
        worker: Option<String>,
    },
    /// Compare native bytes, instructions and semantic signals.
    Match {
        source: Vec<String>,
        /// Discover candidate matches for a named program without a native index.
        #[arg(long, conflicts_with_all = ["fpc", "refresh_stock"])]
        program: Option<String>,
        /// Compare the last named program build without invoking the compiler.
        #[arg(long, requires = "program")]
        existing: bool,
        #[arg(long, conflicts_with = "source")]
        all: bool,
        /// Compare named i386 ELF routines using the project's [fpc] settings.
        #[arg(long, conflicts_with_all = ["worker", "refresh_stock"])]
        fpc: bool,
        /// Compare one rebuilt ELF executable, object, or directory of unit objects.
        #[arg(long, requires = "fpc")]
        objects: Option<PathBuf>,
        /// Override the native i386 ELF executable.
        #[arg(long, requires = "fpc")]
        native: Option<PathBuf>,
        /// Additional rebuilt-to-native symbol or constant bindings (TSV).
        #[arg(long, requires = "fpc")]
        alias: Vec<PathBuf>,
        /// Pair Pascal implementation headings with named native FPC bodies.
        #[arg(long, requires = "fpc")]
        source_pairs: bool,
        /// Corroborate source definitions with cross-build registration and class metadata (identity TSV).
        #[arg(long, requires = "source_pairs")]
        source_anchors: Option<PathBuf>,
        /// Recompile the stock comparison libraries and replace their saved matches.
        #[arg(long, requires = "all")]
        refresh_stock: bool,
        #[arg(short, long)]
        verbose: bool,
        #[arg(long)]
        details: bool,
        #[arg(long)]
        worker: Option<String>,
    },
    /// Inspect native Delphi VMT metadata.
    Vmt {
        selectors: Vec<String>,
        #[arg(long)]
        db: Option<PathBuf>,
        #[arg(long, conflicts_with = "selectors")]
        all: bool,
        #[arg(long)]
        json: bool,
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Audit declaration coverage and inferred unit brackets.
    Coverage {
        #[arg(long)]
        db: Option<PathBuf>,
        #[arg(long)]
        unit: Option<String>,
        #[arg(long)]
        json: bool,
        #[arg(short, long)]
        output: Option<PathBuf>,
        #[arg(long)]
        ranges: Option<PathBuf>,
        #[arg(long)]
        limits: Option<PathBuf>,
        #[arg(long)]
        annotate_ranges: bool,
        #[arg(long)]
        from_snapshot: Option<PathBuf>,
    },
    /// Audit entry-register homes and return cleanup.
    Signatures {
        #[arg(long)]
        db: Option<PathBuf>,
        #[arg(long)]
        headers: Option<PathBuf>,
        #[arg(long)]
        include_stdlib: bool,
        #[arg(long)]
        json: bool,
    },
    /// Measure unique native instruction storage.
    Sizes {
        #[arg(long)]
        db: Option<PathBuf>,
        #[arg(short, long)]
        output: PathBuf,
        #[arg(long)]
        save_snapshot: Option<PathBuf>,
        #[arg(long)]
        from_snapshot: Option<PathBuf>,
    },
}
#[derive(Args)]
struct SyncArgs {
    #[arg(value_parser=["check","diff","apply","header","manifest"])]
    command: String,
    #[arg(long)]
    headers: Option<PathBuf>,
    #[arg(long)]
    db: Option<PathBuf>,
    #[arg(long)]
    json: bool,
    #[arg(long)]
    details: bool,
    #[arg(long)]
    take_header: Vec<String>,
}
fn output(path: Option<&Path>, text: &str) -> Result<()> {
    if let Some(path) = path {
        fs::write(path, text)?;
    } else {
        print!("{text}");
    }
    Ok(())
}
fn csv(path: &Path, rows: &[Value], fields: &[&str], hex: &[&str]) -> Result<()> {
    let quote = |s: String| {
        if s.contains([',', '"', '\n', '\r']) {
            format!("\"{}\"", s.replace('"', "\"\""))
        } else {
            s
        }
    };
    let mut text = fields.join(",") + "\n";
    for row in rows {
        text += &fields
            .iter()
            .map(|k| {
                if hex.contains(k) {
                    format!("0x{:08X}", coverage::n(row, k))
                } else if let Some(s) = row[k].as_str() {
                    quote(s.into())
                } else if row[*k].is_null() {
                    String::new()
                } else {
                    row[*k].to_string()
                }
            })
            .collect::<Vec<_>>()
            .join(",");
        text.push('\n');
    }
    fs::write(path, text)?;
    Ok(())
}
fn named_program(root: &Path, name: &str) -> Result<pasmatch::project::config::Program> {
    pasmatch::project::config::ProjectConfig::read(root)?
        .programs
        .remove(name)
        .with_context(|| format!("Unknown program {name} in project.toml"))
}

pub fn run(root: &Path, args: &[String]) -> Result<i32> {
    let cli = Cli::parse_from(std::iter::once("pasmatch".to_string()).chain(args.iter().cloned()));
    let root = cli.project.as_deref().unwrap_or(root);
    match cli.command {
        Command::Resources {
            binary,
            source,
            reference,
            codepage,
        } => {
            let encoding = encoding_rs::Encoding::for_label(codepage.as_bytes())
                .with_context(|| format!("Unknown ANSI code page: {codepage}"))?;
            let summary =
                pasmatch::native::dfm::export_resources(&binary, &source, &reference, encoding)?;
            println!("{}", serde_json::to_string_pretty(&summary)?);
            Ok(0)
        }
        Command::Td32 {
            binary,
            selector,
            types,
            lines,
            asm,
            json,
            compare,
        } => pasmatch_tools::td32::command(
            &binary,
            &selector,
            types,
            lines,
            asm,
            json,
            compare.as_deref(),
        ),
        Command::Explain {
            routine,
            worker,
            refresh,
            watch,
            layout,
            rebuild,
            json,
        } => pasmatch_tools::optimizer::command(
            root,
            worker.as_deref(),
            &routine,
            refresh,
            watch.as_deref(),
            layout,
            rebuild,
            json,
        ),
        Command::Compare(args) => pasmatch_compare::run(root, args),
        Command::Worker { action, worker } => {
            let tc = Toolchain::load(root, worker.as_deref())?;
            if action == "list" {
                let cache = ProjectCache::load(root)?;
                let mut names = vec!["default".to_string()];
                if cache.path.join("workers").is_dir() {
                    for e in fs::read_dir(cache.path.join("workers"))? {
                        let e = e?;
                        if e.file_type()?.is_dir() {
                            names.push(e.file_name().to_string_lossy().into());
                        }
                    }
                }
                names.sort();
                for name in names {
                    let tc = Toolchain::load(root, Some(&name))?;
                    if let Some(state) = tc.status() {
                        print_worker(&tc, &state);
                    }
                }
                return Ok(0);
            }
            if action == "stop" {
                let result = tc.request("stop", json!({}), std::time::Duration::from_secs(5))?;
                println!(
                    "Compiler worker {}: {}",
                    tc.worker,
                    if result["stopped"] == true {
                        "stopped"
                    } else {
                        "stop requested"
                    }
                );
                return Ok(0);
            }
            let status = if action == "start" {
                Some(tc.start()?)
            } else {
                tc.status()
            };
            if let Some(status) = status {
                print_worker(&tc, &status);
                Ok(0)
            } else {
                println!("Compiler worker {} is not running", tc.worker);
                Ok(1)
            }
        }
        Command::Build { worker, program } => {
            let r = if let Some(name) = program {
                let program = named_program(root, &name)?;
                let tc = Toolchain::load(root, worker.or(program.worker.clone()).as_deref())?;
                build::program(&tc, &program)?
            } else {
                let tc = Toolchain::load(root, worker.as_deref())?;
                build::project(&mut Project::open(root)?, &tc)?.compilation
            };
            println!(
                "{}\nCompiler request {:.3}s; {}",
                r.output,
                r.seconds,
                r.executable.display()
            );
            Ok(r.status)
        }
        Command::Layout {
            worker,
            executable,
            at,
            unit,
            details,
            json,
            output: path,
        } => {
            output(
                path.as_deref(),
                &pasmatch_tools::layout::command(
                    root,
                    worker.as_deref(),
                    executable.as_deref(),
                    details,
                    unit.as_deref(),
                    json,
                    at.as_deref()
                        .map(|s| {
                            u32::from_str_radix(
                                s.trim_start_matches("0x").trim_start_matches('$'),
                                16,
                            )
                        })
                        .transpose()?,
                )?,
            )?;
            Ok(0)
        }
        Command::Compile {
            source,
            prepared,
            units,
            worker,
        } => {
            let tc = Toolchain::load(root, worker.as_deref())?;
            let r = if prepared {
                build::prepared(&tc, &source)?
            } else {
                build::source(&tc, &source, &units, None)?
            };
            let mut seen = std::collections::BTreeSet::new();
            for line in r
                .output
                .replace('\r', "\n")
                .lines()
                .map(str::trim)
                .filter(|l| {
                    !l.is_empty()
                        && !l.starts_with("Using a 32-bit prefix")
                        && !l.starts_with("Copyright (c)")
                })
            {
                if seen.insert(line) {
                    println!("{line}");
                }
            }
            println!("Compile {:.3}s; {}", r.seconds, r.log.display());
            Ok(r.status)
        }
        Command::Match {
            program: Some(name),
            existing,
            source,
            verbose,
            details,
            worker,
            ..
        } => {
            let program = named_program(root, &name)?;
            let worker = worker.or(program.worker.clone());
            let binary = root.join(&program.binary);
            ensure!(binary.is_file(), "Missing original {}", binary.display());
            let (dir, image, map) = if existing {
                let stem = program.entry.file_stem().context("Missing program name")?;
                let config = pasmatch::project::config::ProjectConfig::read(root)?;
                let cache = root.join(config.project.cache.context("Missing project cache")?);
                let dir = pasmatch::compiler::worker::worker_cache(&cache, worker.as_deref())?
                    .join("build")
                    .join(stem);
                let lock = fs::File::open(dir.join("compiler.lock"))
                    .with_context(|| format!("Build {name} before using --existing"))?;
                lock.try_lock_shared().context("Program is being rebuilt")?;
                let path = dir.join(stem);
                let image = fs::read(path.with_extension("exe"))
                    .with_context(|| format!("Build {name} before using --existing"))?;
                let map = fs::read_to_string(path.with_extension("map"))?;
                (dir, image, map)
            } else {
                let tc = Toolchain::load(root, worker.as_deref())?;
                let build = build::program(&tc, &program)?;
                if build.status != 0 {
                    eprintln!("{}", build.output);
                    return Ok(build.status);
                }
                (build.directory, build.image_data, build.map_data)
            };
            pasmatch::matching::discovery::report(
                root,
                &program,
                &dir,
                image,
                &map,
                &source,
                verbose || details,
            )?;
            Ok(0)
        }
        Command::Match {
            fpc: true,
            source,
            objects,
            native,
            alias,
            source_pairs,
            source_anchors,
            verbose,
            details,
            ..
        } => pasmatch_fpc::command(
            root,
            pasmatch_fpc::Options {
                objects: objects.as_deref(),
                native: native.as_deref(),
                aliases: &alias,
                selectors: &source,
                details: verbose || details,
                source_pairs,
                source_anchors: source_anchors.as_deref(),
            },
        ),
        Command::Match {
            source,
            refresh_stock,
            verbose,
            details,
            worker,
            ..
        } => session::command(
            root,
            worker.as_deref(),
            &source,
            details,
            verbose,
            refresh_stock,
        ),
        Command::Sync(args) => sync(root, args),
        Command::Index => {
            let p = ProjectCache::load(root)?;
            let count = pasmatch::native::index::NativeIndex::refresh(root, &p.database, &p.path)?;
            println!(
                "Indexed {} native functions and their coverage inventory",
                number(count)
            );
            Ok(0)
        }
        Command::Coverage {
            db,
            unit,
            json: as_json,
            output: out,
            ranges,
            limits,
            annotate_ranges,
            from_snapshot,
        } => {
            let mut p = Project::open(root)?;
            let snapshot = if let Some(path) = from_snapshot {
                serde_json::from_slice(&fs::read(path)?)?
            } else {
                ida::run(
                    root,
                    &db.unwrap_or(p.path("database")?),
                    "coverage",
                    json!({}),
                )?
            };
            let evidence =
                serde_json::from_slice(&fs::read(root.join("reference/unit_ownership.json"))?)?;
            let manifest = p.compiler.build()?;
            let report = coverage::report(&snapshot, &evidence, &manifest, &p.compiler.decls)?;
            let valid =
                array(&report, "conflicts").is_empty() && array(&report, "issues").is_empty();
            if let Some(unit) = &unit {
                ensure!(
                    !valid
                        || array(&report, "units")
                            .iter()
                            .any(|r| string(r, "unit").eq_ignore_ascii_case(unit)),
                    "No attributed unit named {unit:?}"
                );
            }
            output(
                out.as_deref(),
                &if as_json || !valid {
                    serde_json::to_string_pretty(&report)? + "\n"
                } else {
                    coverage_text(&report, unit.as_deref())
                },
            )?;
            if !valid {
                return Ok(2);
            }
            if let Some(path) = ranges {
                csv(
                    &path,
                    array(&report, "units"),
                    &[
                        "section",
                        "low",
                        "high",
                        "unit",
                        "category",
                        "total",
                        "declared",
                        "remaining",
                        "unnamed",
                        "named_only",
                        "header_name_only",
                        "bytes",
                        "declared_bytes",
                        "percent",
                        "byte_percent",
                    ],
                    &["low", "high"],
                )?;
            }
            if let Some(path) = limits {
                csv(
                    &path,
                    array(&report, "boundary_limits"),
                    &[
                        "unit",
                        "section",
                        "start_min",
                        "start_max",
                        "end_min",
                        "end_max",
                    ],
                    &["start_min", "start_max", "end_min", "end_max"],
                )?;
            }
            if annotate_ranges {
                let re = regex::Regex::new(r"(?m)^// Unit bracket \(inferred\):.*\n")?;
                for doc in &p.documents {
                    let text = re.replace_all(&doc.text, "");
                    let (first, rest) = text.split_once('\n').context("unit heading missing")?;
                    let mut comments = String::new();
                    for span in array(&report, "units").iter().filter(|r| {
                        doc.path
                            .file_stem()
                            .unwrap()
                            .to_string_lossy()
                            .eq_ignore_ascii_case(string(r, "unit"))
                    }) {
                        comments += &format!(
                            "// Unit bracket (inferred): {} 0x{:08X}..0x{:08X}; inclusive evidence, not full bounds. See reference/unit_coverage.md.\n",
                            string(span, "section"),
                            coverage::n(span, "low"),
                            coverage::n(span, "high")
                        );
                    }
                    let updated = format!("{first}\n{comments}{rest}");
                    if updated != doc.text {
                        fs::write(&doc.path, updated)?;
                    }
                }
            }
            Ok(0)
        }
        Command::Check => {
            let mut project = Project::open(root)?;
            let manifest = project.compiler.build()?;
            let bodies = project.bodies()?;
            println!(
                "{} {} native-bound bodies and {} unbound scaffold bodies validated.",
                header_summary(&manifest),
                bodies.iter().filter(|b| b.address != 0).count(),
                bodies.iter().filter(|b| b.address == 0).count()
            );
            Ok(0)
        }
        command @ (Command::Verify | Command::Report { .. }) => {
            if let Command::Report { output } = &command
                && session::saved_report(root, output.as_deref())?
            {
                return Ok(0);
            }
            let mut project = Project::open(root)?;
            if let Command::Report { output } = &command
                && session::full_report_enabled(&project)?
            {
                return session::progress(project, output.as_deref());
            }
            let progress_path = match command {
                Command::Report { output } => Some(match output {
                    Some(output) => root.join(output),
                    None => project.path("cache")?.join("report.json"),
                }),
                _ => None,
            };
            let verification_path = project.path("cache")?.join("verification.json");
            for path in progress_path
                .iter()
                .chain(std::iter::once(&verification_path))
            {
                match fs::remove_file(path) {
                    Ok(()) => (),
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
                    Err(error) => {
                        return Err(error)
                            .with_context(|| format!("Remove previous report {}", path.display()));
                    }
                }
            }
            use sha2::{Digest, Sha256};
            let worker = project.settings.compiler.layout_worker.as_deref();
            let tc = Toolchain::load(root, worker)?;
            tc.start()?;
            let built = build::layout(&mut project, &tc)?.compilation;
            ensure!(built.status == 0, "Compilation failed: {}", built.output);
            let expected = project
                .settings
                .target
                .sha256
                .as_deref()
                .context("target.sha256 missing")?;
            let digest = format!("{:x}", Sha256::digest(&built.image_data));
            let expected_size = project
                .settings
                .target
                .size
                .context("target.size missing")?;
            let mut identical =
                digest == expected && built.image_data.len() as u64 == expected_size;
            let original = project.path("binary")?;
            if original.exists() {
                identical &= fs::read(&original)? == built.image_data;
            }
            let report = json!({"build": project.settings.target.build, "bytes": built.image_data.len(), "sha256": digest, "expected_sha256": expected, "identical_file": identical});
            fs::write(verification_path, serde_json::to_vec_pretty(&report)?)?;
            ensure!(
                identical,
                "Whole-file verification failed: expected {expected}, got {digest}"
            );
            println!(
                "Verified {} bytes: {}",
                built.image_data.len(),
                built.executable.display()
            );
            if let Some(path) = progress_path {
                let report = pasmatch::inspect::progress::generate(&project, &built.image_data)?;
                pasmatch::util::write_changed(&path, &serde_json::to_vec_pretty(&report)?)?;
                println!(
                    "Progress: {} routines in {} source files; {}",
                    report["measures"]["total_functions"],
                    report["measures"]["total_units"],
                    path.display()
                );
            }
            Ok(0)
        }
        Command::Vmt {
            selectors,
            db,
            all,
            json: as_json,
            output: out,
        } => {
            let db = db.unwrap_or(ProjectCache::load(root)?.database);
            let report = pasmatch::inspect::vmt::report(
                root,
                &db,
                &selectors,
                all || !selectors.is_empty(),
            )?;
            output(
                out.as_deref(),
                &if as_json {
                    serde_json::to_string_pretty(&report)? + "\n"
                } else {
                    pasmatch::inspect::vmt::text(&report)
                },
            )?;
            Ok(0)
        }
        Command::Signatures {
            db,
            headers,
            include_stdlib,
            json: as_json,
        } => {
            let mut p = Project::with_source(root, headers.as_deref())?;
            let mut manifest = p.compiler.build()?;
            if !include_stdlib {
                manifest["functions"].as_array_mut().unwrap().retain(|f| {
                    coverage::category(&pasmatch::matching::symbols::unit(string(f, "source")))
                        != "stdlib"
                });
            }
            let rows = ida::run(
                root,
                &db.unwrap_or(p.path("database")?),
                "signatures",
                json!({"manifest":manifest}),
            )?;
            let report = pasmatch::inspect::signatures::audit(
                rows.as_array().context("Invalid signature observations")?,
            )?;
            if as_json {
                println!("{}", serde_json::to_string_pretty(&report)?);
            } else {
                println!(
                    "{} review candidates. Entry-home and cleanup checks, not complete ABI validation.",
                    array(&report, "findings").len()
                );
                for f in array(&report, "findings") {
                    println!(
                        "0x{:08X} {}: {}",
                        coverage::n(f, "ea"),
                        string(f, "name"),
                        f["problems"]
                    );
                }
            }
            Ok(0)
        }
        Command::Sizes {
            db,
            output,
            save_snapshot,
            from_snapshot,
        } => pasmatch::inspect::sizes::command(
            root,
            db.as_deref(),
            &output,
            save_snapshot.as_deref(),
            from_snapshot.as_deref(),
        ),
    }
}
struct ProjectCache {
    path: PathBuf,
    database: PathBuf,
}
impl ProjectCache {
    fn load(root: &Path) -> Result<Self> {
        let settings = pasmatch::project::config::ProjectConfig::read(root)?;
        Ok(Self {
            path: root.join(settings.project.cache.as_ref().context("cache missing")?),
            database: root.join(
                settings
                    .project
                    .database
                    .as_ref()
                    .context("database missing")?,
            ),
        })
    }
}
fn print_worker(tc: &Toolchain, state: &Value) {
    println!(
        "Compiler worker {} PID {}; {}; {} builds, {} traces; last operation {}",
        tc.worker,
        state["pid"],
        if tc.wibo {
            "wibo"
        } else {
            state["bottle"]
                .as_str()
                .or_else(|| state["prefix"].as_str())
                .unwrap_or("")
        },
        state["builds"],
        state["traces"].as_u64().unwrap_or(0),
        state["last_seconds"]
            .as_f64()
            .map(|n| format!("{n:.3}s"))
            .unwrap_or("—".into())
    );
    println!(
        "Runner startup: {:.2}s; active: {}",
        state["warmup_seconds"].as_f64().unwrap_or(0.),
        state["active"].as_str().unwrap_or("idle")
    );
}
fn header_summary(manifest: &Value) -> String {
    format!(
        "Headers: {} routines, {} type definitions, {} globals.",
        array(manifest, "functions").len(),
        array(manifest, "types").len(),
        array(manifest, "globals").len()
    )
}
fn sync(root: &Path, args: SyncArgs) -> Result<i32> {
    let mut p = Project::with_source(root, args.headers.as_deref())?;
    let manifest = p.compiler.build()?;
    match args.command.as_str() {
        "manifest" => {
            println!("{}", serde_json::to_string_pretty(&manifest)?);
            return Ok(0);
        }
        "header" => {
            println!("{}", string(&manifest, "forwards"));
            for row in array(&manifest, "types")
                .iter()
                .chain(array(&manifest, "functions"))
                .chain(array(&manifest, "globals"))
            {
                if !string(row, "decl").is_empty() {
                    println!("{}", string(row, "decl"));
                }
            }
            return Ok(0);
        }
        "check" => {
            if args.json {
                println!(
                    "{}",
                    json!({"types":array(&manifest,"types").len(),"functions":array(&manifest,"functions").len(),"globals":array(&manifest,"globals").len()})
                );
            } else {
                println!("{} Syntax and layouts OK.", header_summary(&manifest));
            }
            return Ok(0);
        }
        _ => (),
    }
    let db = args.db.unwrap_or(p.path("database")?);
    ensure!(
        !p.settings.analysis.scaffold_layouts,
        "Source still uses donor layouts; review them before synchronizing types with IDA"
    );
    let report = ida::run(
        root,
        &db,
        "sync",
        json!({"manifest":manifest,"apply":args.command=="apply","take_headers":args.take_header}),
    )?;
    let entries = array(&report, "entries");
    let conflicts = entries
        .iter()
        .filter(|r| string(r, "status") == "conflict")
        .count();
    if args.json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!("{}", header_summary(&manifest));
        let changes = entries
            .iter()
            .filter(|r| ["create", "update", "remove"].contains(&string(r, "status")))
            .count();
        if conflicts > 0 {
            println!("Nothing applied: {conflicts} annotation conflicts.");
        } else if changes == 0 {
            println!("No changes needed; all header declarations are synchronized.");
        } else {
            println!(
                "{} {changes} annotation changes.",
                if report["applied"] == true {
                    "Applied"
                } else {
                    "Would apply"
                }
            );
        }
        for row in entries
            .iter()
            .filter(|r| args.details || string(r, "status") == "conflict")
            .take(if args.details { usize::MAX } else { 10 })
        {
            println!("  {:10} {}", string(row, "status"), string(row, "key"));
            if args.details {
                for key in ["baseline", "before", "after"] {
                    if let Some(v) = row.get(key) {
                        println!("    {key}: {v}");
                    }
                }
            }
        }
        if conflicts > 0 {
            println!(
                "Update the headers to keep the IDA edit, or use --take-header KEY to choose the header."
            );
        }
        if report["saved"] == true {
            println!("Saved {}", db.display());
        }
    }
    Ok(if conflicts > 0 { 2 } else { 0 })
}
fn coverage_text(report: &Value, unit: Option<&str>) -> String {
    let total = &report["total"];
    let mut lines = vec![
        "Delphi function coverage (current IDB / maintained headers)".into(),
        format!(
            "{} functions; {} declared ({}%); {} outside headers.",
            number(coverage::n(total, "total") as usize),
            number(coverage::n(total, "declared") as usize),
            total["percent"],
            number(coverage::n(total, "remaining") as usize)
        ),
        "Declared means a maintained interface, not a fully understood implementation.".into(),
        "Unit spans are inclusive evidence brackets, not complete allocation boundaries.".into(),
        "".into(),
        "Category          Total  Declared  Remaining  Unnamed  Coverage".into(),
    ];
    if let Some(warning) = coverage::inventory_warning(report) {
        lines.insert(1, warning);
    }
    for key in coverage::CATEGORIES {
        let r = &report["categories"][key];
        lines.push(format!(
            "{key:17} {:5} {:9} {:10} {:8} {:8.1}%",
            coverage::n(r, "total"),
            coverage::n(r, "declared"),
            coverage::n(r, "remaining"),
            coverage::n(r, "unnamed"),
            r["percent"].as_f64().unwrap_or(0.)
        ));
    }
    lines
        .push("\nUnit                     Inclusive bracket       Total  Done  Left  Done%".into());
    let mut units = array(report, "units")
        .iter()
        .filter(|r| {
            unit.map_or(string(r, "category") == "game_engine", |u| {
                string(r, "unit").eq_ignore_ascii_case(u)
            })
        })
        .collect::<Vec<_>>();
    units.sort_by_key(|r| std::cmp::Reverse(coverage::n(r, "remaining")));
    for r in units
        .into_iter()
        .take(if unit.is_some() { usize::MAX } else { 40 })
    {
        lines.push(format!(
            "{:24} {:08X}..{:08X} {:5} {:5} {:5} {:5.1}%",
            string(r, "unit"),
            coverage::n(r, "low"),
            coverage::n(r, "high"),
            coverage::n(r, "total"),
            coverage::n(r, "declared"),
            coverage::n(r, "remaining"),
            r["percent"].as_f64().unwrap_or(0.)
        ));
    }
    if let Some(unit) = unit {
        let missing = array(report, "missing_native_methods")
            .iter()
            .filter(|r| string(r, "unit").eq_ignore_ascii_case(unit))
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            lines.push(
                "\nCallable VMT targets missing from the function inventory (size unknown):".into(),
            );
            for row in missing {
                let classes = array(row, "references")
                    .iter()
                    .map(|r| string(r, "class"))
                    .collect::<std::collections::BTreeSet<_>>();
                lines.push(format!(
                    "{:08X} {}",
                    coverage::n(row, "address"),
                    classes.into_iter().collect::<Vec<_>>().join(", ")
                ));
            }
        }
        lines.push("\nUnmapped routines by size (address, bytes, direct callers, name):".into());
        let mut rows = array(report, "functions")
            .iter()
            .filter(|r| {
                string(r, "unit").eq_ignore_ascii_case(unit)
                    && !["declared", "name_only"].contains(&string(r, "status"))
                    && r["import_thunk"] != true
            })
            .collect::<Vec<_>>();
        rows.sort_by_key(|r| std::cmp::Reverse(coverage::n(r, "size")));
        for r in rows {
            lines.push(format!(
                "{:08X} {:7} {:5} {}",
                coverage::n(r, "ea"),
                coverage::n(r, "size"),
                coverage::n(r, "callers"),
                string(r, "name")
            ));
        }
    }
    lines.join("\n") + "\n"
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coverage_text_exposes_missing_callable_entries_separately_from_indexed_totals() {
        let report = json!({"total":{"total":1,"declared":1,"remaining":0,"percent":100.0},
            "categories":{},"units":[],"functions":[],"missing_native_methods":[
                {"address":0x501234,"unit":"Space","category":"game_engine",
                    "references":[{"class":"TShip"}]}]});
        let text = coverage_text(&report, Some("Space"));
        assert!(text.contains("Native inventory incomplete"));
        assert!(text.contains("game/engine: 1"));
        assert!(text.contains("size unknown") && text.contains("00501234 TShip"));
        assert!(text.contains("1 functions; 1 declared"));
    }

    #[test]
    fn layout_existing_executable_skips_worker_options() {
        let parsed = Cli::try_parse_from([
            "pasmatch",
            "layout",
            "--executable",
            "ordinary game.exe",
            "--json",
        ])
        .unwrap();
        assert!(matches!(
            parsed.command,
            Command::Layout { executable: Some(path), json: true, .. }
                if path == Path::new("ordinary game.exe")
        ));
        assert!(
            Cli::try_parse_from([
                "pasmatch",
                "layout",
                "--executable",
                "game.exe",
                "--worker",
                "d6u2",
            ])
            .is_err()
        );
        assert!(matches!(
            Cli::try_parse_from(["pasmatch", "layout"]).unwrap().command,
            Command::Layout {
                executable: None,
                ..
            }
        ));
    }
}
