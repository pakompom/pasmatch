//! One build-bound compiler/native diagnosis, through the existing compiler worker.
mod arguments;
mod correspondence;
pub mod model;
mod native;
#[cfg(test)]
mod tests;
use crate::worker::{Host, quote_windows, state};
use anyhow::{Context, Result, ensure};
use pasmatch::compiler::{
    build,
    worker::{Toolchain, winpath},
};
use pasmatch::{
    matching::session, native::index::NativeIndex, project::Project, util::write_changed,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

/// Recreate the source/DCU visibility used by the successful final build.
/// D7 can generate different layouts when it reloads a type from a DCU.
struct CachedUnitSources(Vec<(PathBuf, PathBuf)>);
impl CachedUnitSources {
    fn hold(directory: &Path, names: &[&str], selected: &str) -> Result<Self> {
        ensure!(
            !names.iter().any(|name| name.eq_ignore_ascii_case(selected)),
            "Tracing cached unit {selected} requires its source-stage build"
        );
        let held = directory.join("cached-source");
        fs::create_dir_all(&held)?;
        let mut result = Self(Vec::new());
        for name in names {
            let source = directory.join(format!("{name}.pas"));
            let destination = held.join(format!("{name}.pas"));
            ensure!(
                source.is_file() && source.with_extension("dcu").is_file(),
                "Cached unit {name} needs its successful staged source and DCU"
            );
            ensure!(
                !destination.exists(),
                "Cached source already held: {}",
                destination.display()
            );
            fs::rename(&source, &destination)?;
            result.0.push((source, destination));
        }
        Ok(result)
    }

    fn restore(&mut self) -> Result<()> {
        while let Some((source, held)) = self.0.last() {
            fs::rename(held, source)
                .with_context(|| format!("Restore cached source {}", source.display()))?;
            self.0.pop();
        }
        Ok(())
    }
}
impl Drop for CachedUnitSources {
    fn drop(&mut self) {
        if let Err(error) = self.restore() {
            eprintln!("{error:#}");
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn capture(
    host: &mut Host,
    tc: &Toolchain,
    source: &Path,
    directory: &Path,
    routine: &str,
    unit: &str,
    watch: Option<u32>,
    rebuild: bool,
) -> Result<Value> {
    ensure!(
        !routine.is_empty() && routine.len() < 256 && !routine.contains(['|', '\r', '\n']),
        "Invalid trace selector"
    );
    let harness = tc.cache.join("build/optimizer-host");
    fs::create_dir_all(&harness)?;
    let helper = harness.join("TraceCompiler.dpr");
    let maintained = include_bytes!("optimizer/TraceCompiler.dpr");
    write_changed(&helper, maintained)?;
    let built = state::compile(host, tc, &helper, &harness, false)?;
    ensure!(
        built["status"] == 0,
        "Tracer build failed: {}",
        built["output"]
    );
    let output = tc.state().join("optimizer.jsonl");
    // Trace the selected unit in the real project, reusing other DCUs.
    if !rebuild && source.file_stem().and_then(|s| s.to_str()) != Some(unit) {
        let unit = directory.join(format!("{unit}.pas"));
        ensure!(unit.is_file(), "Missing staged unit {}", unit.display());
        let compiled = unit.with_extension("dcu");
        if compiled.exists() {
            fs::remove_file(compiled)?;
        }
    }
    let compiler = tc
        .compiler_command(source, directory, rebuild)?
        .iter()
        .map(|a| quote_windows(a))
        .collect::<Vec<_>>()
        .join(" ");
    let mut arguments = vec![
        winpath(&helper.with_extension("exe")),
        compiler,
        routine.to_owned(),
        winpath(&output),
    ];
    if let Some(address) = watch {
        arguments.push(format!("${address:X}"));
    }
    let command = arguments
        .iter()
        .map(|a| quote_windows(a))
        .collect::<Vec<_>>()
        .join(" ");
    let start = Instant::now();
    let status = host.execute(&command, directory, &tc.state().join("optimizer.log"))?;
    ensure!(
        status == 0,
        "Compiler trace failed ({status}); {}",
        tc.state().join("optimizer.log").display()
    );
    let data = fs::read(output)?;
    let records = std::str::from_utf8(&data)?
        .lines()
        .map(serde_json::from_str::<Value>)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    Ok(
        json!({"records":records,"tracer":format!("{:x}",Sha256::digest(maintained)),"seconds":start.elapsed().as_secs_f64(),"reused":false,"status":0}),
    )
}
#[derive(Serialize, Deserialize)]
struct Artifact {
    schema: u32,
    identity: String,
    records: Vec<model::Record>,
    report: native::Report,
    original: pasmatch::matching::Function,
    rebuilt: pasmatch::matching::Function,
}
fn identity(
    tc: &Toolchain,
    directory: &Path,
    binary: &Path,
    index: &NativeIndex,
) -> Result<String> {
    let mut digest = Sha256::new();
    digest.update(b"independent-code-evidence-v2");
    digest.update(state::input_identity(tc, directory)?);
    digest.update(include_bytes!("optimizer/TraceCompiler.dpr"));
    digest.update(fs::read(binary)?);
    digest.update(serde_json::to_vec(&index.ranges)?);
    digest.update(fs::read(tc.root.join("reference/library_matches.json"))?);
    let evidence = tc.root.join("reference/native_code_evidence.json");
    if evidence.is_file() {
        digest.update(fs::read(evidence)?);
    }
    Ok(format!("{:x}", digest.finalize()))
}
#[allow(clippy::too_many_arguments)]
pub fn command(
    root: &Path,
    worker: Option<&str>,
    selector: &str,
    refresh: bool,
    watch: Option<&str>,
    layout: bool,
    rebuild: bool,
    as_json: bool,
) -> Result<i32> {
    let watch = watch
        .map(|value| {
            u32::from_str_radix(value.trim_start_matches("0x").trim_start_matches('$'), 16)
        })
        .transpose()
        .context("Watch address must be hexadecimal")?;
    let mut project = Project::open(root)?;
    let tc = Toolchain::load(root, worker)?;
    let selected = session::select(&project, &[selector.to_owned()])?;
    ensure!(selected.len() == 1, "Explain selects one routine");
    let selected = &selected[0];
    let declaration = project.routine(&format!("{:x}", selected.address))?;
    let program_main = project
        .bodies()?
        .iter()
        .any(|body| body.address == selected.address && body.program);
    let compiler_name = if program_main {
        selected.unit.clone()
    } else if let Some(local) = declaration.data.local_name.as_deref() {
        local.to_owned()
    } else {
        match (
            declaration.data.owner.as_deref(),
            declaration.data.method_name.as_deref(),
        ) {
            (Some(owner), Some(method)) => format!("{owner}.{method}"),
            _ => declaration.name,
        }
    };
    fs::create_dir_all(&tc.cache)?;
    let lock = fs::File::create(tc.cache.join("match.lock"))?;
    lock.try_lock()
        .context("A matching/diagnostic build is already active for this worker")?;
    let mut built = if layout {
        build::layout(&mut project, &tc)?
    } else {
        build::project(&mut project, &tc)?
    };
    ensure!(
        built.compilation.status == 0,
        "Build failed:\n{}\nFull compiler log: {}",
        built
            .compilation
            .output
            .lines()
            .filter(|s| s.contains(" Error:") || s.contains(" Fatal:"))
            .take(20)
            .collect::<Vec<_>>()
            .join("\n"),
        built.compilation.log.display()
    );
    let directory = &built.compilation.directory;
    let program = project.program_path()?;
    let source = directory.join(program.file_name().context("Missing program filename")?);
    let cached = project
        .settings
        .compiler
        .cached_units
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>();
    let mut held_sources = CachedUnitSources::hold(directory, &cached, &selected.unit)?;
    let index = NativeIndex::read(&project.root, &project.path("cache")?)?;
    let key = identity(&tc, directory, &project.path("binary")?, &index)?;
    let cache = tc.cache.join("optimizer");
    fs::create_dir_all(&cache)?;
    let path = cache.join(format!("{:08X}.json", selected.address));
    let staged_path = if source.file_stem().and_then(|s| s.to_str()) == Some(&selected.unit) {
        source.clone()
    } else {
        directory.join(format!("{}.pas", selected.unit))
    };
    let staged = fs::read(&staged_path)
        .with_context(|| format!("Read staged source {}", staged_path.display()))?;
    let (staged, _, _) = encoding_rs::WINDOWS_1251.decode(&staged);
    if !refresh
        && !rebuild
        && watch.is_none()
        && let Ok(bytes) = fs::read(&path)
        && let Ok(mut artifact) = serde_json::from_slice::<Artifact>(&bytes)
        && artifact.schema == 2
        && artifact.identity == key
    {
        // Reuse compiler observations, not the old analyzer's conclusion.
        let procedure = model::verify(&artifact.records, &compiler_name)?;
        let comparison =
            pasmatch::matching::compare(&compiler_name, &artifact.original, &artifact.rebuilt);
        artifact.report = native::diagnose(
            &procedure,
            &artifact.original,
            &artifact.rebuilt,
            &comparison,
            &staged,
        )?;
        held_sources.restore()?;
        print(&artifact, true, as_json)?;
        return Ok(0);
    }
    let capture = tc.request(
        "trace",
        json!({"source":source,"directory":directory,"routine":compiler_name,"unit":selected.unit,"watch":watch,"rebuild":rebuild}),
        Duration::from_secs(150),
    )?;
    ensure!(
        capture["tracer"]
            == format!(
                "{:x}",
                Sha256::digest(include_bytes!("optimizer/TraceCompiler.dpr"))
            ),
        "Tracer changed during capture; rerun explain"
    );
    let records: Vec<model::Record> = serde_json::from_value(capture["records"].clone())?;
    let procedure = model::verify(&records, &compiler_name)?;
    // Compare the exact image emitted by the traced compilation, not a stale report.
    built.compilation.image_data = fs::read(&built.compilation.executable)?;
    built.compilation.map_data = fs::read_to_string(&built.compilation.map)?;
    let mut compared = session::compare(
        &mut project,
        &built,
        &index,
        std::slice::from_ref(selected),
        None,
        true,
    )?;
    let (original, rebuilt) = compared
        .evidence
        .remove(&selected.address)
        .context("No decoded comparison evidence")?;
    let report = native::diagnose(
        &procedure,
        &original,
        &rebuilt,
        &compared.rows[0].2,
        &staged,
    )?;
    state::accept_traced_outputs(&tc, &source, directory)?;
    let artifact = Artifact {
        schema: 2,
        identity: key,
        records,
        report,
        original,
        rebuilt,
    };
    let temporary = path.with_extension("json.new");
    fs::write(&temporary, serde_json::to_vec(&artifact)?)?;
    fs::rename(temporary, &path)?;
    held_sources.restore()?;
    print(&artifact, false, as_json)?;
    Ok(0)
}
fn print(artifact: &Artifact, reused: bool, as_json: bool) -> Result<()> {
    if as_json {
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({"reused":reused,"evidence":artifact}))?
        );
    } else {
        println!("{}", artifact.report.render(reused));
        for record in &artifact.records {
            if let model::Event::Memory { fields } = &record.event {
                let phase = fields.get("phase").and_then(Value::as_str).unwrap_or("");
                if phase == "create" || phase == "write" {
                    println!(
                        "Memory {phase}: {:#x} = {:#x}, compiler {:#x}, {} line {}{}",
                        fields["address"].as_u64().unwrap_or(0),
                        fields["value"].as_u64().unwrap_or(0),
                        fields
                            .get("compiler_site")
                            .or_else(|| fields.get("eip"))
                            .and_then(Value::as_u64)
                            .unwrap_or(0),
                        fields["active_procedure"].as_str().unwrap_or(""),
                        fields["source_line"],
                        fields
                            .get("target_name")
                            .and_then(Value::as_str)
                            .map(|name| format!(", call {name}"))
                            .unwrap_or_default(),
                    );
                }
            }
        }
    }
    Ok(())
}
