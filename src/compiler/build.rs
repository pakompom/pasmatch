//! Build generated or standalone Delphi sources and capture immutable linked inputs.
use crate::{
    compiler::staging::{self, Bindings},
    compiler::worker::Toolchain,
    pascal::lexer::scan,
    project::{Project, config::Program},
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{ErrorKind, Write},
    path::{Component, Path, PathBuf},
    time::Duration,
};

#[derive(Serialize)]
pub struct Build {
    pub directory: PathBuf,
    pub executable: PathBuf,
    pub map: PathBuf,
    pub log: PathBuf,
    pub output: String,
    pub status: i32,
    pub seconds: f64,
    pub reused: bool,
    #[serde(skip)]
    pub image_data: Vec<u8>,
    #[serde(skip)]
    pub map_data: String,
}
pub struct ProjectBuild {
    pub compilation: Build,
    pub bindings: Bindings,
}
use crate::util::write_changed as write;

fn binary_asset(path: &Path, bytes: &[u8]) -> bool {
    path.extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("res") || e.eq_ignore_ascii_case("obj"))
        || bytes.starts_with(b"TPF0")
        || path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("dfm"))
            && bytes.starts_with(&[0xff, 10, 0])
        || path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("dfm"))
            && bytes.starts_with(&[0, 0, 0, 0, 32, 0, 0, 0])
}

fn is_compiler_input(path: &Path) -> bool {
    super::assets::is_asset(path)
        || path
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("pas"))
}

fn vendor_sources<'a>(
    target: &Path,
    roots: impl IntoIterator<Item = (Option<&'a Toolchain>, &'a Path)>,
) -> Result<std::collections::BTreeMap<PathBuf, Vec<u8>>> {
    fn visit(
        encoding: Option<&Toolchain>,
        root: &Path,
        target: &Path,
        seen: &mut std::collections::BTreeMap<PathBuf, Vec<u8>>,
    ) -> Result<()> {
        for entry in fs::read_dir(root)? {
            let path = entry?.path();
            if path.is_dir() {
                visit(encoding, &path, target, seen)?;
            } else if is_compiler_input(&path) {
                let bytes = fs::read(&path)?;
                let bytes = if let Some(tc) = encoding.filter(|_| !binary_asset(&path, &bytes)) {
                    source_bytes(tc, &bytes)
                        .with_context(|| format!("Staging vendor source {}", path.display()))?
                } else {
                    bytes
                };
                let dest = target.join(path.file_name().unwrap());
                if let Some(previous) = seen.insert(dest.clone(), bytes.clone()) {
                    ensure!(
                        previous == bytes,
                        "Conflicting vendor filenames: {}",
                        dest.display()
                    );
                }
            }
        }
        Ok(())
    }
    let mut seen = std::collections::BTreeMap::new();
    for (encoding, root) in roots {
        visit(encoding, root, target, &mut seen)?;
    }
    Ok(seen)
}

pub fn source_bytes(tc: &Toolchain, bytes: &[u8]) -> Result<Vec<u8>> {
    let encoded = if let Some(label) = &tc.source_encoding {
        let encoding = encoding_rs::Encoding::for_label(label.as_bytes())
            .with_context(|| format!("Unknown compiler source encoding: {label}"))?;
        let text = std::str::from_utf8(bytes).context("Maintained Pascal source must be UTF-8")?;
        let (encoded, _, errors) = encoding.encode(text);
        ensure!(
            !errors,
            "Source contains characters not representable in {label}"
        );
        encoded.into_owned()
    } else {
        bytes.to_vec()
    };
    if !tc.source_crlf {
        return Ok(encoded);
    }
    // D5 recognizes CRLF as a source line boundary; LF-only generated files
    // otherwise appear as one line and exceed its 1023-character limit.
    // Normalize existing CRLF too, so repeated staging is idempotent.
    let mut result = Vec::with_capacity(encoded.len());
    for (i, &byte) in encoded.iter().enumerate() {
        if byte == b'\n' && (i == 0 || encoded[i - 1] != b'\r') {
            result.push(b'\r');
        }
        result.push(byte);
    }
    Ok(result)
}

fn stage_asset(tc: &Toolchain, source: &Path, target: &Path) -> Result<()> {
    let form_reference = tc.form_resources.as_deref().filter(|_| {
        source
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("dfm"))
    });
    if let Some(reference) = form_reference
        && crate::native::dfm::stage_form(source, target, reference)?
    {
        return Ok(());
    }
    if source.canonicalize()? == target && tc.source_encoding.is_none() && !tc.source_crlf {
        return Ok(());
    }
    let bytes = fs::read(source)?;
    let bytes = if binary_asset(source, &bytes) {
        bytes
    } else {
        let edited = form_reference
            .map(|reference| crate::native::dfm::edited_text(source, reference))
            .transpose()?
            .flatten();
        source_bytes(tc, edited.as_deref().unwrap_or(&bytes))?
    };
    write(target, &bytes)
}

// Both entry points call this while holding their compiler lock, so image and
// MAP bytes always describe the same compilation even after another build starts.
fn compile(
    tc: &Toolchain,
    source: &Path,
    directory: PathBuf,
    executable: PathBuf,
    prepared: bool,
) -> Result<Build> {
    let result = tc.request(
        "compile",
        json!({"source":source,"directory":directory,"prepared":prepared}),
        Duration::from_secs(150),
    )?;
    let status = result["status"]
        .as_i64()
        .context("missing compiler status")? as i32;
    let map = executable.with_extension("map");
    let image_data = if status == 0 {
        fs::read(&executable).with_context(|| format!("Read {}", executable.display()))?
    } else {
        Vec::new()
    };
    // Portable IDE configurations may omit their MAP. Generated matching builds
    // require one; never return stale linked inputs after a failed staged build.
    let map_data = if prepared {
        fs::read_to_string(&map).unwrap_or_default()
    } else if status == 0 {
        fs::read_to_string(&map).with_context(|| format!("Read {}", map.display()))?
    } else {
        String::new()
    };
    Ok(Build {
        log: directory.join("compiler.log"),
        directory,
        executable,
        map,
        output: result["output"].as_str().unwrap_or("").into(),
        status,
        seconds: result["seconds"].as_f64().unwrap_or(0.),
        reused: result["reused"].as_bool().unwrap_or(false),
        image_data,
        map_data,
    })
}

/// Compile an already-prepared portable IDE tree in place, without re-encoding,
/// flattening unit paths or substituting its designer form files.
pub fn prepared(tc: &Toolchain, source: &Path) -> Result<Build> {
    let source = source.canonicalize()?;
    let directory = source
        .parent()
        .context("Source directory missing")?
        .to_path_buf();
    tc.compiler_command(&source, &directory, true)?;
    let lock = File::create(directory.join("compiler.lock"))?;
    lock.try_lock()
        .context("A compilation in this directory is already running")?;
    let package = source
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("dpk"));
    let outputs = if tc.no_config {
        Vec::new()
    } else {
        super::worker::config_paths(&source, if package { "-LE" } else { "-E" })
    };
    let executable = outputs
        .last()
        .unwrap_or(&directory)
        .join(source.file_stem().unwrap())
        .with_extension(if package { "bpl" } else { "exe" });
    compile(tc, &source, directory, executable, true)
}

pub fn supports_source_aliases(tc: &Toolchain) -> bool {
    tc.wibo || tc.bottle.is_none()
}

pub(super) fn validate_source_alias(name: &str, alias: &str) -> Result<()> {
    let directory = alias
        .strip_prefix("D:/")
        .context("Expected a staged D:/ source alias")?;
    let safe_name = |part: &str| {
        !part.is_empty()
            && !part.starts_with('.')
            && !part.ends_with('.')
            && part
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"._-".contains(&c))
    };
    ensure!(
        safe_name(name)
            && name
                .rsplit_once('.')
                .is_some_and(|(unit, ext)| { !unit.is_empty() && ext.eq_ignore_ascii_case("pas") })
            && directory.split('/').all(safe_name)
            && directory.rsplit('/').next() == Some(name),
        "Invalid source alias {name} to {alias}"
    );
    Ok(())
}

fn stage_source_aliases(
    inputs: &mut BTreeMap<PathBuf, Vec<u8>>,
    aliases: &BTreeMap<String, String>,
) -> Result<()> {
    for (name, alias) in aliases {
        validate_source_alias(name, alias)?;
        let source = inputs
            .get(Path::new(name))
            .with_context(|| format!("Stock source alias has no staged unit {name}"))?
            .clone();
        ensure!(
            inputs.insert(PathBuf::from(alias), source).is_none(),
            "Duplicate stock source alias {alias}"
        );
    }
    Ok(())
}

fn build_slot(index: usize, inputs: &BTreeMap<PathBuf, Vec<u8>>) -> String {
    let mut digest = Sha256::new();
    for (name, bytes) in inputs {
        digest.update(name.as_os_str().as_encoded_bytes());
        digest.update([0]);
        digest.update((bytes.len() as u64).to_le_bytes());
        digest.update(bytes);
    }
    format!("{index}-{:x}", digest.finalize())
}

fn create_real_subdirectory(directory: &Path, relative: &Path) -> Result<PathBuf> {
    let mut path = directory.to_path_buf();
    for component in relative.components() {
        let Component::Normal(name) = component else {
            anyhow::bail!("Invalid staged stock directory {}", relative.display());
        };
        path.push(name);
        match fs::create_dir(&path) {
            Ok(()) => (),
            Err(error) if error.kind() == ErrorKind::AlreadyExists => {
                ensure!(
                    fs::symlink_metadata(&path)?.is_dir(),
                    "Invalid stock directory {}",
                    path.display()
                );
            }
            Err(error) => return Err(error.into()),
        }
    }
    Ok(path)
}

fn write_immutable_input(directory: &Path, relative: &Path, bytes: &[u8]) -> Result<()> {
    let parent = create_real_subdirectory(
        directory,
        relative.parent().context("Missing alias parent")?,
    )?;
    let path = parent.join(relative.file_name().context("Missing alias filename")?);
    match File::options().write(true).create_new(true).open(&path) {
        Ok(mut file) => file.write_all(bytes)?,
        Err(error) if error.kind() == ErrorKind::AlreadyExists => {
            ensure!(
                fs::symlink_metadata(&path)?.is_file() && fs::read(&path)? == bytes,
                "Stock source differs from its content-addressed input at {}",
                path.display()
            );
        }
        Err(error) => return Err(error.into()),
    }
    Ok(())
}

/// Stage a standalone reference with the selected DCUs and any listed upstream sources.
pub fn stock_reference(
    tc: &Toolchain,
    source: &Path,
    index: usize,
    vendor_roots: &[PathBuf],
    preserve_source_bytes: bool,
    source_aliases: &BTreeMap<String, String>,
) -> Result<(Build, BTreeSet<String>)> {
    ensure!(
        source
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("dpr") || e.eq_ignore_ascii_case("dpk")),
        "A stock reference must be a .dpr or .dpk: {}",
        source.display()
    );
    ensure!(
        source_aliases.is_empty() || supports_source_aliases(tc),
        "Stock source aliases require wibo or a Wine prefix without a named bottle"
    );
    let encoding = (!preserve_source_bytes).then_some(tc);
    let mut inputs = vendor_sources(
        Path::new(""),
        vendor_roots.iter().map(|root| (encoding, root.as_path())),
    )?;
    let vendor_units = inputs
        .keys()
        .filter(|name| {
            name.extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("pas"))
        })
        .map(|name| {
            name.file_stem()
                .unwrap()
                .to_string_lossy()
                .to_ascii_lowercase()
        })
        .collect();
    // Both runners expose this directory as D: while compiling, so DCC sees
    // the original diagnostic source path.
    stage_source_aliases(&mut inputs, source_aliases)?;
    let entry = source
        .file_name()
        .context("Missing stock reference filename")?;
    inputs.insert(PathBuf::from(entry), source_bytes(tc, &fs::read(source)?)?);
    for entry in fs::read_dir(
        source
            .parent()
            .context("Missing stock reference directory")?,
    )? {
        let path = entry?.path();
        if path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("inc"))
        {
            let bytes = source_bytes(tc, &fs::read(&path)?)?;
            let name = path.file_name().unwrap();
            ensure!(
                inputs
                    .get(Path::new(name))
                    .is_none_or(|existing| *existing == bytes),
                "Conflicting stock reference include: {}",
                path.display()
            );
            inputs.insert(PathBuf::from(name), bytes);
        }
    }
    let config = source.with_extension("cfg");
    let has_config = config.try_exists()?;
    if has_config {
        let name = config
            .file_name()
            .context("Missing stock config filename")?;
        inputs.insert(PathBuf::from(name), source_bytes(tc, &fs::read(&config)?)?);
    }
    // A changed compiler configuration or removed upstream unit needs a clean DCU set.
    let slot = if vendor_roots.is_empty() && source_aliases.is_empty() && !has_config {
        index.to_string()
    } else {
        build_slot(index, &inputs)
    };
    let relative = Path::new("build/stock-library").join(slot);
    let directory = if source_aliases.is_empty() {
        let path = tc.cache.join(relative);
        fs::create_dir_all(&path)?;
        path
    } else {
        create_real_subdirectory(&tc.cache.canonicalize()?, &relative)?
    };
    let lock = File::create(directory.join("stock-reference.lock"))?;
    lock.try_lock()
        .context("A stock reference build is already running")?;
    for (name, bytes) in inputs {
        if source_aliases.is_empty() {
            write(&directory.join(name), &bytes)?;
        } else {
            write_immutable_input(&directory, &name, &bytes)?;
        }
    }
    let build = prepared(tc, &directory.join(entry))?;
    ensure!(
        build.status == 0,
        "Stock reference compilation failed for {}: {}",
        source.display(),
        build.output
    );
    Ok((build, vendor_units))
}

pub fn source(
    tc: &Toolchain,
    source: &Path,
    units: &[PathBuf],
    directory: Option<&Path>,
) -> Result<Build> {
    source_with_program(tc, source, units, directory, None)
}

/// Compile a named program in its own cache slot, including its private units.
pub fn program(tc: &Toolchain, program: &Program) -> Result<Build> {
    program.validate()?;
    ensure!(
        program.defines.is_empty() || !tc.no_config,
        "Program defines require compiler.no_config = false"
    );
    let source = tc.root.join(&program.entry);
    let units: Vec<_> = program.units.iter().map(|dir| tc.root.join(dir)).collect();
    tc.start()?;
    source_with_program(tc, &source, &units, None, Some(program))
}

fn stage_directory(
    tc: &Toolchain,
    dir: &Path,
    target: &Path,
    vendor: &BTreeMap<PathBuf, Vec<u8>>,
) -> Result<()> {
    for file in fs::read_dir(dir).with_context(|| format!("Reading {}", dir.display()))? {
        let file = file?.path();
        if is_compiler_input(&file) && file.is_file() {
            let dest = target.join(file.file_name().unwrap());
            // Cached vendor files have already been encoded for DCC32.
            if vendor.contains_key(&dest) && file.canonicalize()? == dest {
                continue;
            }
            stage_asset(tc, &file, &dest)?;
        }
    }
    Ok(())
}

/// Derive resources from the current program sources, never from a previous build.
fn form_directives(dir: &Path) -> Result<String> {
    let mut forms = BTreeSet::new();
    let mut units = BTreeSet::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if !path.is_file() {
            continue;
        }
        if path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("pas"))
        {
            units.insert(path.file_stem().unwrap().to_string_lossy().to_lowercase());
        } else if path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("dfm"))
        {
            forms.insert(path);
        }
    }
    let mut text = String::new();
    for form in forms {
        if units.contains(&form.file_stem().unwrap().to_string_lossy().to_lowercase()) {
            continue;
        }
        let name = form
            .file_name()
            .and_then(|s| s.to_str())
            .context("Non-UTF-8 form filename")?;
        ensure!(
            !name.contains(['{', '}', '\'', '\r', '\n', '\\', ':', '*']),
            "Invalid form resource name {name:?}"
        );
        if name.contains(char::is_whitespace) {
            text.push_str(&format!("{{$R '{name}'}}\n"));
        } else {
            text.push_str(&format!("{{$R {name}}}\n"));
        }
    }
    Ok(text)
}

fn stage_program(tc: &Toolchain, source: &Path, entry: &Path, program: &Program) -> Result<()> {
    let target = entry.parent().unwrap();
    let dir = source.parent().unwrap();
    // Keep program-local units and resources ahead of shared and vendor sources.
    stage_directory(tc, dir, target, &BTreeMap::new())?;
    let cfg = if program.defines.is_empty() {
        String::new()
    } else {
        format!("-D{}\n", program.defines.join(";"))
    };
    write(
        &entry.with_extension("cfg"),
        &source_bytes(tc, cfg.as_bytes())?,
    )?;
    if let Some(include) = &program.forms_include {
        let text = form_directives(dir)?;
        write(&target.join(include), &source_bytes(tc, text.as_bytes())?)?;
    }
    Ok(())
}

fn source_with_program(
    tc: &Toolchain,
    source: &Path,
    units: &[PathBuf],
    directory: Option<&Path>,
    program: Option<&Program>,
) -> Result<Build> {
    let source = source.canonicalize()?;
    let heading = scan(&fs::read_to_string(&source)?, &source.to_string_lossy())?;
    let extension = if heading
        .iter()
        .find(|t| ["program", "library"].contains(&t.value.to_lowercase().as_str()))
        .is_some_and(|t| t.value.to_lowercase() == "library")
    {
        "dll"
    } else {
        "exe"
    };
    let target = directory
        .map(PathBuf::from)
        .unwrap_or_else(|| tc.cache.join("build").join(source.file_stem().unwrap()));
    fs::create_dir_all(&target)?;
    let target = target.canonicalize()?;
    let lock = File::create(target.join("compiler.lock"))?;
    lock.try_lock()
        .context("A compilation in this directory is already running")?;
    let vendor = vendor_sources(
        &target,
        tc.vendor_sources
            .iter()
            .map(|root| (Some(tc), root.as_path()))
            .chain(
                tc.raw_vendor_sources
                    .iter()
                    .map(|root| (None, root.as_path())),
            ),
    )?;
    let entry = target.join(source.file_name().unwrap());
    if source != entry || tc.source_encoding.is_some() || tc.source_crlf {
        write(&entry, &source_bytes(tc, &fs::read(&source)?)?)?;
    }
    if program.is_none() {
        stage_directory(tc, source.parent().unwrap(), &target, &vendor)?;
    }
    for dir in units {
        stage_directory(tc, dir, &target, &vendor)?;
    }
    for name in tc.vendor_source_aliases.keys() {
        ensure!(
            vendor.contains_key(&target.join(name)),
            "No staged vendor source named {name}"
        );
    }
    for (path, bytes) in vendor {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if let Some(alias) = tc.vendor_source_aliases.get(name) {
            // DCC checks its current directory before any -U directory. An older
            // flat build may still contain the unit there and shadow the alias.
            ensure!(
                target.starts_with(tc.cache.canonicalize()?),
                "Source alias outside compiler cache"
            );
            let alias = Path::new(alias);
            create_real_subdirectory(&target, alias.parent().unwrap())?;
            let destination = target.join(alias);
            if let Ok(metadata) = fs::symlink_metadata(&destination) {
                ensure!(
                    metadata.is_file(),
                    "Invalid vendor source alias {}",
                    destination.display()
                );
            }
            write(&destination, &bytes)?;
            if path.try_exists()? {
                fs::remove_file(&path)?;
            }
        } else {
            write(&path, &bytes)?;
        }
    }
    if let Some(program) = program {
        stage_program(tc, &source, &entry, program)?;
    }
    if let Some(reference) = &tc.form_resources {
        crate::native::dfm::stage_directives(&target, reference)?;
    }
    let executable = target
        .join(source.file_stem().unwrap())
        .with_extension(extension);
    compile(tc, &entry, target, executable, false)
}

pub fn project(project: &mut Project, tc: &Toolchain) -> Result<ProjectBuild> {
    let retain_all = !matches_linked_image(project);
    project_with_retention(project, tc, retain_all)
}

pub fn matches_linked_image(project: &Project) -> bool {
    project.settings.analysis.match_linked_image
}

/// Compile the maintained root and let the linker discard unreachable code.
pub fn layout(project: &mut Project, tc: &Toolchain) -> Result<ProjectBuild> {
    project_with_retention(project, tc, false)
}

fn project_with_retention(
    project: &mut Project,
    tc: &Toolchain,
    retain_all: bool,
) -> Result<ProjectBuild> {
    let directory = tc.cache.join(if retain_all {
        "build/project"
    } else {
        "build/layout"
    });
    project_in(project, tc, &directory, retain_all)
}

pub fn project_in(
    project: &mut Project,
    tc: &Toolchain,
    directory: &Path,
    retain_all: bool,
) -> Result<ProjectBuild> {
    fs::create_dir_all(directory)?;
    let lock = File::create(directory.join("project.lock"))?;
    lock.try_lock()
        .context("A project build is already running")?;
    let sources = staging::project(project, directory, retain_all)?;
    // Maintained includes and objects use the same collision checks as forms
    // and resources; encoding and reference-form handling stay centralized.
    for (name, path) in super::assets::collect(&project.path("source")?)? {
        stage_asset(tc, &path, &directory.join(name))?;
    }
    let mut dependency = None;
    if let Some(entry) = &sources.dependency_entry {
        let built = source(tc, entry, &[], entry.parent())?;
        if built.status != 0 {
            return Ok(ProjectBuild {
                compilation: built,
                bindings: sources.bindings,
            });
        }
        for name in &sources.precompiled_units {
            write(
                &directory.join(format!("{name}.dcu")),
                &fs::read(built.directory.join(format!("{name}.dcu")))?,
            )?;
        }
        dependency = Some(built);
    }
    let cached = &project.settings.compiler.cached_units;
    let mut compilation = if cached.is_empty() {
        source(tc, &sources.entry, &[], Some(directory))?
    } else {
        // Compile the cyclic interfaces together, then retain only the requested
        // DCUs while rebuilding the other units from source. DCC's loaded-unit
        // ordering differs for a resumed source interface and a cached DCU.
        let seed_directory = directory.with_file_name(format!(
            "{}-cache",
            directory.file_name().unwrap().to_string_lossy()
        ));
        fs::create_dir_all(&seed_directory)?;
        for name in &sources.precompiled_units {
            write(
                &seed_directory.join(format!("{name}.dcu")),
                &fs::read(directory.join(format!("{name}.dcu")))?,
            )?;
        }
        let seed = source(tc, &sources.entry, &[], Some(&seed_directory))?;
        if seed.status != 0 {
            return Ok(ProjectBuild {
                compilation: seed,
                bindings: sources.bindings,
            });
        }
        let held = directory.join("cached-source");
        fs::create_dir_all(&held)?;
        for name in cached {
            write(
                &directory.join(format!("{name}.dcu")),
                &fs::read(seed.directory.join(format!("{name}.dcu")))?,
            )?;
            fs::rename(
                directory.join(format!("{name}.pas")),
                held.join(format!("{name}.pas")),
            )?;
        }
        if !seed.reused {
            // An incremental final pass would retain more than these DCUs and
            // change the physical layout. Unchanged builds can still be reused.
            fs::write(
                sources.entry.with_extension("compiler-state.json"),
                b"null\n",
            )?;
        }
        let result = source(tc, &sources.entry, &[], Some(directory));
        for name in cached {
            fs::rename(
                held.join(format!("{name}.pas")),
                directory.join(format!("{name}.pas")),
            )?;
        }
        let mut built = result?;
        built.seconds += seed.seconds;
        built.reused &= seed.reused;
        built
    };
    if let Some(dep) = dependency {
        compilation.seconds += dep.seconds;
        compilation.reused &= dep.reused;
    }
    ensure!(
        compilation.status != 0 || !compilation.image_data.is_empty(),
        "Compiler produced no PE image"
    );
    Ok(ProjectBuild {
        compilation,
        bindings: sources.bindings,
    })
}

#[cfg(test)]
mod program_tests {
    use super::*;

    #[test]
    fn stages_private_units_defines_and_unclaimed_forms_under_the_build_lock() -> Result<()> {
        let root = std::env::temp_dir().join(format!("pasmatch-program-{}", std::process::id()));
        let local = root.join("tools");
        let shared = root.join("shared");
        fs::create_dir_all(&local)?;
        fs::create_dir_all(&shared)?;
        fs::write(
            root.join("project.toml"),
            "[project]\ncache='cache'\n[compiler]\nexecutable='dcc32.exe'\nwine='/usr/bin/true'\nno_config=false\nsource_crlf=true\n",
        )?;
        let tc = Toolchain::load(&root, None)?;
        let mut settings = Program {
            entry: "tools/Tool.dpr".into(),
            binary: "game/Tool.exe".into(),
            worker: None,
            units: vec!["shared".into()],
            defines: vec!["TOOL".into(), "EXTRA_LOG".into()],
            forms_include: Some("Forms.inc".into()),
        };
        let source = tc.root.join(&settings.entry);
        fs::write(&source, "program Tool; begin end.")?;
        fs::write(shared.join("View.pas"), "shared")?;
        fs::write(shared.join("Shared.dfm"), "shared form")?;
        fs::write(shared.join("Shared.lfm"), "conditional resource")?;
        fs::write(local.join("View.pas"), "private")?;
        for name in ["Zed.dfm", "view.dfm", "First.dfm"] {
            fs::write(local.join(name), "form")?;
        }
        let target = tc.cache.join("build/Tool");
        fs::create_dir_all(&target)?;
        let entry = target.join("Tool.dpr");
        let lock = File::create(target.join("compiler.lock"))?;
        lock.try_lock()?;
        assert!(source_with_program(&tc, &source, &[], None, Some(&settings)).is_err());
        assert!(!entry.with_extension("cfg").exists());
        assert!(!target.join("Forms.inc").exists());
        stage_directory(&tc, &shared, &target, &BTreeMap::new())?;
        stage_program(&tc, &source, &entry, &settings)?;
        assert_eq!(fs::read(target.join("View.pas"))?, b"private");
        assert_eq!(
            fs::read(target.join("Shared.lfm"))?,
            b"conditional resource"
        );
        assert_eq!(
            fs::read(entry.with_extension("cfg"))?,
            b"-DTOOL;EXTRA_LOG\r\n"
        );
        assert_eq!(
            fs::read(target.join("Forms.inc"))?,
            b"{$R First.dfm}\r\n{$R Zed.dfm}\r\n"
        );

        // A newly recovered unit now links its own resource.
        fs::write(local.join("First.pas"), "unit First;")?;
        settings.defines.clear();
        stage_program(&tc, &source, &entry, &settings)?;
        assert_eq!(fs::read(target.join("Forms.inc"))?, b"{$R Zed.dfm}\r\n");
        assert!(fs::read(entry.with_extension("cfg"))?.is_empty());
        drop(lock);
        fs::remove_dir_all(root)?;
        Ok(())
    }
}

#[cfg(test)]
mod source_newline_tests {
    use super::*;

    #[test]
    fn legacy_crlf_staging_preserves_encoding_and_existing_crlf() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dcc-crlf-{}", std::process::id()));
        fs::create_dir_all(&root)?;
        let config = "[project]\ncache = 'cache'\n[compiler]\nexecutable = 'dcc32.exe'\nwine = '/usr/bin/true'\n";
        fs::write(root.join("project.toml"), config)?;
        let default = Toolchain::load(&root, None)?;
        let input = "// Привет\nprogram Probe;\r\nbegin end.\n".as_bytes();
        assert_eq!(source_bytes(&default, input)?, input);
        assert!(default.configuration().get("source_crlf").is_none());
        fs::write(
            root.join("project.toml"),
            format!("{config}source_crlf = true\nsource_encoding = 'windows-1251'\n"),
        )?;
        let legacy = Toolchain::load(&root, None)?;
        let staged = source_bytes(&legacy, input)?;
        let (expected, _, _) =
            encoding_rs::WINDOWS_1251.encode("// Привет\r\nprogram Probe;\r\nbegin end.\r\n");
        assert_eq!(staged, expected.as_ref());
        assert_ne!(legacy.configuration(), default.configuration());
        let mut plain = legacy;
        plain.source_encoding = None;
        assert_eq!(source_bytes(&plain, &staged)?, staged);
        Ok(())
    }

    #[test]
    fn vendor_staging_keeps_raw_inputs_alongside_encoded_sources() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dcc-raw-vendor-{}", std::process::id()));
        let ordinary = root.join("ordinary");
        let raw = root.join("raw");
        fs::create_dir_all(&ordinary)?;
        fs::create_dir_all(&raw)?;
        let config = "[project]\ncache = 'cache'\n[compiler]\nexecutable = 'dcc32.exe'\nwine = '/usr/bin/true'\nsource_encoding = 'windows-1251'\nsource_crlf = true\nvendor_sources = ['ordinary']\nraw_vendor_sources = ['raw']\n";
        fs::write(root.join("project.toml"), config)?;
        let tc = Toolchain::load(&root, None)?;
        let raw_input = b"// \xe9\r\n";
        fs::write(ordinary.join("Encoded.pas"), "// тест\n")?;
        fs::write(raw.join("Raw.pas"), raw_input)?;
        let raw = raw.canonicalize()?;
        assert_eq!(tc.raw_vendor_sources, vec![raw.clone()]);
        assert_eq!(tc.configuration()["raw_vendor_sources"], json!([raw]));
        let staged = vendor_sources(
            Path::new(""),
            [(Some(&tc), ordinary.as_path()), (None, raw.as_path())],
        )?;
        assert_eq!(staged[Path::new("Encoded.pas")], b"// \xf2\xe5\xf1\xf2\r\n");
        assert_eq!(staged[Path::new("Raw.pas")], raw_input);
        Ok(())
    }
}

#[cfg(all(test, unix))]
mod source_alias_tests {
    use super::*;

    #[test]
    fn requires_a_staged_pascal_basename_and_a_safe_drive_path() {
        let inputs = BTreeMap::from([(PathBuf::from("fmoddyn.pas"), b"unit data".to_vec())]);
        for (name, alias) in [
            ("fmoddyn.pas", "/tmp/fmoddyn.pas"),
            ("fmoddyn.pas", "C:/project/fmoddyn.pas"),
            ("fmoddyn.pas", "Z:/tmp/fmoddyn.pas"),
            ("fmoddyn.pas", "D:/project/../fmoddyn.pas"),
            ("fmoddyn.pas", "D:/./fmoddyn.pas"),
            ("fmoddyn.pas", "D:/project//fmoddyn.pas"),
            ("fmoddyn.pas", "D:/project./fmoddyn.pas"),
            ("fmoddyn.pas", "D:/project\\fmoddyn.pas"),
            ("fmoddyn.pas", "D:/project/fmoddyn.dcu"),
            ("fmoddyn.pas", "D:/project/rename.pas"),
            ("../fmoddyn.pas", "D:/project/fmoddyn.pas"),
            ("missing.pas", "D:/project/missing.pas"),
        ] {
            let aliases = BTreeMap::from([(name.to_owned(), alias.to_owned())]);
            assert!(
                stage_source_aliases(&mut inputs.clone(), &aliases).is_err(),
                "{name} -> {alias}"
            );
        }
    }

    #[test]
    fn alias_names_and_source_bytes_select_the_compiler_cache() -> Result<()> {
        let source = PathBuf::from("fmoddyn.pas");
        let alias = PathBuf::from("D:/project/cossacks.src/classes/fmoddyn.pas");
        let mut inputs = BTreeMap::from([(source.clone(), b"unit data".to_vec())]);
        let original = build_slot(1, &inputs);
        let aliases = BTreeMap::from([("fmoddyn.pas".into(), alias.to_string_lossy().into())]);
        stage_source_aliases(&mut inputs, &aliases)?;
        assert_eq!(inputs[&source], inputs[&alias]);
        let staged = build_slot(1, &inputs);
        assert_ne!(staged, original);
        let mut updated = BTreeMap::from([(source, b"updated source".to_vec())]);
        stage_source_aliases(&mut updated, &aliases)?;
        assert_ne!(staged, build_slot(1, &updated));
        let data = inputs.remove(&alias).unwrap();
        inputs.insert(PathBuf::from("D:/alternate/fmoddyn.pas"), data);
        assert_ne!(staged, build_slot(1, &inputs));
        Ok(())
    }

    #[test]
    fn alias_staging_rejects_a_symlink_in_its_directory_or_destination() -> Result<()> {
        let base = std::env::temp_dir().join(format!("dcc-alias-{}", std::process::id()));
        let work = base.join("build");
        let external = base.join("external");
        fs::create_dir_all(&work)?;
        fs::create_dir_all(&external)?;
        let source = Path::new("D:/project/fmoddyn.pas");
        let destination = work.join("D:");
        std::os::unix::fs::symlink(&external, &destination)?;
        assert!(write_immutable_input(&work, source, b"source data").is_err());
        assert!(!external.join("project").exists());
        fs::remove_file(destination)?;
        write_immutable_input(&work, source, b"source data")?;
        write_immutable_input(&work, source, b"source data")?;
        let original = external.join("existing.pas");
        fs::write(&original, b"untouched")?;
        let actual = work.join(source);
        fs::remove_file(&actual)?;
        std::os::unix::fs::symlink(&original, &actual)?;
        assert!(write_immutable_input(&work, source, b"source data").is_err());
        assert_eq!(fs::read(&original)?, b"untouched");
        fs::remove_dir_all(base)?;
        Ok(())
    }
}
