//! Project compiler configuration and client for the local compiler worker.
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File, OpenOptions},
    io::{BufRead, BufReader, Read, Write},
    os::unix::{net::UnixStream, process::CommandExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};
pub fn send_message(writer: &mut impl Write, value: &Value) -> Result<()> {
    let mut data = serde_json::to_vec(value)?;
    data.push(b'\n');
    writer.write_all(&data)?;
    Ok(())
}

/// Unix socket limits apply to the address supplied to bind/connect, even
/// when the filesystem can store a much longer checkout path.
pub fn with_socket_path<T>(
    path: &Path,
    open: impl FnOnce(&Path) -> std::io::Result<T>,
) -> std::io::Result<T> {
    use std::os::unix::{fs::symlink, net::SocketAddr};
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    if SocketAddr::from_pathname(path).is_ok() {
        return open(path);
    }
    let parent = path.parent().ok_or(std::io::ErrorKind::InvalidInput)?;
    let name = path.file_name().ok_or(std::io::ErrorKind::InvalidInput)?;
    // Link just the directory for the duration of the syscall. The socket
    // itself and its permissions, locking and lifetime stay in the cache.
    loop {
        let seq = NEXT.fetch_add(1, Ordering::Relaxed);
        let short = Path::new("/tmp").join(format!("pasmatch-sock-{}-{seq:x}", std::process::id()));
        match symlink(parent.canonicalize()?, &short) {
            Ok(()) => {
                let result = open(&short.join(name));
                fs::remove_file(short)?;
                return result;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
}

#[derive(Clone)]
pub struct Toolchain {
    pub root: PathBuf,
    pub cache: PathBuf,
    pub wine: PathBuf,
    pub wibo: bool,
    pub bottle: Option<String>,
    pub prefix: PathBuf,
    pub compiler: PathBuf,
    pub library: PathBuf,
    pub vendor_sources: Vec<PathBuf>,
    pub raw_vendor_sources: Vec<PathBuf>,
    pub vendor_source_aliases: BTreeMap<String, String>,
    pub form_resources: Option<PathBuf>,
    pub flags: Vec<String>,
    pub no_config: bool,
    pub source_encoding: Option<String>,
    pub source_crlf: bool,
    pub locale: Option<String>,
    pub worker: String,
}
fn expand(root: &Path, text: &str) -> PathBuf {
    let path = if let Some(rest) = text.strip_prefix("~/") {
        PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(rest)
    } else {
        PathBuf::from(text)
    };
    if path.is_absolute() {
        path
    } else {
        root.join(path)
    }
}
pub fn worker_name(name: Option<&str>) -> Result<String> {
    let name = name
        .map(String::from)
        .unwrap_or_else(|| std::env::var("PASMATCH_WORKER").unwrap_or("default".into()));
    ensure!(
        !name.is_empty()
            && name.len() <= 24
            && name
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
            && name.as_bytes()[0].is_ascii_alphanumeric(),
        "Worker name must be 1–24 lowercase letters, digits, underscores or hyphens"
    );
    Ok(name)
}
pub fn worker_cache(project_cache: &Path, name: Option<&str>) -> Result<PathBuf> {
    let worker = worker_name(name)?;
    Ok(if worker == "default" {
        project_cache.to_path_buf()
    } else {
        project_cache.join("workers").join(worker)
    })
}

pub fn winpath(path: &Path) -> String {
    format!("Z:{}", path.to_string_lossy().replace('/', "\\"))
}

/// Relative paths in a portable DCC configuration belong to its source folder.
pub fn config_paths(source: &Path, flag: &str) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(source.with_extension("cfg")) else {
        return Vec::new();
    };
    text.lines()
        .filter_map(|line| {
            let line = line.trim();
            line.get(..flag.len())
                .is_some_and(|prefix| prefix.eq_ignore_ascii_case(flag))
                .then(|| line[flag.len()..].trim().trim_matches('"'))
        })
        .flat_map(|value| value.split(';'))
        .filter(|value| !value.is_empty())
        .map(|value| source.parent().unwrap().join(value.replace('\\', "/")))
        .collect()
}

fn compiler_runner(
    wibo: Option<String>,
    wine_override: Option<String>,
    wine: Option<String>,
    cache: &Path,
) -> (String, bool) {
    if let Some(runner) = wibo {
        return (runner, true);
    }
    if let Some(runner) = wine_override.filter(|s| !s.is_empty()) {
        return (runner, false);
    }
    let runner = wine.unwrap_or_else(|| "wine".into());
    let bundled = cache.join("wine/Wine Stable.app/Contents/Resources/wine/bin/wine");
    if runner == "wine" && bundled.is_file() {
        (bundled.to_string_lossy().into_owned(), false)
    } else {
        (runner, false)
    }
}

impl Toolchain {
    pub fn load(root: &Path, name: Option<&str>) -> Result<Self> {
        let root = root.canonicalize()?;
        let config = crate::project::config::ProjectConfig::read(&root)?;
        let mut settings = config.compiler;
        let worker = worker_name(name)?;
        let project_cache = root.join(config.project.cache.context("cache path missing")?);
        let cache = worker_cache(&project_cache, Some(&worker))?;
        let variant = settings.workers.get(&worker).unwrap_or(&settings.variant);
        let compiler = expand(
            &root,
            variant
                .executable
                .as_deref()
                .or(settings.variant.executable.as_deref())
                .context("compiler path missing")?,
        );
        let compiler = compiler.canonicalize().unwrap_or(compiler);
        let library = variant
            .library
            .as_deref()
            .or(settings.variant.library.as_deref())
            .map(|path| expand(&root, path))
            .unwrap_or_else(|| compiler.parent().unwrap().parent().unwrap().join("lib"));
        let library = library.canonicalize().unwrap_or(library);
        let (wine_setting, wibo) = compiler_runner(
            std::env::var("WIBO").ok().or(settings.wibo),
            std::env::var("WINE").ok(),
            settings.wine,
            &project_cache,
        );
        let wine = if wine_setting.contains('/') {
            expand(&root, &wine_setting)
        } else {
            std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
                .map(|p| p.join(&wine_setting))
                .find(|p| p.is_file())
                .with_context(|| format!("Compiler runner {wine_setting} not found on PATH"))?
        };
        for (name, alias) in &settings.vendor_source_aliases {
            super::build::validate_source_alias(name, alias)?;
        }
        // Named CrossOver bottles own their drive mappings. Plain Wine uses a
        // project prefix, where the worker can map the staged source drive.
        if !wibo && settings.bottle.is_some() {
            settings.vendor_source_aliases.clear();
        }
        let paths = |names: Vec<String>| names.iter().map(|p| expand(&root, p)).collect();
        Ok(Self {
            root: root.clone(),
            cache,
            wine,
            wibo,
            bottle: settings.bottle.filter(|_| !wibo),
            prefix: settings
                .prefix
                .as_deref()
                .map(|path| expand(&root, path))
                .unwrap_or_else(|| project_cache.join("wineprefix")),
            compiler,
            library,
            flags: settings
                .flags
                .unwrap_or_else(|| ["-$O-", "-$R-", "-$Q-", "-$B-"].map(String::from).to_vec()),
            no_config: settings.no_config.unwrap_or(true),
            source_encoding: settings.source_encoding,
            source_crlf: settings.source_crlf,
            locale: settings.locale,
            worker,
            vendor_sources: paths(settings.vendor_sources),
            raw_vendor_sources: paths(settings.raw_vendor_sources),
            vendor_source_aliases: settings.vendor_source_aliases,
            form_resources: settings
                .form_resources
                .as_deref()
                .map(|path| expand(&root, path)),
        })
    }
    pub fn state(&self) -> PathBuf {
        self.cache.join("compiler-worker")
    }
    pub fn socket(&self) -> PathBuf {
        self.cache.join("dcc32.sock")
    }
    pub fn configuration(&self) -> Value {
        let mut value = json!({"wine":self.wine,"compiler":self.compiler,"library":self.library,"bottle":self.bottle,"prefix":self.prefix,"flags":self.flags,"no_config":self.no_config,"source_encoding":self.source_encoding});
        if self.wibo {
            value["wibo"] = json!(true);
        }
        // Keep existing projects' build identities unchanged when unset.
        if self.source_crlf {
            value["source_crlf"] = json!(true);
        }
        if let Some(locale) = &self.locale {
            value["locale"] = json!(locale);
        }
        if !self.vendor_sources.is_empty() {
            value["vendor_sources"] = json!(self.vendor_sources);
        }
        if !self.raw_vendor_sources.is_empty() {
            value["raw_vendor_sources"] = json!(self.raw_vendor_sources);
        }
        if !self.vendor_source_aliases.is_empty() {
            value["vendor_source_aliases"] = json!(self.vendor_source_aliases);
        }
        if let Some(path) = &self.form_resources {
            value["form_resources"] = json!(path);
        }
        value
    }
    pub fn compiler_command(
        &self,
        source: &Path,
        directory: &Path,
        rebuild: bool,
    ) -> Result<Vec<String>> {
        let source = source.canonicalize()?;
        let directory = directory.canonicalize()?;
        let cache = self.cache.canonicalize()?;
        ensure!(
            directory.starts_with(&cache)
                && source.parent() == Some(directory.as_path())
                && source
                    .extension()
                    .is_some_and(|s| s.eq_ignore_ascii_case("dpr") || s.eq_ignore_ascii_case("dpk"))
                && !(self.worker == "default" && directory.starts_with(cache.join("workers"))),
            "Compiler requests must name a .dpr or .dpk inside its project cache build directory"
        );
        let mut command = vec![
            winpath(&self.compiler),
            if rebuild { "-B" } else { "-M" }.into(),
            "-Q".into(),
            "-GD".into(),
        ];
        if self.no_config {
            command.push("--no-config".into());
        }
        command.extend(self.flags.clone());
        let mut paths = vec![winpath(&directory)];
        let alias_directories: BTreeSet<_> = self
            .vendor_source_aliases
            .values()
            .filter(|alias| directory.join(alias).is_file())
            .filter_map(|alias| {
                alias
                    .rsplit_once('/')
                    .map(|(parent, _)| parent.replace('/', "\\"))
            })
            .collect();
        paths.extend(alias_directories);
        paths.push(winpath(&self.library));
        if !self.no_config {
            paths.extend(config_paths(&source, "-U").iter().map(|path| winpath(path)));
        }
        command.push(format!("-U{}", paths.join(";")));
        let outputs = if self.no_config {
            Vec::new()
        } else {
            config_paths(&source, "-N")
        };
        command.push(format!(
            "-N{}",
            winpath(outputs.last().unwrap_or(&directory))
        ));
        command.push(winpath(&source));
        Ok(command)
    }
    pub fn command(&self, args: &[String], directory: Option<&Path>) -> Command {
        let mut command = Command::new(&self.wine);
        if self.wibo {
            if let Some(dir) = directory {
                command.current_dir(dir);
            }
        } else if let Some(bottle) = &self.bottle {
            command.args(["--bottle", bottle]);
            if let Some(dir) = directory {
                command.arg("--workdir").arg(dir);
            }
        } else {
            command
                .env("WINEPREFIX", &self.prefix)
                .env("WINEDLLOVERRIDES", "mscoree,mshtml=");
            if let Some(dir) = directory {
                command.current_dir(dir);
            }
        }
        command.args(args).env("WINEDEBUG", "-all");
        // Delphi 7 converts ANSI source literals to UTF-16 with CP_ACP.
        // Staging CP1251 bytes alone is insufficient when Wine uses CP1252.
        if let Some(locale) = &self.locale {
            command.env("LANG", locale).env("LC_ALL", locale);
        }
        command
    }
    pub fn request(&self, action: &str, payload: Value, timeout: Duration) -> Result<Value> {
        let mut socket = with_socket_path(&self.socket(), |path| UnixStream::connect(path))
            .with_context(|| format!("Compiler worker {} unavailable; run pasmatch worker start --worker {} with host process access", self.worker,self.worker))?;
        socket.set_read_timeout(Some(timeout))?;
        socket.set_write_timeout(Some(timeout))?;
        let mut value = payload;
        value["action"] = json!(action);
        value["configuration"] = self.configuration();
        send_message(&mut socket, &value)?;
        let mut line = String::new();
        BufReader::new(socket)
            .take(8 * 1024 * 1024)
            .read_line(&mut line)?;
        let result: Value = serde_json::from_str(&line)
            .context("compiler worker closed the connection or returned invalid JSON")?;
        if let Some(error) = result.get("error") {
            bail!("{error}")
        }
        Ok(result)
    }
    pub fn status(&self) -> Option<Value> {
        self.request("status", json!({}), Duration::from_secs(1))
            .ok()
    }
    pub fn start(&self) -> Result<Value> {
        if let Some(status) = self.status() {
            return Ok(status);
        }
        fs::create_dir_all(self.state())?;
        let lock = File::create(self.state().join("start.lock"))?;
        lock.lock()?;
        if let Some(status) = self.status() {
            return Ok(status);
        }
        let log = OpenOptions::new()
            .create(true)
            .append(true)
            .open(self.state().join("worker.log"))?;
        let mut child = Command::new(std::env::current_exe()?)
            .arg("worker-serve")
            .arg(&self.root)
            .arg(&self.worker)
            .current_dir(&self.root)
            .stdin(Stdio::null())
            .stdout(log.try_clone()?)
            .stderr(log)
            .process_group(0)
            .spawn()?;
        let start = Instant::now();
        while start.elapsed() < Duration::from_secs(150) {
            if let Some(status) = self.status() {
                return Ok(status);
            }
            if child.try_wait()?.is_some() {
                break;
            }
            thread::sleep(Duration::from_millis(100));
        }
        let _ = child.kill();
        let _ = child.wait();
        let text = fs::read_to_string(self.state().join("worker.log")).unwrap_or_default();
        bail!(
            "Compiler worker failed to start:\n{}",
            text.chars()
                .rev()
                .take(3000)
                .collect::<String>()
                .chars()
                .rev()
                .collect::<String>()
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn wibo_uses_direct_working_directory_without_wine_initialization() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dcc-wibo-{}", std::process::id()));
        fs::create_dir_all(root.join("bin"))?;
        fs::write(root.join("bin/dcc32.exe"), b"compiler")?;
        fs::write(
            root.join("project.toml"),
            "[project]\ncache='cache'\n[compiler]\nexecutable='bin/dcc32.exe'\nwibo='/usr/bin/true'\nbottle='ignored'\n",
        )?;
        let tc = Toolchain::load(&root, None)?;
        assert!(tc.wibo);
        assert!(tc.bottle.is_none());
        let command = tc.command(&["program.exe".into()], Some(&tc.root));
        assert_eq!(command.get_current_dir(), Some(tc.root.as_path()));
        assert_eq!(command.get_args().collect::<Vec<_>>(), ["program.exe"]);
        assert!(!command.get_envs().any(|(key, _)| key == "WINEPREFIX"));
        assert_eq!(tc.configuration()["wibo"], true);
        assert!(!tc.state().exists());
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn vendor_source_alias_uses_the_staged_drive_on_wibo_and_wine() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dcc-vendor-alias-{}", std::process::id()));
        let directory = root.join("cache/build");
        let alias = "D:/vendor/Test.pas";
        fs::create_dir_all(directory.join("D:/vendor"))?;
        fs::write(
            directory.join(alias),
            b"unit Test; interface implementation end.",
        )?;
        let entry = directory.join("Probe.dpr");
        fs::write(&entry, b"program Probe; uses Test; begin end.")?;
        let config = "[project]\ncache='cache'\n[compiler]\nexecutable='bin/dcc32.exe'\nvendor_source_aliases = { 'Test.pas' = 'D:/vendor/Test.pas' }\n";
        for (runner, bottle, expected) in [
            ("wibo", "", true),
            ("wine", "", true),
            ("wine", "bottle='example'\n", false),
        ] {
            fs::write(
                root.join("project.toml"),
                format!("{config}{runner}='/usr/bin/true'\n{bottle}"),
            )?;
            let tc = Toolchain::load(&root, None)?;
            let args = tc.compiler_command(&entry, &directory, true)?;
            let units = args.iter().find_map(|arg| arg.strip_prefix("-U")).unwrap();
            assert_eq!(units.split(';').any(|path| path == r"D:\vendor"), expected);
            assert_eq!(
                tc.configuration()["vendor_source_aliases"].is_object(),
                expected
            );
        }
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn portable_package_paths_and_cache_boundary() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dcc-package-{}", std::process::id()));
        for part in ["cache/packages", "bin", "lib"] {
            fs::create_dir_all(root.join(part))?;
        }
        fs::write(
            root.join("project.toml"),
            "[project]\ncache='cache'\n[compiler]\nexecutable='bin/dcc32.exe'\nlibrary='lib'\nwine='/usr/bin/true'\nbottle='test'\nno_config=false\n",
        )?;
        fs::write(root.join("bin/dcc32.exe"), b"compiler")?;
        let source = root.join("cache/packages/Controls.dpk");
        fs::write(&source, "package Controls; end.")?;
        fs::write(
            source.with_extension("cfg"),
            "-U\".;..\\forms;..\\output\"\n-LE\"..\\output\"\n",
        )?;
        let source = source.canonicalize()?;
        let tc = Toolchain::load(&root, None)?;
        let args = tc.compiler_command(&source, source.parent().unwrap(), true)?;
        let paths = config_paths(&source, "-U");
        assert_eq!(paths.len(), 3);
        assert!(args.iter().any(|arg| arg.starts_with("-U")
            && arg.contains(&winpath(&paths[1]))
            && arg.contains(&winpath(&paths[2]))));
        assert_eq!(
            config_paths(&source, "-LE"),
            vec![source.parent().unwrap().join("../output")]
        );
        let outside = root.join("Outside.dpk");
        fs::write(&outside, "package Outside; end.")?;
        assert!(tc.compiler_command(&outside, &root, true).is_err());
        std::fs::remove_dir_all(root)?;
        Ok(())
    }
    #[test]
    fn library_selection_changes_search_and_build_identity() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dcc-library-{}", std::process::id()));
        fs::create_dir_all(root.join("cache"))?;
        let config = "[project]\ncache = 'cache'\n[compiler]\nexecutable = 'bin/dcc32.exe'\nwine = '/usr/bin/true'\nbottle = 'test'\n";
        fs::write(root.join("project.toml"), config)?;
        let default = Toolchain::load(&root, None)?;
        assert_eq!(default.library, default.root.join("lib"));
        let args: Vec<_> = default
            .command(&[], Some(&root))
            .get_args()
            .map(|s| s.to_owned())
            .collect();
        assert_eq!(
            args,
            ["--bottle", "test", "--workdir", root.to_str().unwrap()]
        );
        fs::write(
            root.join("project.toml"),
            config.replace("bottle = 'test'\n", ""),
        )?;
        let standard = Toolchain::load(&root, None)?;
        let command = standard.command(&[], Some(&standard.root));
        assert_eq!(command.get_current_dir(), Some(standard.root.as_path()));
        assert_eq!(command.get_args().count(), 0);
        assert!(
            command
                .get_envs()
                .any(|(key, value)| key == "WINEPREFIX"
                    && value == Some(standard.prefix.as_os_str()))
        );
        assert_eq!(standard.prefix, standard.root.join("cache/wineprefix"));
        assert_ne!(standard.configuration(), default.configuration());
        fs::write(
            root.join("project.toml"),
            format!("{config}library = 'updated/lib'\n"),
        )?;
        let updated = Toolchain::load(&root, None)?;
        assert_ne!(default.configuration(), updated.configuration());
        let source = root.join("cache/Probe.dpr");
        fs::write(&source, "program Probe; begin end.")?;
        let args = updated.compiler_command(&source, &updated.cache, true)?;
        assert!(args.contains(&format!(
            "-U{};{}",
            winpath(&updated.cache),
            winpath(&updated.root.join("updated/lib"))
        )));
        assert!(!args.iter().any(|a| a.ends_with(&winpath(&default.library))));
        assert!(args.iter().any(|a| a == "--no-config"));
        fs::write(
            root.join("project.toml"),
            format!(
                "{config}library = 'original/lib'\n[compiler.workers.other]\nexecutable = 'other/bin/dcc32.exe'\nlibrary = 'other/lib'\n"
            ),
        )?;
        let variant = Toolchain::load(&root, Some("other"))?;
        assert_eq!(variant.library, variant.root.join("other/lib"));
        assert_eq!(variant.compiler, variant.root.join("other/bin/dcc32.exe"));
        assert_eq!(
            Toolchain::load(&root, None)?.library,
            variant.root.join("original/lib")
        );
        fs::write(
            root.join("project.toml"),
            format!("{config}no_config = false\nsource_encoding = 'windows-1251'\n"),
        )?;
        let legacy = Toolchain::load(&root, None)?;
        assert_ne!(default.configuration(), legacy.configuration());
        assert_eq!(legacy.source_encoding.as_deref(), Some("windows-1251"));
        assert!(
            !legacy
                .compiler_command(&source, &legacy.cache, true)?
                .iter()
                .any(|a| a == "--no-config")
        );
        fs::write(
            root.join("project.toml"),
            format!("{config}locale = 'ru_RU.UTF-8'\n"),
        )?;
        let russian = Toolchain::load(&root, None)?;
        assert_ne!(default.configuration(), russian.configuration());
        let command = russian.command(&[], None);
        for key in ["LANG", "LC_ALL"] {
            assert!(
                command
                    .get_envs()
                    .any(|(k, v)| k == key && v == Some(std::ffi::OsStr::new("ru_RU.UTF-8")))
            );
        }
        Ok(())
    }

    #[test]
    fn bundled_wine_is_scoped_to_the_project_and_explicit_runners_win() -> Result<()> {
        let root = std::env::temp_dir().join(format!("pasmatch-wine-{}", std::process::id()));
        let bundled = root.join("wine/Wine Stable.app/Contents/Resources/wine/bin/wine");
        fs::create_dir_all(bundled.parent().unwrap())?;
        fs::write(&bundled, b"")?;
        assert_eq!(
            compiler_runner(None, None, None, &root),
            (bundled.to_string_lossy().into_owned(), false)
        );
        assert_eq!(
            compiler_runner(None, None, None, &root.join("other")),
            ("wine".into(), false)
        );
        assert_eq!(
            compiler_runner(None, Some("custom-wine".into()), None, &root),
            ("custom-wine".into(), false)
        );
        assert_eq!(
            compiler_runner(None, None, Some("crossover".into()), &root),
            ("crossover".into(), false)
        );
        assert_eq!(
            compiler_runner(Some("wibo".into()), Some("custom-wine".into()), None, &root),
            ("wibo".into(), true)
        );
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn names_are_scoped() {
        let cache = Path::new("cache");
        assert_eq!(worker_cache(cache, Some("default")).unwrap(), cache);
        assert_eq!(
            worker_cache(cache, Some("tools")).unwrap(),
            cache.join("workers").join("tools")
        );
        assert!(worker_name(Some("a")).is_ok());
        for name in ["../a", "", "A", "-x", "a/b"] {
            assert!(worker_name(Some(name)).is_err());
            assert!(worker_cache(cache, Some(name)).is_err());
        }
    }
}
