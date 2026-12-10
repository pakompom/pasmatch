//! The single compiler server for command-line builds and compiler traces.
mod source_drive;
pub(crate) mod state;
use anyhow::{Context, Result, bail, ensure};
use pasmatch::{
    compiler::worker::{Toolchain, config_paths, send_message, winpath, with_socket_path},
    util::write_changed,
};
use serde_json::{Value, json};
use std::{
    fs::{self, File, OpenOptions},
    io::{BufRead, BufReader, Read, Write},
    os::unix::{
        fs::{FileTypeExt, MetadataExt, PermissionsExt},
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    process::{Child, ChildStdin, Stdio},
    sync::{
        Mutex,
        mpsc::{self, Receiver},
    },
    thread,
    time::{Duration, Instant},
};
fn wait_child(child: &mut Child, timeout: Duration) -> Result<i32> {
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(status.code().unwrap_or(-1));
        }
        if start.elapsed() >= timeout {
            child.kill()?;
            child.wait()?;
            bail!("process timed out after {} seconds", timeout.as_secs())
        }
        thread::sleep(Duration::from_millis(20));
    }
}
fn warm(toolchain: &Toolchain) -> Result<()> {
    for file in [&toolchain.wine, &toolchain.compiler] {
        ensure!(file.is_file(), "Missing compiler tool: {}", file.display());
    }
    if toolchain.wibo {
        return Ok(());
    }
    let timeout = if toolchain.bottle.is_some() {
        let server = toolchain.wine.with_file_name("wineserver");
        ensure!(
            server.is_file(),
            "Missing compiler tool: {}",
            server.display()
        );
        let mut child = toolchain
            .command(
                &[
                    "--ux-app".into(),
                    server.to_string_lossy().into_owned(),
                    "-p".into(),
                    "86400".into(),
                ],
                None,
            )
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()?;
        ensure!(
            [0, 2].contains(&wait_child(&mut child, Duration::from_secs(15))?),
            "CrossOver persistence setup failed"
        );
        Duration::from_secs(15)
    } else {
        Duration::from_secs(120)
    };
    let log = File::create(toolchain.state().join("warmup.log"))?;
    let mut child = toolchain
        .command(&["cmd".into(), "/c".into(), "exit".into()], None)
        .stdin(Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log)
        .spawn()?;
    ensure!(
        wait_child(&mut child, timeout)? == 0,
        "Wine initialization failed; see warmup.log"
    );
    Ok(())
}
pub(crate) enum Host {
    Persistent {
        child: Child,
        input: ChildStdin,
        lines: Receiver<Result<String, String>>,
    },
    Direct(Box<Toolchain>),
}
impl Host {
    fn new(toolchain: &Toolchain) -> Result<Self> {
        if toolchain.wibo {
            return Ok(Self::Direct(Box::new(toolchain.clone())));
        }
        let directory = toolchain.cache.join("build/compiler-host");
        fs::create_dir_all(&directory)?;
        let source = directory.join("CompilerHost.dpr");
        let executable = source.with_extension("exe");
        let maintained = pasmatch::compiler::build::source_bytes(
            toolchain,
            include_bytes!("worker/CompilerHost.dpr"),
        )?;
        if !executable.exists() || !fs::read(&source).is_ok_and(|b| b == maintained) {
            write_changed(&source, &maintained)?;
            let log = File::create(directory.join("compiler.log"))?;
            let mut child = toolchain
                .command(
                    &toolchain.compiler_command(&source, &directory, true)?,
                    Some(&directory),
                )
                .stdin(Stdio::null())
                .stdout(log.try_clone()?)
                .stderr(log)
                .spawn()?;
            ensure!(
                wait_child(&mut child, Duration::from_secs(20))? == 0,
                "Compiler host build failed"
            );
        }
        let errors = OpenOptions::new()
            .create(true)
            .append(true)
            .open(toolchain.state().join("host.log"))?;
        let mut child = toolchain
            .command(&[winpath(&executable)], Some(&directory))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(errors)
            .spawn()?;
        let output = child.stdout.take().unwrap();
        let input = child.stdin.take().unwrap();
        let (tx, lines) = mpsc::channel();
        thread::spawn(move || {
            for line in BufReader::new(output).lines() {
                if tx.send(line.map_err(|e| e.to_string())).is_err() {
                    break;
                }
            }
        });
        let host = Self::Persistent {
            child,
            input,
            lines,
        };
        ensure!(host.line(15)? == "READY", "Compiler host failed to start");
        Ok(host)
    }
    fn line(&self, seconds: u64) -> Result<String> {
        let Self::Persistent { lines, .. } = self else {
            bail!("Direct compiler runner has no host protocol");
        };
        lines
            .recv_timeout(Duration::from_secs(seconds))
            .context("Compiler host response timed out or exited")?
            .map_err(anyhow::Error::msg)
    }
    pub(super) fn compile(
        &mut self,
        toolchain: &Toolchain,
        source: &Path,
        directory: &Path,
        rebuild: bool,
    ) -> Result<i32> {
        if let Self::Direct(tc) = self {
            return Self::run_direct(
                tc,
                &toolchain.compiler_command(source, directory, rebuild)?,
                directory,
                &directory.join("compiler.log"),
            );
        }
        let command = toolchain
            .compiler_command(source, directory, rebuild)?
            .iter()
            .map(|s| quote_windows(s))
            .collect::<Vec<_>>()
            .join(" ");
        self.execute(&command, directory, &directory.join("compiler.log"))
    }
    pub(super) fn execute(&mut self, command: &str, directory: &Path, log: &Path) -> Result<i32> {
        if let Self::Direct(tc) = self {
            // Internal command lines are produced by quote_windows(). wibo
            // accepts the complete guest command line independently of the EXE.
            let program = if let Some(rest) = command.strip_prefix('"') {
                rest.split_once('"')
                    .context("Unclosed compiler executable path")?
                    .0
            } else {
                command
                    .split_whitespace()
                    .next()
                    .context("Empty compiler command")?
            };
            return Self::run_direct(
                tc,
                &["--cmdline".into(), command.into(), program.into()],
                directory,
                log,
            );
        }
        let fields = [winpath(directory), command.to_owned(), winpath(log)];
        ensure!(
            !fields.iter().any(|s| s.contains(['\r', '\n'])),
            "Compiler paths cannot contain line breaks"
        );
        let Self::Persistent { input, .. } = self else {
            unreachable!()
        };
        write!(input, "{}\r\n", fields.join("\r\n"))?;
        input.flush()?;
        Ok(self.line(125)?.trim().parse()?)
    }
    fn run_direct(
        tc: &Toolchain,
        arguments: &[String],
        directory: &Path,
        log: &Path,
    ) -> Result<i32> {
        let output = File::create(log)?;
        let mut child = tc
            .command(arguments, Some(directory))
            .stdin(Stdio::null())
            .stdout(output.try_clone()?)
            .stderr(output)
            .spawn()?;
        wait_child(&mut child, Duration::from_secs(125))
    }
}
impl Drop for Host {
    fn drop(&mut self) {
        if let Self::Persistent { input, child, .. } = self {
            let _ = input.write_all(b"\r\n");
            let _ = wait_child(child, Duration::from_secs(3));
        }
    }
}
pub(super) fn quote_windows(value: &str) -> String {
    let quoted = value.is_empty() || value.contains([' ', '\t']);
    let mut out = String::new();
    if quoted {
        out.push('"');
    }
    let mut slashes = 0;
    for c in value.chars() {
        if c == '\\' {
            slashes += 1;
            continue;
        }
        if c == '"' {
            out.push_str(&"\\".repeat(slashes * 2 + 1));
            out.push(c);
        } else {
            out.push_str(&"\\".repeat(slashes));
            out.push(c);
        }
        slashes = 0;
    }
    out.push_str(&"\\".repeat(slashes * if quoted { 2 } else { 1 }));
    if quoted {
        out.push('"');
    }
    out
}

struct WorkerSocket {
    path: PathBuf,
    listener: UnixListener,
    identity: (u64, u64),
    lock_path: PathBuf,
}

impl WorkerSocket {
    fn bind(path: PathBuf, lock_path: PathBuf) -> Result<Self> {
        // Serialize publication and retirement. The parent holds start.lock while
        // waiting for the new server, so it cannot serve as this lock.
        let lock = File::create(&lock_path)?;
        lock.lock()?;
        match fs::symlink_metadata(&path) {
            Ok(m) => {
                ensure!(
                    m.file_type().is_socket(),
                    "Expected a worker socket at {}",
                    path.display()
                );
                fs::remove_file(&path)?;
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
        }
        let listener = with_socket_path(&path, |short| UnixListener::bind(short))?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600))?;
        let metadata = fs::symlink_metadata(&path)?;
        listener.set_nonblocking(true)?;
        Ok(Self {
            path,
            listener,
            lock_path,
            identity: (metadata.dev(), metadata.ino()),
        })
    }

    fn attached(&self) -> bool {
        fs::symlink_metadata(&self.path).is_ok_and(|m| (m.dev(), m.ino()) == self.identity)
    }

    fn retire(&self) -> Result<()> {
        if self.attached() {
            let lock = match OpenOptions::new().write(true).open(&self.lock_path) {
                Ok(lock) => lock,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
                Err(e) => return Err(e.into()),
            };
            lock.lock()?;
            if self.attached() {
                fs::remove_file(&self.path)?;
            }
        }
        Ok(())
    }

    fn accept(&self, stop: &Receiver<()>) -> Result<Option<UnixStream>> {
        while self.attached() {
            match self.listener.accept() {
                Ok((stream, _)) => return Ok(Some(stream)),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => (),
                Err(e) => return Err(e.into()),
            }
            // A retired socket can no longer be woken by connecting to its path.
            // Recheck ownership while idle, and wake immediately on explicit stop.
            if !matches!(
                stop.recv_timeout(Duration::from_millis(25)),
                Err(mpsc::RecvTimeoutError::Timeout)
            ) {
                break;
            }
        }
        Ok(None)
    }
}

pub fn serve(toolchain: Toolchain) -> Result<()> {
    fs::create_dir_all(toolchain.state())?;
    let start = Instant::now();
    warm(&toolchain)?;
    let host = Host::new(&toolchain)?;
    let state = Mutex::new(
        json!({"pid":std::process::id(),"worker":toolchain.worker,"bottle":toolchain.bottle,"prefix":toolchain.prefix,"warmup_seconds":start.elapsed().as_secs_f64(),"builds":0,"traces":0,"active":null,"last_seconds":null,"implementation":"rust","protocol":2}),
    );
    let core = Mutex::new(host);
    let socket = WorkerSocket::bind(toolchain.socket(), toolchain.state().join("socket.lock"))?;
    let (notify, stop) = mpsc::channel();
    // Finish replies to connections already accepted when the project disappears.
    thread::scope(|scope| -> Result<()> {
        let (toolchain, state, core, notify) = (&toolchain, &state, &core, &notify);
        while let Some(mut stream) = socket.accept(&stop)? {
            scope.spawn(move || {
                let result = (|| -> Result<Value> {
                    // Accepted sockets inherit O_NONBLOCK on macOS. Responses can
                    // exceed the socket buffer; a partial write must not truncate JSON.
                    stream.set_nonblocking(false)?;
                    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
                    stream.set_write_timeout(Some(Duration::from_secs(5)))?;
                    let mut line = String::new();
                    BufReader::new(stream.try_clone()?)
                        .take(65536)
                        .read_line(&mut line)?;
                    let request: Value = serde_json::from_str(&line)?;
                    match request["action"].as_str() {
                        Some("status") => {
                            let state = state.lock().unwrap();
                            ensure!(state["stopping"] != true, "Compiler worker is stopping");
                            Ok(state.clone())
                        }
                        Some("stop") => {
                            let mut state = state.lock().unwrap();
                            ensure!(
                                state["active"].is_null(),
                                "A compilation is active; stop after it finishes"
                            );
                            state["stopping"] = json!(true);
                            Ok(json!({"stopped":true}))
                        }
                        Some(action @ ("compile" | "trace")) => {
                            ensure!(
                                request["configuration"] == toolchain.configuration(),
                                "Compiler configuration changed; restart the worker"
                            );
                            let mut core = core
                                .try_lock()
                                .map_err(|_| anyhow::anyhow!("Compiler worker is busy"))?;
                            let source = PathBuf::from(
                                request["source"].as_str().context("source missing")?,
                            )
                            .canonicalize()?;
                            let directory = PathBuf::from(
                                request["directory"].as_str().context("directory missing")?,
                            )
                            .canonicalize()?;
                            toolchain.compiler_command(&source, &directory, true)?;
                            let _source_drive =
                                source_drive::SourceDrive::map(toolchain, &directory)?;
                            let routine = if action == "trace" {
                                Some((
                                    request["routine"].as_str().context("routine missing")?,
                                    request["unit"].as_str().context("unit missing")?,
                                ))
                            } else {
                                None
                            };
                            {
                                let mut state = state.lock().unwrap();
                                ensure!(state["stopping"] != true, "Compiler worker is stopping");
                                state["active"] = json!(source);
                            }
                            let result = if let Some((routine, unit)) = routine {
                                super::optimizer::capture(
                                    &mut core,
                                    toolchain,
                                    &source,
                                    &directory,
                                    routine,
                                    unit,
                                    request["watch"].as_u64().map(|value| value as u32),
                                    request["rebuild"].as_bool().unwrap_or(false),
                                )
                            } else {
                                state::compile(
                                    &mut core,
                                    toolchain,
                                    &source,
                                    &directory,
                                    request["prepared"].as_bool().unwrap_or(false),
                                )
                            };
                            let mut state = state.lock().unwrap();
                            state["active"] = Value::Null;
                            if let Ok(result) = &result
                                && result["reused"] != true
                            {
                                let counter = if action == "trace" {
                                    "traces"
                                } else {
                                    "builds"
                                };
                                state[counter] = json!(state[counter].as_u64().unwrap_or(0) + 1);
                                state["last_seconds"] = result["seconds"].clone();
                            }
                            result
                        }
                        _ => bail!("Supported worker actions: status, compile, trace, stop"),
                    }
                })()
                .unwrap_or_else(|e| json!({"error":format!("{e:#}")}));
                if let Err(error) = send_message(&mut stream, &result) {
                    eprintln!("worker response: {error}");
                }
                if result["stopped"] == true {
                    let _ = notify.send(());
                }
            });
        }
        socket.retire()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn worker_socket_accepts_clients_in_deeply_nested_project_paths() -> Result<()> {
        let root = std::env::temp_dir().join(format!("deep-dcc-socket-{}", std::process::id()));
        let parent = root.join("subdirectory".repeat(10));
        fs::create_dir_all(&parent)?;
        let path = parent.join("dcc32.sock");
        let worker = WorkerSocket::bind(path.clone(), parent.join("socket.lock"))?;
        let _client = with_socket_path(&path, |short| UnixStream::connect(short))?;
        let (_notify, stop) = mpsc::channel();
        assert!(worker.accept(&stop)?.is_some());
        worker.retire()?;
        assert!(!path.exists());
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn retired_workers_leave_a_replacement_socket_reachable() -> Result<()> {
        let root =
            std::env::temp_dir().join(format!("dcc-socket-replacement-{}", std::process::id()));
        fs::create_dir_all(&root)?;
        let path = root.join("dcc32.sock");
        let lock = root.join("socket.lock");
        let original = WorkerSocket::bind(path.clone(), lock.clone())?;
        let (_notify, stop) = mpsc::channel();
        let (done, completed) = mpsc::channel();
        let original_thread = thread::spawn(move || -> Result<()> {
            ensure!(original.accept(&stop)?.is_none());
            original.retire()?;
            done.send(())?;
            Ok(())
        });
        let replacement = WorkerSocket::bind(path.clone(), lock)?;
        completed.recv_timeout(Duration::from_secs(5))?;
        original_thread.join().unwrap()?;
        assert!(replacement.attached());
        let _client = with_socket_path(&path, |short| UnixStream::connect(short))?;
        let (_notify, stop) = mpsc::channel();
        assert!(replacement.accept(&stop)?.is_some());
        replacement.retire()?;
        assert!(!path.exists());
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn removed_worker_caches_are_not_recreated_on_exit() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dcc-socket-removal-{}", std::process::id()));
        fs::create_dir_all(&root)?;
        let socket = WorkerSocket::bind(root.join("dcc32.sock"), root.join("socket.lock"))?;
        let (_notify, stop) = mpsc::channel();
        fs::remove_dir_all(&root)?;
        assert!(socket.accept(&stop)?.is_none());
        socket.retire()?;
        assert!(!root.exists());
        Ok(())
    }

    #[test]
    fn large_worker_reply_is_complete() -> Result<()> {
        let (mut sender, receiver) = UnixStream::pair()?;
        let value = json!({"output":"compiler line\r\n".repeat(65536)});
        let expected = value.clone();
        let thread = thread::spawn(move || send_message(&mut sender, &value));
        let mut text = String::new();
        BufReader::new(receiver).read_line(&mut text)?;
        thread.join().unwrap()?;
        assert_eq!(serde_json::from_str::<Value>(&text)?, expected);
        Ok(())
    }
    #[test]
    fn windows_quoting() {
        assert_eq!(
            quote_windows("C:\\Program Files\\x.exe"),
            "\"C:\\Program Files\\x.exe\""
        );
        assert_eq!(quote_windows("a\\\"b"), "a\\\\\\\"b");
        assert_eq!(quote_windows(""), "\"\"");
    }
}
