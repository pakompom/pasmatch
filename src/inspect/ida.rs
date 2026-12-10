//! JSON requests executed by standard IDAPython in an isolated database copy.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

struct WorkDirectory(PathBuf);
impl WorkDirectory {
    fn new(parent: &Path) -> Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let path = parent.join(format!(
                ".pasmatch-ida-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error.into()),
            }
        }
    }
}
impl Drop for WorkDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn invoke(
    root: &Path,
    db: &Path,
    binary: Option<&Path>,
    entry: &Path,
    executable: &OsStr,
    mut request: Value,
) -> Result<Value> {
    let parent = db
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent)?;
    let parent = parent.canonicalize()?;
    let db = parent.join(db.file_name().context("Database has no filename")?);
    let original = if binary.is_some() {
        ensure!(!db.exists(), "Database {} already exists", db.display());
        None
    } else {
        Some(fs::read(&db).with_context(|| {
            format!(
                "Open IDA database {}; create and save it in IDA first",
                db.display()
            )
        })?)
    };
    let work = WorkDirectory::new(&parent)?;
    let database = work
        .0
        .join("database")
        .with_extension(db.extension().unwrap_or(OsStr::new("i64")));
    if original.is_some() {
        fs::copy(&db, &database)?;
    }
    let save = binary.is_some() || request["apply"] == true;
    request["database"] = json!(database);
    request["project_root"] = json!(root.canonicalize()?);
    request["save"] = json!(save);
    let request_path = work.0.join("request.json");
    let response_path = work.0.join("response.json");
    fs::write(&request_path, serde_json::to_vec(&request)?)?;
    // Running beside the adapter keeps -S free of path quoting conventions.
    let mut command = Command::new(executable);
    command
        .current_dir(entry.parent().context("IDA adapter has no directory")?)
        .args(["-A", "-Sentry.py"])
        .env("PASMATCH_IDA_REQUEST", &request_path)
        .env("PASMATCH_IDA_RESPONSE", &response_path);
    if let Some(binary) = binary {
        command
            .arg(format!("-o{}", database.display()))
            .arg(binary.canonicalize()?);
    } else {
        command.arg(&database);
    }
    let output = command.output().with_context(|| {
        format!(
            "Start IDA {}; set IDA to the IDA executable (for example idat)",
            executable.to_string_lossy()
        )
    })?;
    let response = fs::read(&response_path).with_context(|| {
        format!(
            "IDA returned no response ({}). {}{}",
            output.status,
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        )
    })?;
    let mut response: Value =
        serde_json::from_slice(&response).context("Invalid IDAPython response")?;
    ensure!(
        output.status.success() && response["ok"] == true,
        "IDA request failed ({}): {}",
        output.status,
        response
    );
    ensure!(
        response.get("result").is_some(),
        "IDA response has no result"
    );
    if save && response["result"]["applied"] != false {
        ensure!(
            response["saved"] == true,
            "IDA did not save the modified database"
        );
        let unchanged = match original {
            Some(bytes) => fs::read(&db)? == bytes,
            None => !db.exists(),
        };
        ensure!(
            unchanged,
            "Database {} changed during this request; close IDA and retry",
            db.display()
        );
        fs::rename(&database, &db).context("Replace database with the saved IDA result")?;
        if let Some(result) = response["result"].as_object_mut() {
            result.insert("saved".into(), json!(true));
        }
    }
    Ok(response["result"].take())
}

fn request(
    root: &Path,
    db: &Path,
    binary: Option<&Path>,
    operation: &str,
    mut arguments: Value,
) -> Result<Value> {
    arguments["operation"] = json!(operation);
    let entry = crate::util::toolchain_root(root)?.join("adapters/ida/entry.py");
    ensure!(entry.is_file(), "IDA adapter missing: {}", entry.display());
    let executable = std::env::var_os("IDA").unwrap_or_else(|| "idat".into());
    invoke(root, db, binary, &entry, &executable, arguments)
}

pub fn raw(root: &Path, db: &Path, operation: &str, arguments: Value) -> Result<Value> {
    request(root, db, None, operation, arguments)
}

/// Analyze a binary, collect a snapshot, and save the new IDA database.
pub fn from_binary(
    root: &Path,
    binary: &Path,
    db: &Path,
    operation: &str,
    arguments: Value,
) -> Result<Value> {
    request(root, db, Some(binary), operation, arguments)
}

pub fn run(root: &Path, db: &Path, operation: &str, mut arguments: Value) -> Result<Value> {
    if ["coverage", "native_size"].contains(&operation) {
        arguments["classes"] = crate::inspect::vmt::report(root, db, &[], true)?["classes"].take();
    }
    let mut result = raw(root, db, operation, arguments)?;
    if operation == "native_size" {
        crate::inspect::sizes::metadata(root, &mut result)?;
    }
    Ok(result)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    fn fixture(body: &str) -> Result<(WorkDirectory, PathBuf, PathBuf)> {
        let work = WorkDirectory::new(&std::env::temp_dir())?;
        let runner = work.0.join("mock-ida");
        fs::write(
            &runner,
            format!("#!/bin/sh\nset -eu\n[ \"$1\" = -A ]\n[ \"$2\" = -Sentry.py ]\n{body}\n"),
        )?;
        fs::set_permissions(&runner, fs::Permissions::from_mode(0o700))?;
        let db = work.0.join("target.i64");
        fs::write(&db, b"original")?;
        Ok((work, runner, db))
    }

    const SUCCESS: &str = r#"
        printf changed > "$(dirname "$PASMATCH_IDA_RESPONSE")/database.i64"
        printf '%s' '{"ok":true,"saved":true,"result":{"applied":true}}' > "$PASMATCH_IDA_RESPONSE"
    "#;

    #[test]
    fn previews_discard_changes_and_apply_publishes_after_success() -> Result<()> {
        let (work, runner, db) = fixture(SUCCESS)?;
        let entry = work.0.join("entry.py");
        let result = invoke(
            &work.0,
            &db,
            None,
            &entry,
            runner.as_os_str(),
            json!({"apply":false}),
        )?;
        assert!(result.get("saved").is_none());
        assert_eq!(fs::read(&db)?, b"original");
        let result = invoke(
            &work.0,
            &db,
            None,
            &entry,
            runner.as_os_str(),
            json!({"apply":true}),
        )?;
        assert_eq!(result["saved"], true);
        assert_eq!(fs::read(&db)?, b"changed");
        assert_eq!(fs::read_dir(&work.0)?.count(), 2);
        Ok(())
    }

    #[test]
    fn failed_process_and_concurrent_edits_never_replace_the_database() -> Result<()> {
        for (suffix, expected) in [
            ("exit 1", &b"original"[..]),
            ("printf concurrent > target.i64", &b"concurrent"[..]),
        ] {
            let (work, runner, db) = fixture(&format!("{SUCCESS}\n{suffix}"))?;
            let result = invoke(
                &work.0,
                &db,
                None,
                &work.0.join("entry.py"),
                runner.as_os_str(),
                json!({"apply":true}),
            );
            assert!(result.is_err());
            assert_eq!(fs::read(&db)?, expected);
            assert_eq!(fs::read_dir(&work.0)?.count(), 2);
        }
        Ok(())
    }

    #[test]
    fn analyzing_a_new_binary_saves_the_database_and_refuses_overwrite() -> Result<()> {
        let (work, runner, binary) = fixture(SUCCESS)?;
        let db = work.0.join("new.i64");
        let entry = work.0.join("entry.py");
        let result = invoke(
            &work.0,
            &db,
            Some(&binary),
            &entry,
            runner.as_os_str(),
            json!({}),
        )?;
        assert_eq!(result["saved"], true);
        assert_eq!(fs::read(&db)?, b"changed");
        assert!(
            invoke(
                &work.0,
                &db,
                Some(&binary),
                &entry,
                runner.as_os_str(),
                json!({})
            )
            .is_err()
        );
        Ok(())
    }
}
