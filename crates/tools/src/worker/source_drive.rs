//! Scope Wine's compiler-visible source drive to one serialized request.
use anyhow::{Context, Result, ensure};
use pasmatch::compiler::worker::Toolchain;
use std::{
    fs::{self, File},
    io::ErrorKind,
    os::unix::fs::symlink,
    path::{Path, PathBuf},
};

pub(super) struct SourceDrive {
    path: PathBuf,
    previous: Option<PathBuf>,
    _lock: File,
}

fn replace_link(target: &Path, path: &Path) -> Result<()> {
    let temporary = path.with_file_name(format!("pasmatch-drive-{}", std::process::id()));
    symlink(target, &temporary)?;
    let result = fs::rename(&temporary, path);
    if result.is_err() {
        let _ = fs::remove_file(temporary);
    }
    Ok(result?)
}

impl SourceDrive {
    pub(super) fn map(tc: &Toolchain, directory: &Path) -> Result<Option<Self>> {
        if tc.wibo || tc.bottle.is_some() || !directory.join("D:").is_dir() {
            return Ok(None);
        }
        Self::in_prefix(&tc.prefix, &directory.join("D:")).map(Some)
    }

    fn in_prefix(prefix: &Path, target: &Path) -> Result<Self> {
        // Named workers may share a prefix. Hold this lock through compilation
        // and restoration, including failures and compiler-trace requests.
        let lock = File::create(prefix.join("pasmatch-source-drive.lock"))?;
        lock.try_lock()
            .context("Another compilation is using the Wine source drive")?;
        let path = prefix.join("dosdevices/d:");
        let previous = match fs::symlink_metadata(&path) {
            Ok(metadata) => {
                ensure!(
                    metadata.file_type().is_symlink(),
                    "Wine D: is not a drive symlink"
                );
                Some(fs::read_link(&path)?)
            }
            Err(error) if error.kind() == ErrorKind::NotFound => None,
            Err(error) => return Err(error.into()),
        };
        replace_link(&target.canonicalize()?, &path)?;
        Ok(Self {
            path,
            previous,
            _lock: lock,
        })
    }
}

impl Drop for SourceDrive {
    fn drop(&mut self) {
        let result = if let Some(previous) = &self.previous {
            replace_link(previous, &self.path)
        } else {
            fs::remove_file(&self.path).map_err(Into::into)
        };
        if let Err(error) = result {
            eprintln!(
                "Could not restore Wine source drive {}: {error}",
                self.path.display()
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drive_is_locked_and_restored_after_success_or_error() -> Result<()> {
        let root = std::env::temp_dir().join(format!("pasmatch-drive-test-{}", std::process::id()));
        let prefix = root.join("prefix");
        let source = root.join("build/D:");
        fs::create_dir_all(prefix.join("dosdevices"))?;
        fs::create_dir_all(&source)?;
        let drive = prefix.join("dosdevices/d:");
        for previous in [None, Some(Path::new("../existing-drive"))] {
            if let Some(path) = previous {
                symlink(path, &drive)?;
            }
            let trial = || -> Result<()> {
                let _guard = SourceDrive::in_prefix(&prefix, &source)?;
                assert_eq!(fs::read_link(&drive)?, source.canonicalize()?);
                assert!(SourceDrive::in_prefix(&prefix, &source).is_err());
                anyhow::bail!("compiler failed")
            };
            assert!(trial().is_err());
            assert_eq!(fs::read_link(&drive).ok().as_deref(), previous);
            drop(SourceDrive::in_prefix(&prefix, &source)?);
            assert_eq!(fs::read_link(&drive).ok().as_deref(), previous);
            if previous.is_some() {
                fs::remove_file(&drive)?;
            }
        }
        fs::write(&drive, b"unrelated file")?;
        assert!(SourceDrive::in_prefix(&prefix, &source).is_err());
        assert_eq!(fs::read(&drive)?, b"unrelated file");
        fs::remove_dir_all(root)?;
        Ok(())
    }
}
