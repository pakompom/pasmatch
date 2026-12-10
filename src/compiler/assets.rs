//! Maintained compiler assets staged beside flattened Pascal units.
use anyhow::{Result, ensure};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

pub(crate) fn collect(root: &Path) -> Result<BTreeMap<PathBuf, PathBuf>> {
    fn visit(root: &Path, assets: &mut BTreeMap<String, (PathBuf, PathBuf)>) -> Result<()> {
        for entry in fs::read_dir(root)? {
            let path = entry?.path();
            if path.is_dir() {
                visit(&path, assets)?;
            } else if path.extension().is_some_and(|extension| {
                ["res", "dfm", "inc", "obj"]
                    .iter()
                    .any(|e| extension.eq_ignore_ascii_case(e))
            }) {
                let name = PathBuf::from(path.file_name().unwrap());
                if ["RecoveredUnits.inc", "RecoveredExports.inc"]
                    .iter()
                    .any(|reserved| name.as_os_str().eq_ignore_ascii_case(reserved))
                {
                    continue;
                }
                let key = name.to_string_lossy().to_lowercase();
                if let Some((_, previous)) = assets.get(&key) {
                    ensure!(
                        fs::read(previous)? == fs::read(&path)?,
                        "Conflicting source assets {} and {}",
                        previous.display(),
                        path.display()
                    );
                } else {
                    assets.insert(key, (name, path));
                }
            }
        }
        Ok(())
    }
    let mut assets = BTreeMap::new();
    visit(root, &mut assets)?;
    Ok(assets.into_values().collect())
}
