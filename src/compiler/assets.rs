//! Maintained compiler assets staged beside flattened Pascal units.
use anyhow::{Result, ensure};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

pub(super) fn is_asset(path: &Path) -> bool {
    // The worker fingerprints resource directives in both branches
    // of platform conditionals, including Lazarus forms on Windows.
    path.extension().is_some_and(|extension| {
        ["res", "dfm", "lfm", "inc", "obj"]
            .iter()
            .any(|e| extension.eq_ignore_ascii_case(e))
    })
}

pub(crate) fn collect(root: &Path) -> Result<BTreeMap<PathBuf, PathBuf>> {
    fn visit(root: &Path, assets: &mut BTreeMap<String, (PathBuf, PathBuf)>) -> Result<()> {
        for entry in fs::read_dir(root)? {
            let path = entry?.path();
            if path.is_dir() {
                visit(&path, assets)?;
            } else if is_asset(&path) {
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

#[test]
fn collects_both_form_formats_for_conditional_resources() -> Result<()> {
    let root = std::env::temp_dir().join(format!("pasmatch-forms-{}", std::process::id()));
    let source = root.join("game");
    fs::create_dir_all(&source)?;
    for name in ["Main.dfm", "Main.lfm"] {
        fs::write(source.join(name), "object Main: TMainForm\nend\n")?;
    }
    let assets = collect(&root)?;
    for name in ["Main.dfm", "Main.lfm"] {
        assert_eq!(assets[Path::new(name)], source.join(name));
    }
    fs::remove_dir_all(root)?;
    Ok(())
}
