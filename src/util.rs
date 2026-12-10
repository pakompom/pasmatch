//! Small shared I/O and binary representation helpers.
use anyhow::{Context, Result, ensure};

/// Locate optional adapters independently of any game's source tree.
/// Builds and routine matching do not require these external assets.
pub fn toolchain_root(root: &std::path::Path) -> Result<std::path::PathBuf> {
    let configured = if let Some(path) = std::env::var_os("PASMATCH_HOME") {
        Some(std::path::PathBuf::from(path))
    } else {
        let config = root.join("project.toml");
        if config.is_file() {
            crate::project::config::ProjectConfig::read(root)?
                .project
                .toolchain
                .map(|path| root.join(path))
        } else {
            None
        }
    };
    if let Some(path) = configured {
        let path = path
            .canonicalize()
            .with_context(|| format!("Locate toolchain assets {}", path.display()))?;
        ensure!(
            path.join("adapters").is_dir(),
            "Toolchain adapters missing in {}",
            path.display()
        );
        return Ok(path);
    }
    let executable = std::env::current_exe()?;
    for parent in executable.ancestors().skip(1) {
        for candidate in [parent.to_path_buf(), parent.join("share/pasmatch")] {
            if candidate.join("adapters").is_dir() {
                return Ok(candidate);
            }
        }
    }
    anyhow::bail!("Toolchain adapters not found; set project.toolchain or PASMATCH_HOME")
}
pub fn number(n: usize) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

pub fn unhex(text: &str) -> Result<Vec<u8>> {
    ensure!(text.len().is_multiple_of(2), "Odd hexadecimal byte string");
    let digit = |c: u8| {
        (c as char)
            .to_digit(16)
            .with_context(|| format!("Invalid hexadecimal byte string {text:?}"))
    };
    text.as_bytes()
        .chunks(2)
        .map(|pair| Ok((digit(pair[0])? * 16 + digit(pair[1])?) as u8))
        .collect()
}

pub fn write_changed(path: &std::path::Path, bytes: &[u8]) -> Result<()> {
    if !std::fs::read(path).is_ok_and(|old| old == bytes) {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(path, bytes)?;
    }
    Ok(())
}

pub fn array<'a>(value: &'a serde_json::Value, key: &str) -> &'a [serde_json::Value] {
    value
        .get(key)
        .and_then(serde_json::Value::as_array)
        .map_or(&[], |a| a)
}
pub fn string<'a>(value: &'a serde_json::Value, key: &str) -> &'a str {
    value
        .get(key)
        .and_then(serde_json::Value::as_str)
        .unwrap_or("")
}
pub(crate) fn yes(value: &serde_json::Value, key: &str) -> bool {
    value
        .get(key)
        .and_then(serde_json::Value::as_bool)
        .unwrap_or(false)
}
pub(crate) fn integer(value: &serde_json::Value, key: &str) -> Result<i64> {
    value
        .get(key)
        .and_then(serde_json::Value::as_i64)
        .with_context(|| format!("missing integer {key}"))
}

#[cfg(test)]
mod tests {
    use super::unhex;

    #[test]
    fn unhex_rejects_non_ascii_without_panicking() {
        assert_eq!(unhex("0aFf").unwrap(), [0x0a, 0xff]);
        assert!(unhex("zz").is_err());
        assert!(unhex("0\u{20ac}").is_err());
    }
}
