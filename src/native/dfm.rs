//! Cross-platform PE/Delphi form resource export.
//!
//! The standard-library adapter keeps TPF0 decoding independent of Windows and
//! uses Decimal for 80-bit Extended values. It verifies every original form by
//! decoding and re-encoding before publishing its text and native RTTI metadata.
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::{path::Path, process::Command};

#[derive(Debug, Serialize, Deserialize)]
pub struct ExportSummary {
    pub resources: usize,
    pub forms: usize,
    pub form_bytes: usize,
    pub native_form_classes: usize,
    pub published_fields: usize,
    pub published_methods: usize,
    pub codepage: String,
    pub source: String,
    pub reference: String,
}

pub fn export_resources(
    binary: &Path,
    source: &Path,
    reference: &Path,
    ansi_encoding: &'static encoding_rs::Encoding,
) -> Result<ExportSummary> {
    let output = Command::new("python3")
        .arg("-c")
        .arg(include_str!("../../adapters/resources/dfm.py"))
        .arg(binary)
        .arg("--source")
        .arg(source)
        .arg("--reference")
        .arg(reference)
        .arg("--codepage")
        .arg(ansi_encoding.name())
        .output()
        .context("Run Delphi resource exporter")?;
    ensure!(
        output.status.success(),
        "Delphi resource export failed: {}",
        String::from_utf8_lossy(&output.stderr).trim()
    );
    serde_json::from_slice(&output.stdout).context("Read Delphi resource export summary")
}

#[derive(Deserialize)]
struct FormArtifact {
    source_file: String,
    text_encoding: String,
    source_text_sha256: String,
    resource_envelope_file: String,
}

fn normalize_text(text: &str) -> String {
    text.trim_start_matches('\u{feff}')
        .replace("\r\n", "\n")
        .replace('\r', "\n")
}

fn text_matches(bytes: &[u8], form: &FormArtifact) -> Result<bool> {
    use sha2::{Digest, Sha256};
    let matches = |text: &str| {
        let fingerprint = format!("{:x}", Sha256::digest(normalize_text(text).as_bytes()));
        fingerprint == form.source_text_sha256
    };
    let encoding = encoding_rs::Encoding::for_label(form.text_encoding.as_bytes())
        .context("Unknown exported form text encoding")?;
    if let Some(text) = encoding.decode_without_bom_handling_and_without_replacement(bytes)
        && matches(&text)
    {
        return Ok(true);
    }
    // A user can save exported ANSI text as UTF-8. Try both interpretations:
    // some valid ANSI byte sequences are also valid UTF-8 with other meanings.
    Ok(std::str::from_utf8(bytes).is_ok_and(matches))
}

/// Stage the original RT_RCDATA resource when its editable DFM is unchanged.
///
/// Keep the editable DFM and its exact Win32 resource in separate files. A real
/// LNKDFM converter handles .dfm inputs, so Win32 envelopes must use .dfm.res.
/// Staged resource directives select the sidecar only while the text is unchanged.
pub fn stage_form(path: &Path, target: &Path, reference: &Path) -> Result<bool> {
    let manifest = reference.join("forms.json");
    let forms: Vec<FormArtifact> = serde_json::from_slice(
        &std::fs::read(&manifest).with_context(|| format!("Read {}", manifest.display()))?,
    )
    .context("Read exported form resource metadata")?;
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return Ok(false);
    };
    let Some(form) = forms
        .iter()
        .find(|f| f.source_file.eq_ignore_ascii_case(name))
    else {
        return Ok(false);
    };
    if !text_matches(&std::fs::read(path)?, form)? {
        return Ok(false);
    }
    let envelope = reference.join(&form.resource_envelope_file);
    std::fs::copy(&envelope, target.with_extension("dfm.res"))
        .with_context(|| format!("Stage original form resource {}", envelope.display()))?;
    if path != target {
        std::fs::copy(path, target)?;
    }
    Ok(true)
}

/// Exported form text has an explicit ANSI encoding, unlike maintained Pascal.
/// Preserve that interpretation for edited DFMs too; a UTF-8 BOM is explicit.
pub fn edited_text(path: &Path, reference: &Path) -> Result<Option<Vec<u8>>> {
    let forms: Vec<FormArtifact> =
        serde_json::from_slice(&std::fs::read(reference.join("forms.json"))?)?;
    let Some(form) = forms.iter().find(|form| {
        path.file_name()
            .is_some_and(|name| name.eq_ignore_ascii_case(&form.source_file))
    }) else {
        return Ok(None);
    };
    let bytes = std::fs::read(path)?;
    let text = if let Some(bytes) = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]) {
        std::str::from_utf8(bytes)
            .context("Read UTF-8 form text")?
            .to_string()
    } else {
        let encoding = encoding_rs::Encoding::for_label(form.text_encoding.as_bytes())
            .context("Unknown form text encoding")?;
        encoding
            .decode_without_bom_handling_and_without_replacement(&bytes)
            .context("Decode exported form text")?
            .into_owned()
    };
    Ok(Some(text.into_bytes()))
}

/// Select exact unchanged form sidecars without changing maintained Pascal or
/// allowing a stale sidecar to hide designer edits.
pub fn stage_directives(directory: &Path, reference: &Path) -> Result<()> {
    let forms: Vec<FormArtifact> =
        serde_json::from_slice(&std::fs::read(reference.join("forms.json"))?)?;
    let mut unchanged = std::collections::BTreeSet::new();
    for form in forms {
        let path = directory.join(&form.source_file);
        if path.is_file() && text_matches(&std::fs::read(&path)?, &form)? {
            ensure!(
                path.with_extension("dfm.res").is_file(),
                "Exact form resource missing: {}",
                path.display()
            );
            unchanged.insert(form.source_file.to_ascii_lowercase());
        }
    }
    let directive = regex::bytes::Regex::new(r"(?i)(\{\$\s*(?:R|RESOURCE)\s+)([^}]+)(\})")?;
    for entry in std::fs::read_dir(directory)? {
        let path = entry?.path();
        if !path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("pas") || e.eq_ignore_ascii_case("dpr"))
        {
            continue;
        }
        let bytes = std::fs::read(&path)?;
        let stem = path.file_stem().unwrap().to_string_lossy();
        let patched = directive.replace_all(&bytes, |captures: &regex::bytes::Captures| {
            let Ok(raw) = std::str::from_utf8(&captures[2]) else {
                return captures[0].to_vec();
            };
            let name = raw.trim().trim_matches(['\'', '"']).replace('*', &stem);
            // Repeated staging and edits may encounter an already patched input.
            let name = if name.to_ascii_lowercase().ends_with(".dfm.res") {
                &name[..name.len() - 4]
            } else {
                &name
            };
            if !name.to_ascii_lowercase().ends_with(".dfm") {
                return captures[0].to_vec();
            }
            let name = if unchanged.contains(&name.to_ascii_lowercase()) {
                format!("{name}.res")
            } else {
                name.to_string()
            };
            [
                captures[1].to_vec(),
                format!("'{name}'").into_bytes(),
                captures[3].to_vec(),
            ]
            .concat()
        });
        crate::util::write_changed(&path, &patched)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    #[test]
    fn exact_form_sidecars_do_not_hide_designer_edits() -> Result<()> {
        let root = std::env::temp_dir().join(format!("dfm-sidecar-{}", std::process::id()));
        let reference = root.join("reference");
        let directory = root.join("stage");
        std::fs::create_dir_all(&reference)?;
        std::fs::create_dir_all(&directory)?;
        let text = "object Form1: TForm\n  Caption = 'Генерал'\nend\n";
        std::fs::write(
            reference.join("forms.json"),
            serde_json::to_vec(&serde_json::json!([{
                "source_file":"Unit1.dfm", "text_encoding":"windows-1251",
                "source_text_sha256":format!("{:x}", Sha256::digest(text.as_bytes())),
                "resource_envelope_file":"original.res"
            }]))?,
        )?;
        std::fs::write(reference.join("original.res"), b"preserved resource bytes")?;
        let input = root.join("Unit1.dfm");
        let target = directory.join("Unit1.dfm");
        let (ansi, _, errors) = encoding_rs::WINDOWS_1251.encode(text);
        assert!(!errors);
        std::fs::write(&input, &ansi)?;
        assert!(stage_form(&input, &target, &reference)?);
        assert_eq!(std::fs::read(&target)?, ansi.as_ref());
        assert_eq!(
            std::fs::read(target.with_extension("dfm.res"))?,
            b"preserved resource bytes"
        );
        let unit = directory.join("Unit1.pas");
        let vendor = directory.join("Vendor.pas");
        std::fs::write(&unit, b"unit Unit1; {$R-} {$R *.dfm}")?;
        std::fs::write(&vendor, b"unit Vendor; {$RESOURCE 'Unit1.dfm'}")?;
        stage_directives(&directory, &reference)?;
        stage_directives(&directory, &reference)?;
        assert_eq!(
            std::fs::read_to_string(&unit)?,
            "unit Unit1; {$R-} {$R 'Unit1.dfm.res'}"
        );
        assert_eq!(
            std::fs::read_to_string(&vendor)?,
            "unit Vendor; {$RESOURCE 'Unit1.dfm.res'}"
        );
        std::fs::write(&target, text.replace("Генерал", "Edited"))?;
        stage_directives(&directory, &reference)?;
        assert_eq!(
            std::fs::read_to_string(&unit)?,
            "unit Unit1; {$R-} {$R 'Unit1.dfm'}"
        );
        assert_eq!(
            std::fs::read_to_string(&vendor)?,
            "unit Vendor; {$RESOURCE 'Unit1.dfm'}"
        );
        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn form_identity_normalizes_encoding_and_newlines_but_rejects_edits() -> Result<()> {
        let text = "object Form1: TForm\n  Caption = 'Генерал'\nend\n";
        let form = FormArtifact {
            source_file: "Unit1.dfm".into(),
            text_encoding: "windows-1251".into(),
            source_text_sha256: format!("{:x}", Sha256::digest(text.as_bytes())),
            resource_envelope_file: "10-TFORM1-0.dfm.res".into(),
        };
        let crlf = text.replace('\n', "\r\n");
        let (ansi, _, error) = encoding_rs::WINDOWS_1251.encode(&crlf);
        assert!(!error);
        assert!(text_matches(&ansi, &form)?);
        assert!(text_matches(text.as_bytes(), &form)?);
        assert!(text_matches(format!("\u{feff}{text}").as_bytes(), &form)?);
        assert!(!text_matches(
            text.replace("Генерал", "New caption").as_bytes(),
            &form
        )?);
        let ambiguous = "Caption = 'В©'\n";
        let ambiguous_form = FormArtifact {
            source_text_sha256: format!("{:x}", Sha256::digest(ambiguous.as_bytes())),
            ..form
        };
        let (ansi, _, _) = encoding_rs::WINDOWS_1251.encode(ambiguous);
        assert!(std::str::from_utf8(&ansi).is_ok());
        assert!(text_matches(&ansi, &ambiguous_form)?);
        Ok(())
    }
}
