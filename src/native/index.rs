//! Explicit native inventory refreshed by `pasmatch index`; matching never contacts IDA.
use crate::{
    inspect::ida,
    util::{array, string, write_changed},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};

pub type NativeRanges = BTreeMap<u32, NativeRoutine>;

#[derive(Serialize, Deserialize)]
pub struct NativeRoutine {
    #[serde(default)]
    pub name: String,
    pub chunks: Vec<Chunk>,
}

#[derive(Serialize, Deserialize)]
pub struct Chunk {
    pub start: u32,
    pub end: u32,
}

impl NativeRoutine {
    pub fn spans(&self) -> Vec<(u32, u32)> {
        self.chunks.iter().map(|c| (c.start, c.end)).collect()
    }
}

#[derive(Serialize, Deserialize)]
pub struct NativeIndex {
    pub ranges: NativeRanges,
    pub snapshot: Value,
}
impl NativeIndex {
    /// Reads the local refresh when present, otherwise the bundled reference.
    pub fn read(root: &Path, cache: &Path) -> Result<Self> {
        let local = cache.join("native_ranges.json");
        let path = if local.exists() {
            local
        } else {
            root.join("reference/native_ranges.json")
        };
        let bytes = fs::read(&path).context("Native index missing; run pasmatch index")?;
        serde_json::from_slice(&bytes).context("Native index needs refreshing; run pasmatch index")
    }
    pub fn refresh(root: &Path, db: &Path, cache: &Path) -> Result<usize> {
        // A new target has no accepted address brackets yet. Bootstrap only
        // independently readable PACKAGEINFO module names; source inheritance
        // or fuzzy function matches do not establish native unit extents.
        let ownership = root.join("reference/unit_ownership.json");
        if !ownership.exists() {
            let settings = crate::project::config::ProjectConfig::read(root)?;
            let binary = root.join(
                settings
                    .project
                    .binary
                    .as_ref()
                    .context("Missing project binary")?,
            );
            let bytes = fs::read(binary)?;
            let image = super::image::Image::parse(bytes.clone())?;
            let resources = super::resources::read(&bytes, &image)?;
            let package = resources.iter().find(|r| matches!(&r.name, super::resources::Key::Name(name) if name.eq_ignore_ascii_case("PACKAGEINFO")));
            let modules: Vec<_> = package
                .map(|r| super::resources::PackageInfo::parse(r.data))
                .transpose()?
                .map(|p| p.units.into_iter().map(|u| u.name).collect())
                .unwrap_or_default();
            write_changed(
                &ownership,
                &serde_json::to_vec_pretty(&json!({
                    "input_sha256": format!("{:x}", Sha256::digest(&bytes)),
                    "provenance": "Native PACKAGEINFO module list. No native unit address brackets established yet.",
                    "modules": modules, "types": [], "classes": [], "anchors": []
                }))?,
            )?;
        }
        let snapshot = ida::run(root, db, "coverage", json!({"chunks":true}))?;
        let functions = array(&snapshot, "functions");
        let mut ranges = NativeRanges::new();
        for f in functions {
            let start = u32::try_from(f["ea"].as_u64().context("missing IDA function address")?)?;
            let chunks: Vec<(u32, u32)> = serde_json::from_value(f["chunks"].clone())?;
            let routine = NativeRoutine {
                name: string(f, "name").to_owned(),
                chunks: chunks
                    .into_iter()
                    .map(|(start, end)| Chunk { start, end })
                    .collect(),
            };
            ensure!(
                ranges.insert(start, routine).is_none(),
                "duplicate IDA function at {start:#x}"
            );
        }
        let count = ranges.len();
        write_changed(
            &cache.join("native_ranges.json"),
            &serde_json::to_vec(&Self { ranges, snapshot })?,
        )?;
        Ok(count)
    }
}

/// Reviewed instruction regions supplement reachability without deriving native
/// code ownership from a rebuilt image. All regions remain inside indexed bodies.
pub(crate) fn reviewed_code(
    root: &Path,
    image: &super::image::Image,
    decoder: &super::x86::Decoder,
    ranges: &NativeRanges,
) -> Result<BTreeMap<u32, Vec<u32>>> {
    #[derive(Deserialize)]
    struct Region {
        routine: u32,
        ranges: Vec<(u32, u32)>,
        reason: String,
    }
    #[derive(Deserialize)]
    struct Evidence {
        input_sha256: String,
        #[serde(default)]
        code_regions: Vec<Region>,
        #[serde(default)]
        not_code: Vec<Value>,
    }
    let path = root.join("reference/native_code_evidence.json");
    if !path.is_file() {
        return Ok(BTreeMap::new());
    }
    let evidence: Evidence = serde_json::from_slice(&fs::read(path)?)?;
    if evidence.code_regions.is_empty() {
        return Ok(BTreeMap::new());
    }
    ensure!(
        evidence
            .input_sha256
            .eq_ignore_ascii_case(&image.file_sha256()),
        "Reviewed instruction regions belong to another native executable"
    );
    let address = |value: &Value| -> Result<u32> {
        if let Some(address) = value.as_u64() {
            return Ok(u32::try_from(address)?);
        }
        Ok(u32::try_from(crate::pascal::annotations::integer(
            value.as_str().context("Invalid non-code address")?,
        )?)?)
    };
    let excluded = evidence
        .not_code
        .iter()
        .map(|row| Ok((address(&row["low"])?, address(&row["high"])?)))
        .collect::<Result<Vec<_>>>()?;
    let mut entries = BTreeMap::new();
    for region in evidence.code_regions {
        ensure!(
            !region.reason.trim().is_empty() && !region.ranges.is_empty(),
            "Empty reviewed code evidence at {:#x}",
            region.routine
        );
        let chunks = &ranges
            .get(&region.routine)
            .context("reviewed code owner missing from native ranges")?
            .chunks;
        let mut instructions = Vec::new();
        let mut previous = 0;
        for (lo, hi) in region.ranges {
            ensure!(
                previous <= lo
                    && lo < hi
                    && chunks
                        .iter()
                        .any(|chunk| { chunk.start <= lo && hi <= chunk.end }),
                "Reviewed code region {lo:#x}..{hi:#x} leaves indexed ownership or overlaps another region"
            );
            ensure!(
                !excluded.iter().any(|&(start, end)| lo < end && start < hi),
                "Reviewed code region {lo:#x}..{hi:#x} overlaps declared data"
            );
            instructions.extend(
                decoder
                    .decode(lo, image.read_exact(lo, (hi - lo) as usize)?)?
                    .into_iter()
                    .map(|instruction| instruction.address),
            );
            previous = hi;
        }
        ensure!(
            entries.insert(region.routine, instructions).is_none(),
            "Duplicate reviewed routine {:#x}",
            region.routine
        );
    }
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reviewed_code_requires_target_ownership_and_complete_instruction_spans() -> Result<()> {
        let root = std::env::temp_dir().join(format!("reviewed-code-{}", std::process::id()));
        fs::create_dir_all(root.join("reference"))?;
        let image = super::super::image::Image::fixture(
            0x1000,
            vec![0xeb, 5, 0xe8, 0, 0, 0, 0, 0xc3],
            vec![],
        );
        let decoder = super::super::x86::Decoder::new()?;
        let ranges =
            serde_json::from_value(json!({"4096":{"chunks":[{"start":4096,"end":4104}]}}))?;
        let valid = json!({
            "input_sha256":image.file_sha256(),
            "code_regions":[{"routine":4096,"ranges":[[4098,4103]],"reason":"Native instruction heads"}]
        });
        for fault in [
            "valid",
            "wrong target",
            "outside",
            "data",
            "truncated",
            "overlap",
            "duplicate",
            "empty reason",
        ] {
            let mut evidence = valid.clone();
            match fault {
                "wrong target" => evidence["input_sha256"] = json!("another image"),
                "outside" => evidence["code_regions"][0]["ranges"] = json!([[4098, 4105]]),
                "data" => evidence["not_code"] = json!([{"low":"0x1002", "high":"0x1007"}]),
                "truncated" => evidence["code_regions"][0]["ranges"] = json!([[4098, 4102]]),
                "overlap" => {
                    evidence["code_regions"][0]["ranges"] = json!([[4098, 4103], [4098, 4103]])
                }
                "duplicate" => evidence["code_regions"]
                    .as_array_mut()
                    .unwrap()
                    .push(valid["code_regions"][0].clone()),
                "empty reason" => evidence["code_regions"][0]["reason"] = json!(" "),
                _ => {}
            }
            fs::write(
                root.join("reference/native_code_evidence.json"),
                serde_json::to_vec(&evidence)?,
            )?;
            let result = reviewed_code(&root, &image, &decoder, &ranges);
            if fault == "valid" {
                assert_eq!(result?, BTreeMap::from([(0x1000, vec![0x1002])]));
            } else {
                assert!(result.is_err(), "accepted {fault}");
            }
        }
        fs::remove_dir_all(root)?;
        Ok(())
    }
}
