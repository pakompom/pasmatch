//! Cross-version names are useful without claiming identical types or layouts.
//! Transfer all assigned match kinds, including near/likely matches, but never
//! promote an unassigned candidate. IDA keeps these as automatic names so a
//! later manual interpretation can take precedence.
use super::{model::*, presentation, quote, write_json};
use anyhow::{Result, ensure};
use serde::Serialize;
use std::{
    collections::BTreeSet,
    fs,
    io::Write,
    path::{Path, PathBuf},
};

#[derive(clap::Args)]
pub struct Args {
    report: PathBuf,
    #[arg(long)]
    db: PathBuf,
    /// Include meaningful MAP/IDA names without a maintained source annotation.
    #[arg(long)]
    all_named: bool,
    /// Inspect proposed changes without modifying or saving the database.
    #[arg(long)]
    dry_run: bool,
    /// CSV of transferred names, addresses, evidence, and application status.
    #[arg(short, long)]
    output: PathBuf,
}

#[derive(Serialize)]
struct Entry {
    target: u32,
    name: String,
    source: u32,
    original: Option<String>,
    kind: Kind,
    unit: String,
    comment: String,
    source_coverage: f32,
    target_coverage: f32,
    shared_calls: u32,
}

fn entries(report: &Report, all_named: bool) -> Result<Vec<Entry>> {
    let mut targets = BTreeSet::new();
    let mut result = Vec::new();
    let labels = report.display_names();
    for row in &report.rows {
        let (Some(kind), Some(target)) = (row.kind, &row.target) else {
            continue;
        };
        if !row.maintained && !all_named {
            continue;
        }
        let Some(name) = row.name.split(" | ").find(|s| {
            !s.is_empty()
                && !["sub_", "nullsub_", "loc_", "unknown_"]
                    .iter()
                    .any(|p| s.starts_with(p))
        }) else {
            continue;
        };
        let target = parse_address(target)?;
        ensure!(
            targets.insert(target),
            "Multiple assigned names at {}",
            address(target)
        );
        let e = row.evidence;
        let mut comment = format!(
            "[pasmatch compare] {}: {} at {}; {}. Coverage: source {:.1}%, target {:.1}%; {} mapped calls.",
            labels[0],
            row.name,
            address(row.source),
            presentation::kind(Some(kind)),
            e.left_coverage * 100.,
            e.right_coverage * 100.,
            e.shared_edges
        );
        if let Some(original) = &row.original {
            comment.push_str(&format!(" Source annotation: {original}."));
        }
        result.push(Entry {
            target,
            name: name.into(),
            source: row.source,
            original: row.original.clone(),
            kind,
            unit: row.unit.clone(),
            comment,
            source_coverage: e.left_coverage,
            target_coverage: e.right_coverage,
            shared_calls: e.shared_edges,
        });
    }
    result.sort_by_key(|entry| entry.target);
    Ok(result)
}

pub fn run(root: &Path, args: Args) -> Result<()> {
    ensure!(
        args.output.extension().and_then(|s| s.to_str()) == Some("csv"),
        "Name-transfer output must end in .csv"
    );
    let report: Report = serde_json::from_slice(&fs::read(&args.report)?)?;
    ensure!(
        report.version == RESULT_VERSION,
        "Unsupported comparison report version"
    );
    let entries = entries(&report, args.all_named)?;
    ensure!(!entries.is_empty(), "No assigned source names to transfer");
    if let Some(parent) = args.output.parent() {
        fs::create_dir_all(parent)?;
    }
    let result = pasmatch::inspect::ida::raw(
        root,
        &args.db,
        "comparison_apply",
        serde_json::json!({
            "sha256": report.sha256[1], "entries": entries, "apply": !args.dry_run,
        }),
    )?;
    write_json(&args.output.with_extension("apply.json"), &result)?;
    let rows = result["rows"]
        .as_array()
        .ok_or_else(|| anyhow::anyhow!("Missing application rows"))?;
    ensure!(
        rows.len() == entries.len(),
        "Incomplete name-transfer receipt"
    );
    let mut out = std::io::BufWriter::new(fs::File::create(&args.output)?);
    writeln!(
        out,
        "Function,Target address,Source unit,Source address,Original source address,Match,Source body covered,Target body covered,Shared calls,IDA name,Status"
    )?;
    for (entry, applied) in entries.iter().zip(rows) {
        let fields = [
            entry.name.clone(),
            address(entry.target),
            entry.unit.clone(),
            address(entry.source),
            entry.original.clone().unwrap_or_default(),
            presentation::kind(Some(entry.kind)).into(),
            format!("{:.1}%", entry.source_coverage * 100.),
            format!("{:.1}%", entry.target_coverage * 100.),
            entry.shared_calls.to_string(),
            applied["name"].as_str().unwrap_or_default().into(),
            applied["status"].as_str().unwrap_or_default().into(),
        ];
        writeln!(
            out,
            "{}",
            fields
                .iter()
                .map(|s| quote(s))
                .collect::<Vec<_>>()
                .join(",")
        )?;
    }
    out.flush()?;
    println!(
        "{} → {}",
        report.display_names()[0],
        report.display_names()[1]
    );
    for (status, count) in result["counts"].as_object().into_iter().flatten() {
        println!("  {status}: {count}");
    }
    println!(
        "{}: {}",
        if args.dry_run {
            "Preview"
        } else {
            "Saved names"
        },
        args.output.display()
    );
    Ok(())
}
