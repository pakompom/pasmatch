//! Human-facing names and summaries. Detailed numeric evidence stays in JSON.
use super::model::*;
use std::fmt::Write;

pub use pasmatch::util::number as count;

pub fn kind(kind: Option<Kind>) -> &'static str {
    match kind {
        Some(Kind::Exact) => "Same instruction pattern",
        Some(Kind::Near) => "Similar body",
        Some(Kind::Binding) => "Same registered callback",
        Some(Kind::Role) => "Same class method",
        Some(Kind::Order) => "Supported local order",
        Some(Kind::Expanded) => "Expanded or shortened body",
        Some(Kind::Likely) => "Likely match",
        Some(Kind::Lineage) => "Matched through another version",
        None => "Unassigned candidate",
    }
}

pub fn status(row: &Row) -> &'static str {
    if row.target.is_none() {
        "Unmatched"
    } else {
        kind(row.kind)
    }
}

#[derive(Default)]
struct Metrics {
    functions: usize,
    assigned: usize,
    instructions: usize,
    assigned_instructions: usize,
    source_lcs: f64,
    pair_instructions: usize,
    weighted_coarse: f64,
    weighted_fine: f64,
    high_similarity_candidate: usize,
    occupied_candidate: usize,
    close_alternative: usize,
    no_candidate: usize,
}

impl Metrics {
    fn from_rows<'a>(rows: impl IntoIterator<Item = &'a Row>) -> Self {
        let mut result = Self::default();
        for row in rows {
            result.functions += 1;
            result.instructions += row.instructions;
            if row.kind.is_some() {
                result.assigned += 1;
                result.assigned_instructions += row.instructions;
                let weight = row.instructions + row.target_instructions;
                result.pair_instructions += weight;
                result.weighted_coarse += row.evidence.coarse as f64 * weight as f64;
                result.weighted_fine += row.evidence.fine as f64 * weight as f64;
                result.source_lcs += row.evidence.left_coverage as f64 * row.instructions as f64;
            } else if let Some(target) = &row.target {
                result.high_similarity_candidate += usize::from(row.evidence.fine >= 0.9);
                result.occupied_candidate += usize::from(
                    row.alternatives
                        .iter()
                        .any(|a| address(a.target) == *target && a.assigned_to.is_some()),
                );
                result.close_alternative += usize::from(
                    row.margin < 0.025
                        && row
                            .alternatives
                            .iter()
                            .any(|a| address(a.target) != *target),
                );
            } else {
                result.no_candidate += 1;
            }
        }
        result
    }
}

fn percentage(numerator: f64, denominator: usize) -> String {
    if denominator == 0 {
        "n/a".into()
    } else {
        format!("{:.2}%", numerator * 100. / denominator as f64)
    }
}

fn metrics_summary(out: &mut String, title: &str, m: &Metrics) {
    let _ = writeln!(out, "{title}");
    let _ = writeln!(
        out,
        "  Function assignments: {} / {} ({})",
        count(m.assigned),
        count(m.functions),
        percentage(m.assigned as f64, m.functions)
    );
    let _ = writeln!(
        out,
        "  Source instructions in assigned functions: {} / {} ({})",
        count(m.assigned_instructions),
        count(m.instructions),
        percentage(m.assigned_instructions as f64, m.instructions)
    );
    let _ = writeln!(
        out,
        "  Source instructions covered by coarse LCS: {}",
        percentage(m.source_lcs, m.instructions)
    );
    let _ = writeln!(
        out,
        "  Assigned-pair similarity: {} coarse; {} fine",
        percentage(m.weighted_coarse, m.pair_instructions),
        percentage(m.weighted_fine, m.pair_instructions)
    );
    let unresolved = m.functions - m.assigned;
    let _ = writeln!(out, "  Unassigned functions: {}", count(unresolved));
    if unresolved > 0 {
        let _ = writeln!(
            out,
            "    Top candidate has ≥90% fine similarity: {}",
            count(m.high_similarity_candidate)
        );
        let _ = writeln!(
            out,
            "    Top candidate already assigned elsewhere: {}",
            count(m.occupied_candidate)
        );
        let _ = writeln!(
            out,
            "    Close alternative (<2.5 score points): {}",
            count(m.close_alternative)
        );
        let _ = writeln!(out, "    No retrieved candidate: {}", count(m.no_candidate));
    }
}

pub fn summary(report: &Report, details: bool) -> String {
    let [left, right] = report.display_names();
    let mut out = format!("{left} → {right}\n");
    if let Some(via) = &report.via_label {
        let _ = writeln!(out, "Using {via} as an intermediate version");
    }
    out.push('\n');
    let game = Metrics::from_rows(
        report
            .rows
            .iter()
            .filter(|r| r.maintained && r.category == "game_engine"),
    );
    if game.functions > 0 {
        metrics_summary(
            &mut out,
            "Maintained game functions (VCL, RTL, imports and third-party code excluded):",
            &game,
        );
        out.push('\n');
    }
    metrics_summary(
        &mut out,
        "All indexed functions:",
        &Metrics::from_rows(&report.rows),
    );
    out.push_str("\nAssignment rate is not code similarity. Assigned-pair similarities are\nweighted by both bodies' instruction counts and exclude unassigned functions.\nCoarse LCS coverage uses all source instructions as its denominator.\nUnassigned diagnostics can overlap; they do not establish absent or changed code.\n\n");
    for (&k, &n) in &report.by_kind {
        if n > 0 {
            let _ = writeln!(out, "  {:<33} {:>7}", kind(Some(k)), count(n));
        }
    }
    let _ = writeln!(out, "\nCompleted in {:.1} s", report.seconds);
    if details {
        let _ = writeln!(
            out,
            "Candidate pairs scored: {}",
            count(report.scored_pairs)
        );
        if report.holdout.total > 0 {
            let _ = writeln!(
                out,
                "Withheld pairs: {} correct, {} wrong, {} unassigned",
                count(report.holdout.correct),
                count(report.holdout.wrong.len()),
                count(report.holdout.total - report.holdout.matched)
            );
        }
    }
    out
}

pub fn function(report: &Report, row: &Row, details: bool) -> String {
    let labels = report.display_names();
    let mut out = format!("{}\n{}\n\n", row.name, status(row));
    let _ = writeln!(
        out,
        "{}: {} · {} instructions",
        labels[0],
        address(row.source),
        count(row.instructions)
    );
    if let Some(target) = &row.target {
        let _ = writeln!(
            out,
            "{}: {} · {} instructions",
            labels[1],
            target,
            count(row.target_instructions)
        );
        if let Some(name) = &row.target_name
            && !name.starts_with("sub_")
            && name != &row.name
        {
            let _ = writeln!(out, "Target function: {name}");
        }
        out.push_str(if row.kind.is_some() {
            "\nCoarse LCS instruction coverage:\n"
        } else {
            "\nCandidate coarse LCS coverage (correspondence unassigned):\n"
        });
        let _ = writeln!(
            out,
            "  {:>5.1}% of {}",
            row.evidence.left_coverage * 100.,
            labels[0]
        );
        let _ = writeln!(
            out,
            "  {:>5.1}% of {}",
            row.evidence.right_coverage * 100.,
            labels[1]
        );
        let _ = writeln!(
            out,
            "Shared call relationships: {}",
            count(row.evidence.shared_edges as usize)
        );
        if row.evidence.call_sites > 0 {
            let _ = writeln!(
                out,
                "Matched parents supporting call or code-reference sites: {}",
                count(row.evidence.call_sites as usize)
            );
        }
        if !row.shared_strings.is_empty() {
            out.push_str("Shared strings:\n");
            for s in &row.shared_strings {
                let _ = writeln!(out, "  {}", s.escape_debug());
            }
        }
        if details {
            let e = row.evidence;
            let _ = writeln!(
                out,
                "\nRanking score: {:.3}; margin: {:.3}\nBody similarity: {:.3}; fine similarity: {:.3}; call context: {:.3}",
                e.score, row.margin, e.coarse, e.fine, e.context
            );
        }
    }
    let alternatives: Vec<_> = row
        .alternatives
        .iter()
        .filter(|a| Some(address(a.target)) != row.target)
        .collect();
    if !alternatives.is_empty() {
        out.push_str("\nOther candidates:\n");
        for a in alternatives {
            let _ = write!(out, "  {}", address(a.target));
            if details {
                let _ = write!(out, " · score {:.3}", a.score);
            }
            if let Some(owner) = &a.assigned_to {
                let _ = write!(out, " · already matched to {owner}");
            }
            out.push('\n');
        }
    }
    out
}

pub fn matrix(reports: &[Report]) -> String {
    let names: Vec<_> = reports.iter().map(Report::display_names).collect();
    let width = names
        .iter()
        .flatten()
        .map(|s| s.chars().count())
        .max()
        .unwrap_or(8);
    let mut out = format!(
        "{:<width$}  {:<width$}  {:<4}  {:>15}  {:>9}  {:>11}  {:>10}\n",
        "From", "To", "Scope", "Assigned / total", "Assigned", "Src instr.", "Fine sim."
    );
    for (r, [left, right]) in reports.iter().zip(names) {
        let game = Metrics::from_rows(
            r.rows
                .iter()
                .filter(|row| row.maintained && row.category == "game_engine"),
        );
        let (scope, metrics) = if game.functions > 0 {
            ("game", game)
        } else {
            ("all", Metrics::from_rows(&r.rows))
        };
        let _ = writeln!(
            out,
            "{left:<width$}  {right:<width$}  {scope:<4}  {:>15}  {:>9}  {:>11}  {:>10}",
            format!("{} / {}", count(metrics.assigned), count(metrics.functions)),
            percentage(metrics.assigned as f64, metrics.functions),
            percentage(metrics.assigned_instructions as f64, metrics.instructions),
            percentage(metrics.weighted_fine, metrics.pair_instructions)
        );
    }
    out.push_str("\ngame = maintained game functions; excludes VCL, RTL, imports and third-party code.\nSrc instr. = source instructions in assigned functions / all source instructions.\nFine sim. = normalized similarity among assigned pairs, weighted by both bodies'\ninstruction counts. Assignment rate is not code similarity.\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(instructions: usize, target_instructions: usize, assigned: bool) -> Row {
        Row {
            source: 0x1000,
            name: "Engine.Function".into(),
            unit: "Engine".into(),
            category: "game_engine".into(),
            maintained: true,
            original: None,
            instructions,
            target: Some("0x00002000".into()),
            target_name: None,
            target_instructions,
            kind: assigned.then_some(Kind::Near),
            margin: 0.,
            evidence: Evidence {
                coarse: 0.75,
                fine: 0.5,
                left_coverage: 0.6,
                ..Evidence::default()
            },
            shared_strings: vec![],
            roles: vec![],
            alternatives: vec![],
        }
    }

    #[test]
    fn assignment_coverage_is_distinct_from_lcs_and_conditional_similarity() {
        let rows = [row(100, 200, true), row(50, 50, false)];
        let m = Metrics::from_rows(&rows);
        assert_eq!(m.assigned, 1);
        assert_eq!(m.instructions, 150);
        assert_eq!(m.assigned_instructions, 100);
        assert_eq!(m.pair_instructions, 300);
        assert!((m.source_lcs - 60.).abs() < 1e-4);
        assert_eq!(
            percentage(m.assigned_instructions as f64, m.instructions),
            "66.67%"
        );
        assert_eq!(percentage(m.source_lcs, m.instructions), "40.00%");
        assert_eq!(percentage(m.weighted_fine, m.pair_instructions), "50.00%");
    }

    #[test]
    fn unassigned_high_similarity_candidate_is_never_counted_as_an_assignment() {
        let mut r = row(100, 100, false);
        r.evidence.fine = 1.;
        r.alternatives = vec![
            Alternative {
                target: 0x2000,
                score: 1.,
                assigned_to: Some("0x00003000".into()),
            },
            Alternative {
                target: 0x4000,
                score: 1.,
                assigned_to: None,
            },
        ];
        let m = Metrics::from_rows([&r]);
        assert_eq!(m.assigned, 0);
        assert_eq!(m.assigned_instructions, 0);
        assert_eq!(m.high_similarity_candidate, 1);
        assert_eq!(m.occupied_candidate, 1);
        assert_eq!(m.close_alternative, 1);
        assert_eq!(percentage(m.weighted_fine, m.pair_instructions), "n/a");
    }

    #[test]
    fn empty_metrics_have_no_nan_percentages() {
        let m = Metrics::from_rows(std::iter::empty());
        let mut out = String::new();
        metrics_summary(&mut out, "Empty", &m);
        assert!(!out.contains("NaN"));
        assert!(out.contains("n/a"));
    }
}
