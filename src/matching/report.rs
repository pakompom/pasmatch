//! Compact per-unit progress; byte similarity and native coverage stay distinct.
pub use crate::util::number;
use crate::{
    inspect::coverage::{self, n},
    matching::Comparison,
    matching::imports::ImportBody,
    matching::session::SessionResult,
    matching::stock::StockBody,
    native::intervals::{self, Index},
    project::Project,
    util::{array, string, yes},
};
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
pub fn percent(n: usize, d: usize) -> String {
    if d == 0 {
        return "—".into();
    }
    let v = 100. * n as f64 / d as f64;
    if n < d && (v * 100.).round() == 10000. {
        ">99.99%".into()
    } else {
        format!("{v:.2}%")
    }
}
pub fn routine(result: &Comparison) -> String {
    let mut note = if result.exact {
        "exact".into()
    } else {
        format!("{} → {} bytes", result.original_bytes, result.rebuilt_bytes)
    };
    if !result.unresolved.is_empty() {
        note += &format!("; {} unresolved references", result.unresolved.len());
    }
    format!(
        "{:52} {:>7}  {note}",
        if result.name.contains('.') {
            result.name.clone()
        } else {
            result.name.replacen('_', ".", 1)
        },
        percent(result.relocated_equal, result.denominator())
    )
}
pub fn source_bodies(session: &SessionResult) -> String {
    let results = session.rows.iter().map(|r| &r.2).collect::<Vec<_>>();
    let label = if session.image.is_some() {
        "Linked source bodies"
    } else {
        "Retained bodies"
    };
    let exact = results.iter().filter(|r| r.exact).count();
    let exact_bytes: usize = results
        .iter()
        .filter(|r| r.exact)
        .map(|r| r.original_bytes)
        .sum();
    let native: usize = results.iter().map(|r| r.original_bytes).sum();
    let denominator: usize = results.iter().map(|r| r.denominator()).sum();
    let equal: usize = results.iter().map(|r| r.relocated_equal).sum();
    format!(
        "{label}: {}/{} exact; {}/{} native bytes in exact bodies ({}).\nByte similarity: {} ({}/{}); weighted over compared bodies, not overall coverage.",
        number(exact),
        number(results.len()),
        number(exact_bytes),
        number(native),
        percent(exact_bytes, native),
        percent(equal, denominator),
        number(equal),
        number(denominator)
    )
}
#[derive(Default, Clone, Serialize, Deserialize)]
pub struct Group {
    pub name: String,
    pub native: usize,
    pub declared: usize,
    pub retained: usize,
    pub exact: usize,
    pub native_bytes: usize,
    pub retained_bytes: usize,
    pub exact_bytes: usize,
    #[serde(default)]
    pub stock_exact: usize,
    #[serde(default)]
    pub stock_exact_bytes: usize,
}
impl Group {
    fn named(name: &str) -> Self {
        Self {
            name: name.into(),
            ..Default::default()
        }
    }
    fn add(&mut self, function: &Value, credit: Option<Credit<'_>>) {
        self.native += 1;
        self.declared +=
            usize::from(["declared", "name_only"].contains(&string(function, "status")));
        let exact_bytes = match credit {
            Some(Credit::Source(r)) => {
                self.retained += 1;
                self.retained_bytes += r.original_bytes;
                r.exact.then_some(r.original_bytes)
            }
            Some(Credit::Stock(body)) => {
                self.stock_exact += 1;
                self.stock_exact_bytes += body.bytes;
                Some(body.bytes)
            }
            Some(Credit::Import(body)) => Some(body.bytes),
            None => None,
        };
        if let Some(bytes) = exact_bytes {
            self.exact += 1;
            self.exact_bytes += bytes;
        }
    }
}

#[derive(Clone, Copy)]
enum Credit<'a> {
    Source(&'a Comparison),
    Stock(&'a StockBody),
    Import(&'a ImportBody),
}

pub fn byte_ranges(report: &Value) -> Result<Vec<(String, String, usize)>> {
    let spans = Index::new(
        array(report, "units")
            .iter()
            .map(|r| {
                let mut r = r.clone();
                r["high"] = json!(n(&r, "high") + 1);
                r
            })
            .collect(),
    )?;
    let imports = Index::new(
        array(report, "functions")
            .iter()
            .filter(|r| yes(r, "import_thunk"))
            .map(|r| json!({"low":r["ea"],"high":r["end"]}))
            .collect(),
    )?;
    let cuts = spans
        .rows
        .iter()
        .chain(&imports.rows)
        .flat_map(|r| [n(r, "low"), n(r, "high")])
        .collect::<BTreeSet<_>>();
    let ranges = intervals::merge(
        array(report, "functions")
            .iter()
            .flat_map(|r| array(r, "chunks"))
            .map(|r| (r[0].as_u64().unwrap() as u32, r[1].as_u64().unwrap() as u32))
            .collect(),
    )?;
    let mut out = Vec::new();
    for (mut low, high) in ranges {
        while low < high {
            let end = cuts
                .range(low + 1..)
                .next()
                .copied()
                .unwrap_or(high)
                .min(high);
            let (name, category) = if imports.at(low).is_some() {
                ("Import thunks", "imports")
            } else if let Some(span) = spans.at(low) {
                (string(span, "unit"), string(span, "category"))
            } else {
                ("Unattributed", "unresolved")
            };
            out.push((name.into(), category.into(), (end - low) as usize));
            low = end;
        }
    }
    Ok(out)
}
pub const CATEGORIES: [(&str, &str); 5] = [
    ("game_engine", "Game / engine"),
    ("stdlib", "RTL / VCL / API units"),
    ("third_party", "Third-party libraries"),
    ("imports", "Import thunks"),
    ("unresolved", "Unattributed"),
];
fn native_groups(
    report: &Value,
    rows: &[(String, u32, Comparison)],
    stock: &[StockBody],
    imports: &[&ImportBody],
) -> Result<(Vec<Group>, Group, Vec<Group>, Group)> {
    check_inventory(report)?;
    // Each native entry receives exactly one kind of credit, shared by all
    // unit/category totals. A stock or import proof cannot double-count source.
    let mut credits = BTreeMap::new();
    for (address, credit) in rows
        .iter()
        .map(|(_, a, r)| (*a, Credit::Source(r)))
        .chain(stock.iter().map(|b| (b.address, Credit::Stock(b))))
        .chain(imports.iter().map(|b| (b.address, Credit::Import(b))))
    {
        ensure!(
            credits.insert(address, credit).is_none(),
            "Duplicate comparison entry at {address:#x}"
        );
    }
    let functions = array(report, "functions")
        .iter()
        .map(|r| (n(r, "ea"), r))
        .collect::<BTreeMap<_, _>>();
    let missing = credits
        .keys()
        .filter(|a| !functions.contains_key(a))
        .count();
    ensure!(
        missing == 0,
        "{missing} compared entries absent from current IDA coverage; run pasmatch index"
    );
    let mut units: BTreeMap<String, Group> = BTreeMap::new();
    let mut categories = CATEGORIES
        .into_iter()
        .map(|(key, label)| (key, Group::named(label)))
        .collect::<BTreeMap<_, _>>();
    let mut total = Group::named("All indexed functions");
    for (&address, function) in &functions {
        let credit = credits.get(&address).copied();
        let size = n(function, "size") as usize;
        match credit {
            Some(Credit::Source(r)) => ensure!(
                r.original_bytes <= size,
                "Native extent changed for {}; run pasmatch index",
                r.name
            ),
            Some(Credit::Stock(body)) => ensure!(
                body.bytes == size,
                "Stock native extent changed for {}; run pasmatch index",
                body.name
            ),
            Some(Credit::Import(body)) => ensure!(
                string(function, "category") == "imports" && body.bytes == 6 && body.bytes == size,
                "Native import extent changed at {address:#x}; run pasmatch index"
            ),
            None => {}
        }
        let category = string(function, "category");
        let name = if category == "imports" {
            "Import thunks"
        } else {
            function["unit"].as_str().unwrap_or("Unattributed")
        };
        let group = units
            .entry(name.into())
            .or_insert_with(|| Group::named(name));
        for group in [group, categories.get_mut(category).unwrap(), &mut total] {
            group.add(function, credit);
        }
    }
    for (name, category, size) in byte_ranges(report)? {
        units
            .entry(name.clone())
            .or_insert_with(|| Group::named(&name))
            .native_bytes += size;
        categories.get_mut(category.as_str()).unwrap().native_bytes += size;
        total.native_bytes += size;
    }
    ensure!(
        units
            .values()
            .all(|g| g.retained_bytes <= g.native_bytes && g.exact_bytes <= g.native_bytes),
        "Compared bytes exceed attributed native extents; refresh pasmatch index and inspect ownership"
    );
    let mut active = units
        .values()
        .filter(|g| g.retained > 0 || g.exact > 0)
        .cloned()
        .collect::<Vec<_>>();
    active.sort_by_key(|g| g.name.to_lowercase());
    let inactive = units
        .values()
        .filter(|g| g.retained == 0 && g.exact == 0)
        .collect::<Vec<_>>();
    let untouched = Group {
        name: format!("No retained bodies ({} groups)", inactive.len()),
        native: inactive.iter().map(|g| g.native).sum(),
        declared: inactive.iter().map(|g| g.declared).sum(),
        native_bytes: inactive.iter().map(|g| g.native_bytes).sum(),
        ..Default::default()
    };
    Ok((
        active,
        untouched,
        CATEGORIES
            .iter()
            .map(|(k, _)| categories.remove(k).unwrap())
            .collect(),
        total,
    ))
}
pub fn table(groups: &[Group]) -> String {
    let width = groups
        .iter()
        .map(|g| g.name.len())
        .max()
        .unwrap_or(0)
        .max(24);
    let mut lines = vec![format!(
        "{:width$}  {:>20}  {:>8}  {:>12}  {:>12}  {:>7}  {:>7}",
        "Unit / scope",
        "Exact/kept/native",
        "Declared",
        "Exact bytes",
        "Native bytes",
        "Exact%",
        "Kept%"
    )];
    for g in groups {
        lines.push(format!(
            "{:width$}  {:>20}  {:>8}  {:>12}  {:>12}  {:>7}  {:>7}",
            g.name,
            format!(
                "{}/{}/{}",
                number(g.exact),
                number(g.retained),
                number(g.native)
            ),
            number(g.declared),
            number(g.exact_bytes),
            number(g.native_bytes),
            percent(g.exact_bytes, g.native_bytes),
            percent(g.retained_bytes, g.native_bytes)
        ));
    }
    lines.join("\n")
}
pub fn source_summary(rows: &[(String, u32, Comparison)]) -> String {
    let mut groups: BTreeMap<&str, Vec<&Comparison>> = BTreeMap::new();
    for (unit, _, r) in rows {
        groups.entry(unit).or_default().push(r);
    }
    let mut groups = groups.into_iter().collect::<Vec<_>>();
    groups.sort_by_key(|(n, _)| n.to_lowercase());
    let mut lines =
        vec!["Source unit                    Exact/kept    Exact bytes / kept bytes".into()];
    for (name, rows) in groups {
        let exact = rows.iter().filter(|r| r.exact).count();
        let bytes = rows
            .iter()
            .filter(|r| r.exact)
            .map(|r| r.original_bytes)
            .sum();
        let kept = rows.iter().map(|r| r.original_bytes).sum();
        lines.push(format!(
            "{name:30} {:>10}    {:>11} / {}",
            format!("{}/{}", number(exact), number(rows.len())),
            number(bytes),
            number(kept)
        ));
    }
    lines.join("\n")
}
pub fn overall(project: &mut Project, result: &SessionResult, snapshot: &Value) -> String {
    let full = (|| -> Result<String> {
        let report = inventory(project, snapshot)?;
        render_overall(project, result, &report, Verified::default(), None)
    })();
    full.unwrap_or_else(|e| {
        format!(
            "Native coverage unavailable: {e}\n{}",
            source_summary(&result.rows)
        )
    })
}

pub(super) fn inventory(project: &mut Project, snapshot: &Value) -> Result<Value> {
    let evidence = serde_json::from_slice(&fs::read(
        project.root.join("reference/unit_ownership.json"),
    )?)?;
    let manifest = project.compiler.build()?;
    let report = coverage::report(snapshot, &evidence, &manifest, &project.compiler.decls)?;
    check_inventory(&report)?;
    Ok(report)
}

fn check_inventory(report: &Value) -> Result<()> {
    ensure!(
        array(report, "issues").is_empty() && array(report, "conflicts").is_empty(),
        "Cannot match with unresolved native ownership. Issues: {}. Conflicts: {}",
        report["issues"],
        report["conflicts"]
    );
    Ok(())
}

#[derive(Default)]
pub(super) struct Verified<'a> {
    pub stock: Option<&'a [StockBody]>,
    pub imports: Option<&'a [ImportBody]>,
    pub stock_imports: &'a [ImportBody],
    pub stock_source: Option<&'a super::stock::linked::Proofs>,
}

impl Verified<'_> {
    pub fn all_imports(&self) -> Vec<&ImportBody> {
        let mut by_address = BTreeMap::new();
        for body in self
            .imports
            .unwrap_or_default()
            .iter()
            .chain(self.stock_imports)
        {
            by_address.entry(body.address).or_insert(body);
        }
        by_address.into_values().collect()
    }
}

pub(super) fn image_summary(image: &Value) -> String {
    let Some(file) = image["file"].as_str() else {
        return String::new();
    };
    let unavailable = image["unavailable"]
        .as_object()
        .map_or(0, |entries| entries.len());
    let stubs = image["raising_stubs"]
        .as_object()
        .map_or(0, |entries| entries.len());
    let slots = array(image, "abstract_slots").len();
    format!(
        "Linked executable: {file}. All exact bodies come from this image.\nSource entries without a unique linked body: {unavailable}. Raising stubs: {stubs}. Concrete virtual slots linked to the abstract handler: {slots}.\n"
    )
}

pub(super) fn render_overall(
    project: &Project,
    result: &SessionResult,
    report: &Value,
    verified: Verified<'_>,
    output: Option<(&Path, &str)>,
) -> Result<String> {
    let imports = verified.all_imports();
    let (mut active, untouched, categories, total) = native_groups(
        report,
        &result.rows,
        verified.stock.unwrap_or_default(),
        &imports,
    )?;
    let warning = coverage::inventory_warning(report)
        .map(|s| format!("{s}\n"))
        .unwrap_or_default();
    let image = if let Some((file, digest)) = &result.image {
        json!({
            "file": file,
            "sha256": digest,
            "unavailable": result.unavailable,
            "raising_stubs": result.raising_stubs,
            "abstract_slots": result.abstract_slots,
        })
    } else {
        Value::Null
    };
    if let Some((path, stock_key)) = output {
        let mut data = json!({
            "stock_key": stock_key,
            "target": project.settings.target,
            "inventory_complete": report["inventory_complete"],
            "total": total,
            "categories": categories,
            "units": active,
            "untouched": untouched,
            "stock_bodies": verified.stock.unwrap_or_default(),
        });
        if verified.imports.is_some() {
            data["import_bodies"] = json!(imports);
            data["stock_import_bodies"] = json!(verified.stock_imports);
        }
        if !image.is_null() {
            data["comparison_image"] = image.clone();
        }
        if let Some(source) = verified.stock_source {
            data["stock_source_bindings"] = json!(source);
        }
        // Readers can continue using the last complete report during a new match.
        let temporary = path.with_extension("json.tmp");
        fs::write(&temporary, serde_json::to_vec_pretty(&data)?)?;
        fs::rename(temporary, path)?;
    }
    if untouched.native_bytes > 0 {
        active.push(untouched);
    }
    let stock_summary = if verified.stock.is_some() {
        format!(
            "Exact coverage includes {} verified stock-library routines ({} native bytes).\n",
            number(total.stock_exact),
            number(total.stock_exact_bytes)
        )
    } else {
        String::new()
    };
    let import_summary = if verified.imports.is_some() {
        format!(
            "Exact coverage includes {} verified import thunks.\n",
            number(imports.len())
        )
    } else {
        String::new()
    };
    let mut categories = categories;
    categories.push(total);
    Ok(format!(
        "Native coverage by attributed unit (indexed IDA inventory / maintained headers)\n{}{warning}Kept = linked source implementations; declared includes name-only entries.\n{stock_summary}{import_summary}{}\n\n{}\nExact% / Kept% use native bytes; only fully exact bodies earn exact coverage.\nUnit brackets are evidence spans, not complete original boundaries; gaps remain unattributed.\nNative bytes count unique function ranges, including inline data; shared tails count once at their code location.",
        image_summary(&image),
        table(&active),
        table(&categories)
    ))
}

pub fn mismatches(rows: &[(String, u32, Comparison)], reports: &Path) -> String {
    let bad = rows.iter().filter(|r| !r.2.exact).collect::<Vec<_>>();
    if bad.is_empty() {
        return String::new();
    }
    let mut lines = vec![format!("\nNon-exact bodies ({}):", number(bad.len()))];
    for (unit, address, result) in bad.iter().take(10) {
        lines.push(routine(result));
        lines.push(format!(
            "  {}",
            reports
                .join(unit)
                .join(format!("{address:08X}"))
                .join("report.txt")
                .display()
        ));
    }
    if bad.len() > 10 {
        lines.push(format!(
            "  {} more; use --verbose or select a unit. All mismatch reports are saved.",
            number(bad.len() - 10)
        ));
    }
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::image::{Import, ImportName};

    #[test]
    fn ownership_failure_is_reported_before_consuming_the_function_inventory() {
        let evidence = json!({"issues":["OldUnit: header unit mapping no longer matches a source unit"],"conflicts":[]});
        let error = check_inventory(&evidence).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("OldUnit: header unit mapping no longer matches a source unit")
        );
    }

    #[test]
    fn verified_import_credit_leaves_native_inventory_and_stock_totals_intact() -> Result<()> {
        let evidence = json!({"functions": [
            {"ea": 4096, "end": 4102, "size": 6, "chunks": [[4096, 4102]],
             "category": "imports", "import_thunk": true},
            {"ea": 4104, "end": 4110, "size": 6, "chunks": [[4104, 4110]],
             "category": "imports", "import_thunk": true},
        ]});
        let body = ImportBody {
            address: 4096,
            bytes: 6,
            import: Import {
                dll: "test.dll".into(),
                name: ImportName::Ordinal(1),
            },
            reference: "fixture.exe".into(),
            worker: "fixture".into(),
            reference_address: 8192,
        };
        let (_, _, _, baseline) = native_groups(&evidence, &[], &[], &[])?;
        let (active, untouched, groups, accepted) = native_groups(&evidence, &[], &[], &[&body])?;
        assert_eq!(
            (accepted.native, accepted.native_bytes),
            (baseline.native, baseline.native_bytes)
        );
        assert_eq!((accepted.native, accepted.native_bytes), (2, 12));
        assert_eq!((accepted.exact, accepted.exact_bytes), (1, 6));
        assert_eq!((accepted.retained, accepted.stock_exact), (0, 0));
        let imports = groups
            .iter()
            .find(|group| group.name == "Import thunks")
            .unwrap();
        assert_eq!((imports.exact, imports.exact_bytes), (1, 6));
        assert_eq!(active[0].name, "Import thunks");
        assert_eq!(untouched.native_bytes, 0);
        assert!(native_groups(&evidence, &[], &[], &[&body, &body]).is_err());
        Ok(())
    }
}
