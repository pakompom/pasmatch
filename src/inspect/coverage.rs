//! Evidence-bracket ownership and declaration coverage, independent of IDA transport.
use crate::{
    matching::symbols::unit,
    pascal::model::Decl,
    util::{array, string, yes},
};
use anyhow::{Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
pub const CATEGORIES: [&str; 5] = [
    "game_engine",
    "stdlib",
    "third_party",
    "imports",
    "unresolved",
];
pub const STDLIB: &str = "system sysinit types windows sysutils sysconst rtlconsts consts classes typinfo variants varutils registry helpintfs graphics stdctrls extctrls dialogs clipbrd stdactns menus controls imglist actnlist forms math dateutils strutils widestrutils inifiles syncobjs messages activex imagehlp uxtheme commctrl comctrls dwmapi themes contnrs imm multimon shlobj urlmon wininet regstr shellapi dlgs graphutil printers winspool commdlg flatsb mmsystem direct3d9 directsound vfw tlhelp32 psapi accctrl aclapi directdraw buttons comstrs extactns extdlgs listactns mapi richedit toolwin winhelpviewer";
pub fn category(unit: &str) -> &'static str {
    let unit = unit.to_lowercase();
    if STDLIB.split_whitespace().any(|s| s == unit) {
        "stdlib"
    } else if ["jpeg", "jconsts", "fgint", "fgintrsa", "vorbisfile"].contains(&unit.as_str()) {
        "third_party"
    } else {
        "game_engine"
    }
}
fn span_category(span: &Value) -> &str {
    span["category"]
        .as_str()
        .unwrap_or_else(|| category(string(span, "unit")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owned_chunks_across_sections_keep_their_unit() -> Result<()> {
        let snapshot = json!({"sections":[
            {"name":"first","low":4096,"high":8192},
            {"name":"second","low":8192,"high":12288}],
            "functions":[{"ea":8188,"end":8192,"size":12,
                "chunks":[[8192,8200],[8188,8192]]}],"classes":[]});
        let evidence = json!({"modules":["Space"]});
        let manifest = json!({"functions":[{"addr":8188,"source":"source/Space.pas:1"}]});
        let result = report(&snapshot, &evidence, &manifest, &[])?;
        assert!(array(&result, "conflicts").is_empty() && array(&result, "issues").is_empty());
        let ranges = crate::matching::report::byte_ranges(&result)?;
        assert_eq!(
            ranges,
            vec![
                ("Space".into(), "game_engine".into(), 4),
                ("Space".into(), "game_engine".into(), 8)
            ]
        );
        Ok(())
    }

    #[test]
    fn detached_handler_tails_keep_their_physical_unit_and_inventory() -> Result<()> {
        let snapshot = json!({"sections":[{"name":"CODE","low":0x1000,"high":0x2000}],
            "functions":[
                {"ea":0x1000,"end":0x1010,"size":16,"chunks":[[0x1000,0x1010]]},
                {"ea":0x1300,"end":0x1310,"size":16,"chunks":[[0x1300,0x1310]]},
                {"ea":0x1500,"end":0x1510,"size":38,
                 "chunks":[[0x1100,0x1110],[0x1120,0x1126],[0x1500,0x1510]]},
                {"ea":0x1600,"end":0x1610,"size":32,
                 "chunks":[[0x1100,0x1110],[0x1600,0x1610]]}
            ],"classes":[]});
        let evidence = json!({"modules":["System","First","Second"],
            "anchors":[{"unit":"System","functions":[0x1000,0x1300]}]});
        let mut manifest = json!({"functions":[
            {"addr":0x1500,"source":"source/First.pas:1"},
            {"addr":0x1600,"source":"source/Second.pas:1"}]});
        let result = report(&snapshot, &evidence, &manifest, &[])?;
        assert!(array(&result, "conflicts").is_empty() && array(&result, "issues").is_empty());
        for (original, reported) in array(&snapshot, "functions")
            .iter()
            .zip(array(&result, "functions"))
        {
            assert_eq!(original["chunks"], reported["chunks"]);
            assert_eq!(original["size"], reported["size"]);
        }
        let mut bytes = BTreeMap::new();
        for (unit, _, size) in crate::matching::report::byte_ranges(&result)? {
            *bytes.entry(unit).or_insert(0) += size;
        }
        assert_eq!(
            bytes,
            BTreeMap::from([
                ("System".into(), 54),
                ("First".into(), 16),
                ("Second".into(), 16)
            ])
        );
        // Discarding unsupported tail ownership must not hide conflicting
        // declarations of the actual function entry.
        manifest["functions"]
            .as_array_mut()
            .unwrap()
            .push(json!({"addr":0x1500,"source":"source/Second.pas:2"}));
        assert!(!infer(&snapshot, &evidence, &manifest, &[])?.1.is_empty());
        Ok(())
    }

    #[test]
    fn interleaved_unit_anchors_do_not_claim_each_others_moved_functions() -> Result<()> {
        let snapshot = json!({"sections":[{"name":".relocated","low":4096,"high":8192}],
            "functions":[{"ea":4608,"end":4624,"size":16},
                         {"ea":4864,"end":4880,"size":16},
                         {"ea":5120,"end":5136,"size":16}],"classes":[]});
        let evidence = json!({"modules":["Script","Globals"]});
        let mut manifest = json!({"functions":[
            {"addr":4608,"source":"source/Script.pas:1"},
            {"addr":4864,"source":"source/Globals.pas:1"},
            {"addr":5120,"source":"source/Script.pas:2"}]});
        let (spans, conflicts, issues) = infer(&snapshot, &evidence, &manifest, &[])?;
        assert!(conflicts.is_empty() && issues.is_empty());
        assert_eq!(
            spans.iter().map(|s| string(s, "unit")).collect::<Vec<_>>(),
            vec!["Script", "Globals", "Script"]
        );
        // Conflicting ownership of the same address remains an error.
        manifest["functions"]
            .as_array_mut()
            .unwrap()
            .push(json!({"addr":4864,"source":"source/Script.pas:3"}));
        assert!(!infer(&snapshot, &evidence, &manifest, &[])?.1.is_empty());
        Ok(())
    }

    #[test]
    fn duplicate_class_names_keep_distinct_unit_owners() -> Result<()> {
        let snapshot = json!({"sections":[{"name":"CODE","low":4096,"high":8192}],
            "classes":[{"name":"TObjectList","vmt":4608},{"name":"TObjectList","vmt":6144}]});
        let evidence = json!({"modules":["Contnrs","aList"],"classes":[
            {"name":"TObjectList","vmt_header_va":4532,"unit":"Contnrs"},
            {"name":"TObjectList","vmt_header_va":6068,"unit":"aList"}]});
        let (spans, conflicts, issues) = infer(&snapshot, &evidence, &json!({}), &[])?;
        assert!(conflicts.is_empty() && issues.is_empty());
        assert_eq!(spans.len(), 2);
        assert_eq!(spans[0]["unit"], "Contnrs");
        assert_eq!(spans[1]["unit"], "aList");
        Ok(())
    }

    #[test]
    fn project_categories_keep_named_component_units_out_of_game_totals() -> Result<()> {
        let snapshot = json!({"sections":[{"name":"CODE","low":4096,"high":8192}],
            "functions":[{"ea":4608,"end":4624,"size":16}],"classes":[]});
        let mut evidence = json!({"modules":["RXCtrls"],"classes":[],
            "anchors":[{"unit":"RXCtrls","functions":["0x1200"]}],
            "unit_categories":{"RXCtrls":"third_party"}});
        let report = report(&snapshot, &evidence, &json!({}), &[])?;
        assert!(array(&report, "issues").is_empty());
        assert_eq!(report["units"][0]["category"], "third_party");
        assert_eq!(report["units"][0]["storage_bucket"], "third_party");
        evidence["unit_categories"]["RXCtrls"] = json!("made_up");
        let (_, _, issues) = infer(&snapshot, &evidence, &json!({}), &[])?;
        assert!(!issues.is_empty());
        Ok(())
    }

    #[test]
    fn external_wrapper_is_not_a_game_unit() -> Result<()> {
        let snapshot = json!({"sections":[{"name":".bind","low":8192,"high":12288}],
            "functions":[{"ea":8192,"end":8208,"size":16,"name":"entry"}]});
        let mut evidence = json!({"modules":["Rangers"],"components":[{
            "name":"ProtectionWrapper","category":"third_party","section":".bind",
            "functions":["0x2000"],"basis":"Reviewed entry and PE section"}]});
        let result = report(&snapshot, &evidence, &json!({}), &[])?;
        assert_eq!(result["categories"]["third_party"]["bytes"], 16);
        assert_eq!(result["categories"]["game_engine"]["bytes"], 0);
        assert_eq!(result["functions"][0]["unit"], "ProtectionWrapper");
        assert_eq!(result["units"][0]["category"], "third_party");
        // A wrong section or stale function entry must fail closed.
        evidence["components"][0]["section"] = json!("CODE");
        assert!(!array(&report(&snapshot, &evidence, &json!({}), &[])?, "issues").is_empty());
        evidence["components"][0]["section"] = json!(".bind");
        evidence["components"][0]["functions"] = json!(["0x2001"]);
        assert!(!array(&report(&snapshot, &evidence, &json!({}), &[])?, "issues").is_empty());
        Ok(())
    }

    #[test]
    fn missing_vmt_entries_mark_inventory_incomplete_without_inventing_sizes() -> Result<()> {
        let mut snapshot = json!({
            "sections":[{"name":"CODE","low":0x1000,"high":0x3000}],
            "functions":[
                {"ea":0x1400,"end":0x1520,"size":0x120,"chunks":[[0x1400,0x1520]]},
                {"ea":0x2400,"end":0x2420,"size":0x20,"chunks":[[0x2400,0x2420]]}],
            "classes":[
                {"name":"TShip","vmt":0x1200,"virtual_methods":[
                    {"address":0x1400,"offset":0},
                    {"address":0x1500,"offset":4},
                    {"address":0x1500,"offset":8,"inherited":true},
                    {"address":0x1600,"offset":12},
                    {"address":0,"offset":16}],"dynamic_methods":[0x1500]},
                {"name":"TLibrary","vmt":0x2200,"runtime_methods":[
                    {"address":0x2500,"offset":-4,"role":"Destroy"}],
                    "dynamic_methods":[0x2600]}]});
        let evidence = json!({"modules":["Space","System"],"classes":[
            {"name":"TShip","vmt_header_va":0x1200-76,"unit":"Space"},
            {"name":"TLibrary","vmt_header_va":0x2200-76,"unit":"System"}]});
        let manifest = json!({"functions":[
            {"addr":0x1400,"source":"source/Space.pas:1","name":"Run","decl":"procedure Run;"},
            {"addr":0x2400,"source":"source/System.pas:1","name":"Work","decl":"procedure Work;"}]});
        let result = report(&snapshot, &evidence, &manifest, &[])?;
        assert!(array(&result, "issues").is_empty());
        assert_eq!(result["inventory_complete"], false);
        let missing = array(&result, "missing_native_methods");
        assert_eq!(
            missing.iter().map(|m| n(m, "address")).collect::<Vec<_>>(),
            vec![0x1500, 0x1600, 0x2500, 0x2600]
        );
        // A method entry inside another indexed body still needs review. A
        // second reference or an inherited slot must not multiply its count.
        assert_eq!(array(&missing[0], "references").len(), 3);
        assert_eq!(
            result["categories"]["game_engine"]["missing_native_methods"],
            2
        );
        assert_eq!(result["categories"]["stdlib"]["missing_native_methods"], 2);
        assert_eq!(
            result["categories"]["game_engine"]["inventory_complete"],
            false
        );
        assert_eq!(n(&result["total"], "total"), 2);
        assert_eq!(n(&result["total"], "bytes"), 0x140);
        assert!(array(&result, "missing_declarations").is_empty());
        let warning = inventory_warning(&result).unwrap();
        assert!(warning.contains("game/engine: 2") && warning.contains("RTL/VCL: 2"));

        // Only a reviewed inventory refresh can supply extents and clear the
        // diagnostic; no speculative entries are inserted by coverage.
        snapshot["functions"][0] = json!({"ea":0x1400,"end":0x1410,"size":0x10});
        for address in [0x1500, 0x1600, 0x2500, 0x2600] {
            snapshot["functions"]
                .as_array_mut()
                .unwrap()
                .push(json!({"ea":address,"end":address+6,"size":6}));
        }
        let complete = report(&snapshot, &evidence, &manifest, &[])?;
        assert_eq!(complete["inventory_complete"], true);
        assert_eq!(
            complete["categories"]["game_engine"]["inventory_complete"],
            true
        );
        assert!(inventory_warning(&complete).is_none());
        Ok(())
    }
}
pub fn n(row: &Value, key: &str) -> u32 {
    row[key].as_u64().unwrap_or(0) as u32
}
fn addr(value: &Value) -> Result<u32> {
    if let Some(a) = value.as_u64() {
        return Ok(a as u32);
    }
    let text = value.as_str().unwrap_or("");
    Ok(u32::from_str_radix(
        text.trim_start_matches("0x").trim_start_matches('$'),
        16,
    )?)
}
#[derive(Clone)]
struct Interval {
    low: u32,
    high: u32,
    labels: BTreeSet<String>,
}
fn merge(mut rows: Vec<Interval>) -> Vec<Interval> {
    rows.sort_by_key(|r| (r.low, r.high));
    let mut out: Vec<Interval> = Vec::new();
    for row in rows {
        if let Some(last) = out.last_mut()
            && row.low <= last.high
        {
            last.high = last.high.max(row.high);
            last.labels.extend(row.labels);
            continue;
        }
        out.push(row);
    }
    out
}
pub fn infer(
    snapshot: &Value,
    evidence: &Value,
    manifest: &Value,
    declarations: &[Decl],
) -> Result<(Vec<Value>, Vec<Value>, Vec<String>)> {
    let section = |ea: u32| {
        array(snapshot, "sections")
            .iter()
            .find(|s| n(s, "low") <= ea && ea < n(s, "high"))
            .map(|s| string(s, "name").to_string())
    };
    let functions = array(snapshot, "functions")
        .iter()
        .map(|f| (n(f, "ea"), f))
        .collect::<BTreeMap<_, _>>();
    let modules = array(evidence, "modules")
        .iter()
        .filter_map(Value::as_str)
        .map(|u| (u.to_lowercase(), u.to_string()))
        .collect::<BTreeMap<_, _>>();
    let classes = array(snapshot, "classes")
        .iter()
        .map(|c| (n(c, "vmt"), c))
        .collect::<BTreeMap<_, _>>();
    let mut points: BTreeMap<(String, String), Vec<u32>> = BTreeMap::new();
    let mut intervals: BTreeMap<String, Vec<Interval>> = BTreeMap::new();
    let mut seeds = BTreeMap::new();
    for row in array(evidence, "classes") {
        let name = string(row, "name");
        let vmt = addr(&row["vmt_header_va"])? + 76;
        let c = classes.get(&vmt);
        ensure!(
            c.is_some_and(|c| string(c, "name") == name),
            "Class evidence no longer matches: {name}"
        );
        seeds.insert(vmt, string(row, "unit").to_string());
    }
    let anchor = |points: &mut BTreeMap<(String, String), Vec<u32>>, ea: u32, unit: &str| {
        let mut chunks = functions
            .get(&ea)
            .into_iter()
            .flat_map(|f| array(f, "chunks"))
            .filter_map(|c| Some((c[0].as_u64()? as u32, c[1].as_u64()? as u32)))
            .collect::<Vec<_>>();
        // Detached IDA tails can belong to runtime handlers, even with only
        // one parent. Only the entry-connected run establishes this unit's
        // ownership; all chunks remain in the inventory and byte accounting.
        let mut end = functions.get(&ea).map_or(ea + 1, |f| n(f, "end"));
        chunks.sort_unstable();
        for (low, high) in chunks {
            if low > end {
                break;
            }
            if low >= ea {
                end = end.max(high);
            }
        }
        for sec in array(snapshot, "sections") {
            let (low, high) = (ea.max(n(sec, "low")), end.min(n(sec, "high")));
            if low < high {
                points
                    .entry((string(sec, "name").into(), unit.into()))
                    .or_default()
                    .extend([low, high - 1]);
            }
        }
    };
    let mut issues = Vec::new();
    let mut unit_categories = BTreeMap::new();
    if let Some(categories) = evidence["unit_categories"].as_object() {
        for (name, value) in categories {
            let category = value.as_str().unwrap_or("");
            if !modules.contains_key(&name.to_lowercase()) || !CATEGORIES.contains(&category) {
                issues.push(format!("Invalid unit category: {name}={value}"));
            } else {
                unit_categories.insert(name.to_lowercase(), category);
            }
        }
    }
    let mut header_units = BTreeMap::new();
    let mut present_units = declarations
        .iter()
        .map(|d| unit(&d.source).to_lowercase())
        .collect::<BTreeSet<_>>();
    present_units.extend(
        array(manifest, "functions")
            .iter()
            .map(|f| unit(string(f, "source")).to_lowercase()),
    );
    for row in array(evidence, "header_units") {
        let name = string(row, "header_unit");
        let native = row["native_unit"].as_str();
        if header_units.contains_key(&name.to_lowercase()) {
            issues.push(format!("{name}: duplicate header unit mapping"));
        }
        if !present_units.contains(&name.to_lowercase()) {
            issues.push(format!(
                "{name}: header unit mapping no longer matches a source unit"
            ));
        }
        if let Some(native) = native
            && !modules.contains_key(&native.to_lowercase())
        {
            issues.push(format!("{name}: mapped native unit {native} is not linked"));
        }
        header_units.insert(
            name.to_lowercase(),
            native.and_then(|n| modules.get(&n.to_lowercase())).cloned(),
        );
    }
    let header_unit = |source: &str, issues: &mut Vec<String>| {
        let name = unit(source).to_lowercase();
        if let Some(mapped) = header_units.get(&name) {
            return mapped.clone();
        }
        if !modules.contains_key(&name) {
            issues.push(format!("{source}: {} is not a linked unit", unit(source)));
        }
        modules.get(&name).cloned()
    };
    for t in array(evidence, "types") {
        anchor(&mut points, addr(&t["typeinfo_va"])?, string(t, "unit"));
    }
    for row in array(evidence, "anchors") {
        if !array(evidence, "modules").contains(&row["unit"]) {
            issues.push(format!("Invalid reviewed anchor: {row}"));
            continue;
        }
        for address in array(row, "functions") {
            let ea = addr(address)?;
            if !functions.contains_key(&ea) {
                issues.push(format!(
                    "Reviewed routine anchor is not a function entry: {}",
                    address.as_str().unwrap_or("")
                ));
            } else {
                anchor(&mut points, ea, string(row, "unit"));
            }
        }
    }
    // Post-link wrappers are not Delphi PACKAGEINFO units. Keep their reviewed
    // ownership separate from the module list and the game-code denominator.
    let mut components = BTreeMap::new();
    for row in array(evidence, "components") {
        let name = string(row, "name");
        let category = string(row, "category");
        if name.is_empty()
            || modules.contains_key(&name.to_lowercase())
            || components.insert(name, category).is_some()
            || category != "third_party"
            || string(row, "section").is_empty()
            || array(row, "functions").is_empty()
            || string(row, "basis").is_empty()
        {
            issues.push(format!("Invalid external component ownership: {row}"));
            continue;
        }
        for address in array(row, "functions") {
            let ea = addr(address)?;
            if functions.contains_key(&ea) && section(ea).as_deref() == row["section"].as_str() {
                anchor(&mut points, ea, name);
            } else {
                issues.push(format!("Invalid {name} function or section: {address}"));
            }
        }
    }
    for row in array(&evidence["startup"], "entries") {
        if !array(evidence, "modules").contains(&row["unit"]) {
            issues.push(format!("Invalid startup ownership: {row}"));
            continue;
        }
        for key in ["init", "fini"] {
            let ea = addr(&row[key])?;
            if ea != 0 {
                anchor(&mut points, ea, string(row, "unit"));
            }
        }
    }
    let mut excluded = BTreeMap::new();
    for row in array(evidence, "header_ownership_exclusions") {
        let ea = addr(&row["address"])?;
        if excluded.insert(ea, row).is_some() {
            issues.push(format!("{ea:#x}: duplicate header ownership exclusion"));
        }
    }
    let present = array(manifest, "functions")
        .iter()
        .map(|f| (n(f, "addr"), f))
        .collect::<BTreeMap<_, _>>();
    for (&ea, row) in &excluded {
        if present.get(&ea).is_none_or(|f| {
            !unit(string(f, "source")).eq_ignore_ascii_case(string(row, "header_unit"))
        }) {
            issues.push(format!(
                "{ea:#x}: ownership exclusion no longer matches its declared header"
            ));
        }
    }
    for d in declarations {
        if d.kind != crate::pascal::model::DeclKind::Class || d.data.opaque {
            continue;
        }
        let Some(owner) = header_unit(&d.source, &mut issues) else {
            continue;
        };
        let named = classes
            .iter()
            .filter(|(_, c)| string(c, "name") == d.name)
            .map(|(v, _)| *v)
            .collect::<Vec<_>>();
        let selected = if named.len() == 1 {
            named.first().copied()
        } else {
            let owned = named
                .into_iter()
                .filter(|v| seeds.get(v) == Some(&owner))
                .collect::<Vec<_>>();
            if owned.len() == 1 {
                owned.first().copied()
            } else {
                None
            }
        };
        let Some(vmt) = selected else { continue };
        if let Some(old) = seeds.get(&vmt).filter(|s| **s != owner) {
            issues.push(format!(
                "{}: {} is in {owner}, evidence says {old}",
                d.source, d.name
            ));
        }
        seeds.insert(vmt, owner);
    }
    for f in array(manifest, "functions") {
        let ea = n(f, "addr");
        if excluded.contains_key(&ea) || functions.get(&ea).is_some_and(|f| yes(f, "import_thunk"))
        {
            continue;
        }
        if let Some(owner) = header_unit(string(f, "source"), &mut issues) {
            anchor(&mut points, ea, &owner);
        }
    }
    let mut targets: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for c in classes.values() {
        let vmt = n(c, "vmt");
        for target in array(c, "runtime_methods")
            .iter()
            .chain(array(c, "virtual_methods"))
            .filter(|s| !yes(s, "inherited"))
            .map(|s| n(s, "address"))
            .chain(
                array(c, "dynamic_methods")
                    .iter()
                    .filter_map(Value::as_u64)
                    .map(|a| a as u32),
            )
        {
            targets.entry(target).or_default().insert(vmt);
        }
    }
    let mut own_points: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (target, owners) in targets {
        if owners.len() == 1 {
            own_points
                .entry(*owners.first().unwrap())
                .or_default()
                .extend([
                    target,
                    functions.get(&target).map_or(target + 1, |f| n(f, "end")) - 1,
                ]);
        }
    }
    for (vmt, c) in &classes {
        let name = string(c, "name");
        let mut by_section: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        let mut metadata = vec![n(c, "vmt") - 76];
        if let Some(a) = c["header"]["ClassName"].as_u64().filter(|a| *a != 0) {
            metadata.push(a as u32 + name.len() as u32);
        }
        metadata.extend(own_points.get(vmt).into_iter().flatten());
        for ea in metadata {
            if let Some(sec) = section(ea) {
                by_section.entry(sec).or_default().push(ea);
            }
        }
        for (sec, addresses) in by_section {
            let low = *addresses.iter().min().unwrap();
            let high = *addresses.iter().max().unwrap();
            intervals.entry(sec.clone()).or_default().push(Interval {
                low,
                high,
                labels: BTreeSet::new(),
            });
            if let Some(owner) = seeds.get(vmt) {
                points
                    .entry((sec, owner.clone()))
                    .or_default()
                    .extend(addresses);
            }
        }
    }
    // A protector or linker can interleave relocated functions from several
    // units in one section. Join consecutive anchors only while ownership is
    // unchanged; a unit's first/last address does not prove it owns intervening
    // anchors belonging to another unit. Class metadata spans remain separate
    // structural evidence and can still expose genuine ownership conflicts.
    let mut ordered: BTreeMap<String, BTreeMap<u32, BTreeSet<String>>> = BTreeMap::new();
    for ((sec, owner), addresses) in points {
        for address in addresses {
            ordered
                .entry(sec.clone())
                .or_default()
                .entry(address)
                .or_default()
                .insert(owner.clone());
        }
    }
    for (sec, addresses) in ordered {
        let mut runs: Vec<Interval> = Vec::new();
        for (address, labels) in addresses {
            if let Some(last) = runs.last_mut().filter(|row| row.labels == labels) {
                last.high = address;
            } else {
                runs.push(Interval {
                    low: address,
                    high: address,
                    labels,
                });
            }
        }
        intervals.entry(sec).or_default().extend(runs);
    }
    let (mut spans, mut conflicts) = (Vec::new(), Vec::new());
    for (sec, rows) in intervals {
        for row in merge(rows) {
            if row.labels.len() > 1 {
                conflicts
                    .push(json!({"section":sec,"low":row.low,"high":row.high,"units":row.labels}));
            } else if let Some(owner) = row.labels.first() {
                let mut span = json!({"section":sec,"low":row.low,"high":row.high,"unit":owner});
                if let Some(category) = components.get(owner.as_str()) {
                    span["category"] = json!(category);
                } else if let Some(category) = unit_categories.get(&owner.to_lowercase()) {
                    span["category"] = json!(category);
                    span["storage_bucket"] = json!(category);
                }
                spans.push(span);
            }
        }
    }
    spans.sort_by_key(|s| n(s, "low"));
    issues.sort();
    issues.dedup();
    Ok((spans, conflicts, issues))
}
pub fn summarize(rows: &[&Value]) -> Value {
    let total = rows.len();
    let declared = rows
        .iter()
        .filter(|r| ["declared", "name_only"].contains(&string(r, "status")))
        .count();
    let size: u64 = rows.iter().map(|r| n(r, "size") as u64).sum();
    let declared_size: u64 = rows
        .iter()
        .filter(|r| ["declared", "name_only"].contains(&string(r, "status")))
        .map(|r| n(r, "size") as u64)
        .sum();
    let count = |status| {
        rows.iter()
            .filter(|r| string(r, "status") == status)
            .count()
    };
    json!({"total":total,"declared":declared,"remaining":total-declared,"unnamed":count("unnamed"),"named_only":count("db_named"),"header_name_only":count("name_only"),"bytes":size,"declared_bytes":declared_size,"percent":if total>0{(1000.*declared as f64/total as f64).round()/10.}else{0.},"byte_percent":if size>0{(1000.*declared_size as f64/size as f64).round()/10.}else{0.}})
}
fn add(base: &Value, fields: Value) -> Value {
    let mut out = base.clone();
    out.as_object_mut()
        .unwrap()
        .extend(fields.as_object().unwrap().clone());
    out
}
pub fn boundary_limits(spans: &[Value], sections: &[Value]) -> Vec<Value> {
    let mut out = Vec::new();
    for section in sections {
        let rows = spans
            .iter()
            .filter(|s| s["section"] == section["name"])
            .collect::<Vec<_>>();
        for (i, row) in rows.iter().enumerate() {
            out.push(json!({"unit":row["unit"],"section":row["section"],"start_min":if i>0{n(rows[i-1],"high")+1}else{n(section,"low")},"start_max":row["low"],"end_min":n(row,"high")+1,"end_max":rows.get(i+1).map_or(n(section,"high"),|r|n(r,"low"))}));
        }
    }
    out
}
pub fn report(
    snapshot: &Value,
    evidence: &Value,
    manifest: &Value,
    declarations: &[Decl],
) -> Result<Value> {
    let (spans, conflicts, issues) = infer(snapshot, evidence, manifest, declarations)?;
    if !conflicts.is_empty() || !issues.is_empty() {
        return Ok(json!({"conflicts":conflicts,"issues":issues}));
    }
    let header = array(manifest, "functions")
        .iter()
        .map(|f| (n(f, "addr"), f))
        .collect::<BTreeMap<_, _>>();
    let default = regex::Regex::new(r"(?i)^(?:sub|loc|locret|nullsub|unknown_libname|unk|off|j)_")?;
    let mut rows = Vec::new();
    let mut mismatches = Vec::new();
    for f in array(snapshot, "functions") {
        let ea = n(f, "ea");
        let status = if let Some(d) = header.get(&ea) {
            if f["name"] != d["name"] {
                mismatches.push(format!(
                    "{ea:#x}: {} != {}",
                    string(f, "name"),
                    string(d, "name")
                ));
            }
            if !string(d, "decl").is_empty() {
                "declared"
            } else {
                "name_only"
            }
        } else if yes(f, "user_name")
            && !string(f, "name").is_empty()
            && !default.is_match(string(f, "name"))
        {
            "db_named"
        } else {
            "unnamed"
        };
        let span = spans
            .get(spans.partition_point(|s| n(s, "low") <= ea).wrapping_sub(1))
            .filter(|s| ea <= n(s, "high"));
        let category = if yes(f, "import_thunk") {
            "imports"
        } else {
            span.map_or("unresolved", span_category)
        };
        rows.push(add(
            f,
            json!({"status":status,"unit":span.map(|s|&s["unit"]),"category":category}),
        ));
    }
    let present = rows.iter().map(|r| n(r, "ea")).collect::<BTreeSet<_>>();
    let missing_methods = missing_native_methods(snapshot, &spans, &present);
    let missing = array(manifest, "functions")
        .iter()
        .filter(|f| !present.contains(&n(f, "addr")))
        .map(|f| f["name"].clone())
        .collect::<Vec<_>>();
    let categories = CATEGORIES
        .into_iter()
        .map(|c| {
            (
                c.to_string(),
                add(&summarize(
                    &rows
                        .iter()
                        .filter(|r| string(r, "category") == c)
                        .collect::<Vec<_>>(),
                ), json!({
                    "inventory_complete": !missing_methods.iter().any(|m| string(m, "category") == c),
                    "missing_native_methods": missing_methods.iter().filter(|m| string(m, "category") == c).count()
                })),
            )
        })
        .collect::<serde_json::Map<_, _>>();
    let mut ordered: Vec<_> = rows.iter().collect();
    ordered.sort_unstable_by_key(|row| n(row, "ea"));
    let within = |low: u32, end: u64| {
        let first = ordered.partition_point(|row| n(row, "ea") < low);
        let last = ordered.partition_point(|row| u64::from(n(row, "ea")) < end);
        ordered.get(first..last).unwrap_or_default().iter().copied()
    };
    let units = spans
        .iter()
        .map(|s| {
            let selected = within(n(s, "low"), u64::from(n(s, "high")) + 1)
                .filter(|r| !yes(r, "import_thunk"))
                .collect::<Vec<_>>();
            add(
                &add(s, json!({"category":span_category(s)})),
                summarize(&selected),
            )
        })
        .collect::<Vec<_>>();
    let mut gaps = Vec::new();
    for section in array(snapshot, "sections") {
        let mut cursor = n(section, "low");
        let mut previous = Value::Null;
        let sentinel = json!({"low":section["high"],"high":section["high"],"unit":null});
        for s in spans
            .iter()
            .filter(|s| s["section"] == section["name"])
            .chain(std::iter::once(&sentinel))
        {
            let selected = within(cursor, u64::from(n(s, "low")))
                .filter(|r| string(r, "category") == "unresolved")
                .collect::<Vec<_>>();
            if !selected.is_empty() {
                gaps.push(add(&json!({"low":cursor,"high":n(s,"low")-1,"before":previous,"after":s["unit"],"section":section["name"]}),summarize(&selected)));
            }
            cursor = n(s, "high") + 1;
            previous = s["unit"].clone();
        }
    }
    Ok(
        json!({"database":snapshot.get("database").cloned().unwrap_or(Value::Null),"sha256":snapshot["sha256"],"total":summarize(&rows.iter().collect::<Vec<_>>()),"categories":categories,"units":units,"gaps":gaps,"boundary_limits":boundary_limits(&spans,array(snapshot,"sections")),"library_flags":rows.iter().filter(|r|yes(r,"library")).count(),"header_ownership_exclusions":evidence.get("header_ownership_exclusions").cloned().unwrap_or(json!([])),"header_units":evidence.get("header_units").cloned().unwrap_or(json!([])),"name_mismatches":mismatches,"missing_declarations":missing,"inventory_complete":missing_methods.is_empty(),"missing_native_methods":missing_methods,"functions":rows,"conflicts":[],"issues":[]}),
    )
}

/// A VMT proves a callable entry, but does not establish its extent. Keep these
/// omissions separate from indexed function/byte totals until IDA is reviewed.
fn missing_native_methods(
    snapshot: &Value,
    spans: &[Value],
    present: &BTreeSet<u32>,
) -> Vec<Value> {
    let mut targets: BTreeMap<u32, Vec<Value>> = BTreeMap::new();
    for class in array(snapshot, "classes") {
        for kind in ["runtime_methods", "virtual_methods", "dynamic_methods"] {
            for method in array(class, kind) {
                let target = method
                    .as_u64()
                    .map_or_else(|| n(method, "address"), |a| a as u32);
                if target == 0 || present.contains(&target) {
                    continue;
                }
                targets.entry(target).or_default().push(json!({
                    "class":class["name"], "vmt":class["vmt"], "kind":kind,
                    "offset":method.get("offset"), "role":method.get("role"),
                    "inherited":yes(method,"inherited")
                }));
            }
        }
    }
    targets
        .into_iter()
        .map(|(address, references)| {
            let span = spans
                .get(
                    spans
                        .partition_point(|s| n(s, "low") <= address)
                        .wrapping_sub(1),
                )
                .filter(|s| address <= n(s, "high"));
            json!({"address":address, "unit":span.map(|s| &s["unit"]),
            "category":span.map_or("unresolved",span_category), "references":references})
        })
        .collect()
}

pub fn inventory_warning(report: &Value) -> Option<String> {
    let missing = array(report, "missing_native_methods");
    if missing.is_empty() {
        return None;
    }
    let groups = [
        ("game_engine", "game/engine"),
        ("stdlib", "RTL/VCL"),
        ("third_party", "third-party"),
        ("imports", "imports"),
        ("unresolved", "unattributed"),
    ]
    .into_iter()
    .filter_map(|(category, label)| {
        let count = missing
            .iter()
            .filter(|m| string(m, "category") == category)
            .count();
        (count > 0).then(|| format!("{label}: {count}"))
    })
    .collect::<Vec<_>>()
    .join(", ");
    Some(format!(
        "Native inventory incomplete: {} callable VMT targets lack indexed function entries ({groups}). Their sizes are unknown and excluded from the totals; review coverage's missing_native_methods before claiming complete native coverage.",
        missing.len()
    ))
}
