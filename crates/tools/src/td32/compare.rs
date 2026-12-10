//! Semantic comparison of FB09 procedures, independently of raw byte equality.
//! Type indices and symbol-stream offsets are local to each debug image.
use super::{DebugInfo, numeric, u16_at, u32_at};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

#[derive(Clone, Debug, Serialize)]
pub struct Difference {
    pub field: String,
    pub original: Value,
    pub rebuilt: Value,
}
#[derive(Clone, Debug, Serialize)]
pub struct Uncertainty {
    pub field: String,
    pub side: String,
    pub reason: String,
}
#[derive(Debug, Serialize)]
pub struct ProcedureComparison {
    pub original_name: Option<String>,
    pub rebuilt_name: Option<String>,
    pub original_address: Option<u32>,
    pub rebuilt_address: Option<u32>,
    pub status: &'static str,
    pub symbol_bytes_equal: Option<bool>,
    pub signature_status: &'static str,
    pub named_frame_layout_status: &'static str,
    pub original_named_frame_local_count: Option<usize>,
    pub rebuilt_named_frame_local_count: Option<usize>,
    pub differences: Vec<Difference>,
    pub unproven_differences: Vec<Difference>,
    pub uncertainties: Vec<Uncertainty>,
}
#[derive(Debug, Serialize)]
pub struct EvidenceCounts {
    pub exact: usize,
    pub mismatches: usize,
    pub unproven: usize,
}
#[derive(Debug, Serialize)]
pub struct Comparison {
    pub original: String,
    pub rebuilt: String,
    pub selector: String,
    pub executable_bytes_equal: bool,
    pub td32_bytes_equal: bool,
    pub exact: usize,
    pub mismatches: usize,
    pub unproven: usize,
    pub procedures: Vec<ProcedureComparison>,
    pub signatures: EvidenceCounts,
    pub named_frame_layouts: EvidenceCounts,
    pub type_policy: &'static str,
}

#[derive(Clone)]
struct SemanticProcedure {
    name: String,
    module: String,
    address: u32,
    parent: Option<usize>,
    value: Value,
    uncertainties: Vec<(String, String)>,
    raw: Vec<u8>,
}
fn identifier(name: &str) -> String {
    name.trim_start_matches('@')
        .replace('@', ".")
        .to_ascii_lowercase()
}
fn terminal(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// Nominal class identity includes its owning typedef, kind and storage size.
/// Value records additionally compare their ordered fields; recursively referenced
/// classes do not expand an entire game's method/field graph into every local.
struct Types<'a> {
    debug: &'a DebugInfo,
    owners: BTreeMap<u32, BTreeSet<String>>,
    cache: BTreeMap<u32, (Value, Vec<String>)>,
}
impl<'a> Types<'a> {
    fn new(debug: &'a DebugInfo) -> Result<Self> {
        let mut owners: BTreeMap<u32, BTreeSet<String>> = BTreeMap::new();
        for (_, symbols) in &debug.raw_symbols {
            for (_, record) in records(symbols)? {
                if u16_at(record, 2)? == 4 {
                    let typ = u32_at(record, 4)?;
                    let name = identifier(debug.name(u32_at(record, 10)?)?);
                    owners.entry(typ).or_default().insert(name.clone());
                    if typ >= 0x1000
                        && let Ok(r) = debug.record(typ)
                        && u16_at(r, 2)? == 2
                    {
                        let target = u32_at(r, 6)?;
                        if target >= 0x1000
                            && let Ok(target_record) = debug.record(target)
                            && matches!(u16_at(target_record, 2)?, 4..=6)
                        {
                            owners.entry(target).or_default().insert(name);
                        }
                    }
                }
            }
        }
        Ok(Self {
            debug,
            owners,
            cache: BTreeMap::new(),
        })
    }
    fn named(&self, typ: u32, name_index: u32, uncertain: &mut Vec<String>) -> Result<String> {
        let raw = identifier(self.debug.name(name_index)?);
        let matching: Vec<_> = self
            .owners
            .get(&typ)
            .into_iter()
            .flatten()
            .filter(|n| terminal(n) == terminal(&raw))
            .collect();
        // A unique matching typedef identifies a program-qualified root type's
        // actual declaring unit. Never erase an arbitrary unit qualification.
        let root = raw.split('.').next().unwrap_or_default();
        if matching.len() == 1 && (!raw.contains('.') || self.debug.program_modules.contains(root))
        {
            return Ok(matching[0].clone());
        }
        if matching.len() > 1 {
            uncertain.push(format!("Ambiguous typedef owner for {raw}: {matching:?}"));
        }
        Ok(raw)
    }
    fn get(&mut self, index: u32) -> (Value, Vec<String>) {
        if let Some(v) = self.cache.get(&index) {
            return v.clone();
        }
        let mut active = BTreeSet::new();
        let mut uncertain = vec![];
        let value = match self.decode(index, &mut active, &mut uncertain) {
            Ok(v) => v,
            Err(e) => {
                uncertain.push(format!("type {index:#x}: {e:#}"));
                json!({"unresolved_type":true})
            }
        };
        uncertain.sort();
        uncertain.dedup();
        let result = (value, uncertain);
        self.cache.insert(index, result.clone());
        result
    }
    fn decode(
        &self,
        index: u32,
        active: &mut BTreeSet<u32>,
        uncertain: &mut Vec<String>,
    ) -> Result<Value> {
        if index < 0x1000 {
            if matches!(index, 0 | 3 | 0x10..=0x12 | 0x20..=0x22 | 0x30..=0x32 | 0x40..=0x42 | 0x61 | 0x68..=0x77)
            {
                return Ok(json!({"primitive":index}));
            }
            uncertain.push(format!("uninterpreted primitive {index:#x}"));
            return Ok(json!({"unknown_primitive":index}));
        }
        let r = self.debug.record(index)?;
        let leaf = u16_at(r, 2)?;
        if !active.insert(index) {
            uncertain.push(format!(
                "recursive anonymous/value type {index:#x} requires further interpretation"
            ));
            return Ok(json!({"recursive_type":leaf}));
        }
        ensure!(active.len() < 48, "Type graph exceeds comparison depth");
        macro_rules! child {
            ($i:expr) => {
                self.decode($i, active, uncertain)
            };
        }
        let result = match leaf {
            2 => {
                ensure!(r.len() == 12, "Unsupported pointer record extension");
                // D5 writer $459CCC never initializes pointer bytes +10..12.
                // Preserve them only through the independent raw-byte checks.
                json!({"kind":"pointer", "attributes":u16_at(r,4)?,
                    "target":child!(u32_at(r,6)?)?})
            }
            4 => {
                let name = self.named(index, u32_at(r, 24)?, uncertain)?;
                if name.is_empty() {
                    uncertain.push("Class has no established nominal identity".into());
                }
                json!({"kind":"class", "name":name,
                    "size":numeric(r,28)?.0, "properties":u16_at(r,10)?})
            }
            5 | 6 => json!({"kind":if leaf==5 {"record"} else {"union"},
                "name":self.named(index,u32_at(r,24)?,uncertain)?, "size":numeric(r,28)?.0,
                "properties":u16_at(r,10)?, "fields":child!(u32_at(r,6)?)?}),
            7 => json!({"kind":"enum", "name":self.named(index,u32_at(r,18)?,uncertain)?,
                "count":u16_at(r,4)?, "underlying":child!(u32_at(r,6)?)?,
                "properties":u32_at(r,14)?, "members":child!(u32_at(r,10)?)?}),
            8 | 0x34 => {
                ensure!(r.len() == 16, "Unsupported procedure type extension");
                json!({"kind":if leaf==8 {"procedure"} else {"method_pointer"},
                    "result":child!(u32_at(r,4)?)?, "calling_convention":r[8],
                    "argument_count":u16_at(r,10)?,
                    "arguments":child!(u32_at(r,12)?)?})
            }
            9 => {
                ensure!(r.len() == 28, "Unsupported method type extension");
                json!({"kind":"method", "result":child!(u32_at(r,4)?)?,
                    "class":child!(u32_at(r,8)?)?, "self_type":child!(u32_at(r,12)?)?,
                    "calling_convention":r[16],
                    "argument_count":u16_at(r,18)?, "arguments":child!(u32_at(r,20)?)?,
                    "self_adjustment":u32_at(r,24)? as i32})
            }
            0xa => json!({"kind":"vtable_shape", "count":u16_at(r,4)?, "descriptors":hex(&r[6..])}),
            0x30 => {
                ensure!(r.len() == 16, "Unsupported set type extension");
                json!({"kind":"set", "element":child!(u32_at(r,4)?)?,
                    "name":self.named(index,u32_at(r,8)?,uncertain)?, "storage":hex(&r[12..])})
            }
            0x31 => {
                let (lo, nlo) = numeric(r, 12)?;
                let (hi, nhi) = numeric(r, 12 + nlo)?;
                ensure!(r.len() == 14 + nlo + nhi, "Unsupported subrange extension");
                json!({"kind":"subrange", "base":child!(u32_at(r,4)?)?,
                    "name":self.named(index,u32_at(r,8)?,uncertain)?, "low":lo,"high":hi,
                    "size":u16_at(r,12+nlo+nhi)?})
            }
            0x32 | 0x33 => {
                ensure!(r.len() == 20, "Unsupported array/string extension");
                json!({"kind":if leaf==0x32 {"array"} else {"short_string"},
                    "element":child!(u32_at(r,4)?)?, "index":child!(u32_at(r,8)?)?,
                    "name":self.named(index,u32_at(r,12)?,uncertain)?, "storage":hex(&r[16..])})
            }
            0x36 | 0x37 | 0x39 => {
                ensure!(r.len() == 8, "Unsupported managed type extension");
                json!({"kind":match leaf {0x36=>"ansi_string",0x37=>"variant",_=>"wide_string"},
                    "name":self.named(index,u32_at(r,4)?,uncertain)?})
            }
            0x201 => {
                let count = usize::from(u16_at(r, 4)?);
                ensure!(r.len() == 6 + count * 4, "Invalid argument list length");
                let args = (0..count)
                    .map(|i| child!(u32_at(r, 6 + i * 4)?))
                    .collect::<Result<Vec<_>>>()?;
                json!({"kind":"arguments", "types":args})
            }
            0x204 => self.fields(r, active, uncertain)?,
            _ => {
                uncertain.push(format!(
                    "uninterpreted type {index:#x}, leaf {leaf:#x}, raw {}",
                    hex(r)
                ));
                json!({"unknown_leaf":leaf})
            }
        };
        active.remove(&index);
        Ok(result)
    }
    fn fields(
        &self,
        r: &[u8],
        active: &mut BTreeSet<u32>,
        uncertain: &mut Vec<String>,
    ) -> Result<Value> {
        let mut p = 4;
        let mut fields = vec![];
        while p < r.len() {
            if r[p] >= 0xf0 {
                let n = usize::from(r[p] & 15);
                ensure!(n > 0 && p + n <= r.len(), "Invalid field padding");
                p += n;
                continue;
            }
            let leaf = u16_at(r, p)?;
            match leaf {
                0x403 => {
                    let (value, n) = numeric(r, p + 12)?;
                    fields.push(json!({"kind":"enumerator", "attributes":u16_at(r,p+2)?,
                        "name":identifier(self.debug.name(u32_at(r,p+4)?)?),"metadata":u32_at(r,p+8)?,"value":value}));
                    p += 12 + n;
                }
                0x406 => {
                    let (offset, n) = numeric(r, p + 16)?;
                    fields.push(json!({"kind":"field", "attributes":u16_at(r,p+6)?,
                        "name":identifier(self.debug.name(u32_at(r,p+8)?)?),
                        "metadata":u32_at(r,p+12)?,"offset":offset,
                        "type":self.decode(u32_at(r,p+2)?,active,uncertain)?}));
                    p += 16 + n;
                }
                0x400 => {
                    let (offset, n) = numeric(r, p + 8)?;
                    fields.push(
                        json!({"kind":"base", "attributes":u16_at(r,p+6)?,"offset":offset,
                        "type":self.decode(u32_at(r,p+2)?,active,uncertain)?}),
                    );
                    p += 8 + n;
                }
                0x40a => {
                    fields.push(json!({"kind":"vtable", "type":self.decode(u32_at(r,p+2)?,active,uncertain)?, "attributes":u16_at(r,p+6)?}));
                    p += 8;
                }
                _ => {
                    uncertain.push(format!(
                        "uninterpreted field leaf {leaf:#x} at field-list offset {p:#x}, raw {}",
                        hex(&r[p..])
                    ));
                    fields.push(json!({"unknown_field_leaf":leaf}));
                    break;
                }
            }
        }
        Ok(json!({"kind":"fields", "members":fields}))
    }
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
fn records(symbols: &[u8]) -> Result<Vec<(usize, &[u8])>> {
    let mut p = 4;
    let mut rows = vec![];
    while p < symbols.len() {
        let n = usize::from(u16_at(symbols, p)?) + 2;
        ensure!(n >= 4, "Invalid symbol record length");
        let r = symbols.get(p..p + n).context("Truncated symbol stream")?;
        rows.push((p, r));
        p += n;
    }
    Ok(rows)
}
fn typed(
    types: &mut Types<'_>,
    index: u32,
    path: &str,
    uncertain: &mut Vec<(String, String)>,
) -> Value {
    let (v, issues) = types.get(index);
    uncertain.extend(issues.into_iter().map(|i| (path.into(), i)));
    v
}
fn procedures(debug: &DebugInfo) -> Result<Vec<SemanticProcedure>> {
    let mut types = Types::new(debug)?;
    let mut result: Vec<SemanticProcedure> = vec![];
    for (module, symbols) in &debug.raw_symbols {
        let mut by_offset = BTreeMap::new();
        let mut ranges = vec![];
        let rows = records(symbols)?;
        for (offset, r) in &rows {
            let kind = u16_at(r, 2)?;
            if !matches!(kind, 0x204 | 0x205) {
                continue;
            }
            let typ = u32_at(r, 36)?;
            let mut issues = vec![];
            let segment = usize::from(u16_at(r, 32)?)
                .checked_sub(1)
                .context("Invalid procedure segment")?;
            let address = debug
                .segment_bases
                .get(segment)
                .context("Unknown procedure segment")?
                .checked_add(u32_at(r, 28)?)
                .context("Procedure address overflow")?;
            let name = debug.qualified_name(u32_at(r, 40)?)?;
            let signature = typed(&mut types, typ, "signature", &mut issues);
            let index = result.len();
            by_offset.insert(*offset, index);
            ranges.push((
                *offset,
                u32_at(r, 8)? as usize,
                index,
                u32_at(r, 4)? as usize,
            ));
            result.push(SemanticProcedure { name:name.clone(),module:module.clone(),address,parent:None,
                value:json!({"name":identifier(&name),"module":identifier(module),"address":address,
                    "size":u32_at(r,16)?,"visibility":kind,"flags":u16_at(r,34)?,
                    "debug_start":u32_at(r,20)?,"debug_end":u32_at(r,24)?,
                    "signature":signature,"symbols":[]}),
                uncertainties:issues,raw:vec![] });
        }
        for (start, end, index, parent) in &ranges {
            if *parent != 0 {
                result[*index].parent = by_offset.get(parent).copied();
                if result[*index].parent.is_none() {
                    result[*index].uncertainties.push((
                        "parent_scope".into(),
                        format!("Unresolved parent symbol offset {parent:#x}"),
                    ));
                }
            }
            ensure!(
                *end > *start
                    && rows
                        .iter()
                        .any(|(offset, r)| offset == end && u16_at(r, 2).ok() == Some(6)),
                "Procedure end does not reference an END symbol"
            );
            let raw = symbols
                .get(*start..end + 4)
                .context("Invalid procedure scope extent")?;
            result[*index].raw = raw.to_vec();
        }
        for (offset, r) in rows {
            let kind = u16_at(r, 2)?;
            if matches!(kind, 0x204 | 0x205 | 6) {
                continue;
            }
            // Innermost lexical procedure owns the record; enclosing procedures
            // retain their nested procedure relationships separately.
            let Some((_, _, index, _)) = ranges
                .iter()
                .filter(|(s, e, _, _)| *s < offset && offset < *e)
                .max_by_key(|(s, _, _, _)| s)
            else {
                continue;
            };
            let scope_parent = if kind == 0x208 {
                by_offset
                    .get(&(u32_at(r, 4)? as usize))
                    .map(|i| identifier(&result[*i].name))
            } else {
                None
            };
            let proc = &mut result[*index];
            let ordinal = proc.value["symbols"].as_array().unwrap().len();
            let path = format!("symbols[{ordinal}]");
            if kind == 0x208 && scope_parent.is_none() {
                proc.uncertainties.push((
                    format!("{path}.parent_procedure"),
                    format!("Unresolved with parent symbol offset {:#x}", u32_at(r, 4)?),
                ));
            }
            let value = match kind {
                0x200 => json!({"kind":"frame_local","name":identifier(debug.name(u32_at(r,12)?)?),
                    "offset":u32_at(r,4)? as i32,"flags":u32_at(r,16)?,
                    "type":typed(&mut types,u32_at(r,8)?,&format!("{path}.type"),&mut proc.uncertainties)}),
                2 => json!({"kind":"register","name":identifier(debug.name(u32_at(r,10)?)?),
                    "register":u16_at(r,8)?,"flags":u32_at(r,14)?,
                    "type":typed(&mut types,u32_at(r,4)?,&format!("{path}.type"),&mut proc.uncertainties)}),
                0x208 => {
                    json!({"kind":"with","parent_procedure":scope_parent,"start":u32_at(r,12)?,"length":u32_at(r,8)?,
                    "segment":u32_at(r,16)?,"name":identifier(debug.name(u32_at(r,24)?)?),"flags":u32_at(r,28)?,
                    "type":typed(&mut types,u32_at(r,20)?,&format!("{path}.type"),&mut proc.uncertainties)})
                }
                0x230 => {
                    proc.uncertainties.push((
                        path,
                        format!(
                            "Optimized-variable payload has no proven location interpretation: {}",
                            hex(&r[4..])
                        ),
                    ));
                    json!({"kind":"optimized_variable","payload":hex(&r[4..])})
                }
                4 => json!({"kind":"typedef","name":identifier(debug.name(u32_at(r,10)?)?),
                    "attributes":u16_at(r,8)?,"type":typed(&mut types,u32_at(r,4)?,&format!("{path}.type"),&mut proc.uncertainties),"flags":u32_at(r,14)?}),
                _ => {
                    proc.uncertainties.push((
                        path,
                        format!("Uninterpreted procedure symbol {kind:#x}, raw {}", hex(r)),
                    ));
                    json!({"unknown_symbol":kind})
                }
            };
            proc.value["symbols"].as_array_mut().unwrap().push(value);
        }
    }
    for i in 0..result.len() {
        let mut chain = vec![];
        let mut p = result[i].parent;
        let mut seen = BTreeSet::new();
        while let Some(n) = p {
            if !seen.insert(n) {
                result[i].uncertainties.push((
                    "parent_scope".into(),
                    "Recursive procedure parent chain".into(),
                ));
                break;
            }
            chain.push(identifier(&result[n].name));
            p = result[n].parent;
        }
        chain.reverse();
        result[i].value["parent_scope"] = json!(chain);
    }
    // Embed nested procedure metadata in its enclosing scope too, so selecting
    // only an outer routine still detects a missing or changed nested helper.
    let mut by_depth: Vec<_> = (0..result.len()).collect();
    by_depth.sort_by_key(|i| {
        std::cmp::Reverse(result[*i].value["parent_scope"].as_array().unwrap().len())
    });
    for i in by_depth {
        let children: Vec<_> = (0..result.len())
            .filter(|j| result[*j].parent == Some(i))
            .collect();
        result[i].value["nested_procedures"] = json!(
            children
                .iter()
                .map(|j| result[*j].value.clone())
                .collect::<Vec<_>>()
        );
        for (ordinal, j) in children.into_iter().enumerate() {
            let issues = result[j].uncertainties.clone();
            result[i].uncertainties.extend(
                issues.into_iter().map(|(field, reason)| {
                    (format!("nested_procedures[{ordinal}].{field}"), reason)
                }),
            );
        }
    }
    Ok(result)
}

fn diff(a: &Value, b: &Value, path: &str, result: &mut Vec<Difference>) {
    if a == b {
        return;
    }
    match (a, b) {
        (Value::Object(a), Value::Object(b)) => {
            let keys: BTreeSet<_> = a.keys().chain(b.keys()).collect();
            for k in keys {
                diff(
                    a.get(k).unwrap_or(&Value::Null),
                    b.get(k).unwrap_or(&Value::Null),
                    &if path.is_empty() {
                        k.clone()
                    } else {
                        format!("{path}.{k}")
                    },
                    result,
                );
            }
        }
        (Value::Array(a), Value::Array(b)) if a.len() == b.len() => {
            for (i, (a, b)) in a.iter().zip(b).enumerate() {
                diff(a, b, &format!("{path}[{i}]"), result);
            }
        }
        _ => result.push(Difference {
            field: path.into(),
            original: a.clone(),
            rebuilt: b.clone(),
        }),
    }
}
fn is_uncertain(field: &str, uncertain_field: &str) -> bool {
    field == uncertain_field
        || field.starts_with(&format!("{uncertain_field}."))
        || field.starts_with(&format!("{uncertain_field}["))
}
fn component(p: &SemanticProcedure, signature: bool) -> (Value, Vec<String>, usize) {
    if signature {
        return (
            p.value["signature"].clone(),
            p.uncertainties
                .iter()
                .filter(|(field, _)| is_uncertain(field, "signature"))
                .map(|_| "signature".into())
                .collect(),
            0,
        );
    }
    let mut locals = vec![];
    let mut uncertainties = vec![];
    for (i, symbol) in p.value["symbols"].as_array().unwrap().iter().enumerate() {
        if symbol["kind"] != "frame_local"
            || symbol["name"]
                .as_str()
                .is_none_or(|name| name.is_empty() || name.starts_with('$'))
        {
            continue;
        }
        let ordinal = locals.len();
        locals.push(symbol.clone());
        let prefix = format!("symbols[{i}]");
        uncertainties.extend(
            p.uncertainties
                .iter()
                .filter(|(field, _)| is_uncertain(field, &prefix))
                .map(|(field, _)| {
                    format!("named_frame_locals[{ordinal}]{}", &field[prefix.len()..])
                }),
        );
    }
    let count = locals.len();
    (json!({"named_frame_locals":locals}), uncertainties, count)
}
fn component_status(
    a: Option<&SemanticProcedure>,
    b: Option<&SemanticProcedure>,
    signature: bool,
) -> &'static str {
    let (Some(a), Some(b)) = (a, b) else {
        return "mismatch";
    };
    let (av, au, _) = component(a, signature);
    let (bv, bu, _) = component(b, signature);
    let mut differences = vec![];
    if signature {
        diff(&av, &bv, "signature", &mut differences);
    } else {
        diff(&av, &bv, "", &mut differences);
    }
    if differences.iter().any(|d| {
        !au.iter()
            .chain(&bu)
            .any(|field| is_uncertain(&d.field, field))
    }) {
        "mismatch"
    } else if !au.is_empty() || !bu.is_empty() {
        "unproven"
    } else {
        "exact"
    }
}
fn counts(statuses: impl Iterator<Item = &'static str>) -> EvidenceCounts {
    let mut counts = EvidenceCounts {
        exact: 0,
        mismatches: 0,
        unproven: 0,
    };
    for status in statuses {
        match status {
            "exact" => counts.exact += 1,
            "mismatch" => counts.mismatches += 1,
            _ => counts.unproven += 1,
        }
    }
    counts
}
fn pair(a: Option<&SemanticProcedure>, b: Option<&SemanticProcedure>) -> ProcedureComparison {
    let mut differences = vec![];
    let mut uncertainties = vec![];
    for (side, p) in [("original", a), ("rebuilt", b)] {
        if let Some(p) = p {
            uncertainties.extend(p.uncertainties.iter().map(|(field, reason)| Uncertainty {
                field: field.clone(),
                side: side.into(),
                reason: reason.clone(),
            }));
        }
    }
    match (a, b) {
        (Some(a), Some(b)) => diff(&a.value, &b.value, "", &mut differences),
        _ => differences.push(Difference {
            field: "procedure_presence".into(),
            original: json!(a.is_some()),
            rebuilt: json!(b.is_some()),
        }),
    }
    let (unproven_differences, differences): (Vec<_>, Vec<_>) =
        differences.into_iter().partition(|d| {
            uncertainties
                .iter()
                .any(|u| is_uncertain(&d.field, &u.field))
        });
    let status = if !differences.is_empty() {
        "mismatch"
    } else if !uncertainties.is_empty() {
        "unproven"
    } else {
        "exact"
    };
    ProcedureComparison {
        original_name: a.map(|p| p.name.clone()),
        rebuilt_name: b.map(|p| p.name.clone()),
        original_address: a.map(|p| p.address),
        rebuilt_address: b.map(|p| p.address),
        status,
        symbol_bytes_equal: a.zip(b).map(|(a, b)| a.raw == b.raw),
        signature_status: component_status(a, b, true),
        named_frame_layout_status: component_status(a, b, false),
        original_named_frame_local_count: a.map(|p| component(p, false).2),
        rebuilt_named_frame_local_count: b.map(|p| component(p, false).2),
        differences,
        unproven_differences,
        uncertainties,
    }
}
fn compare_procedures(
    a: &[SemanticProcedure],
    b: &[SemanticProcedure],
    selector: &str,
) -> Vec<ProcedureComparison> {
    let needle = selector.to_ascii_lowercase();
    let mut used = BTreeSet::new();
    let mut result = vec![];
    for original in a
        .iter()
        .filter(|p| p.name.to_ascii_lowercase().contains(&needle))
    {
        let same_name: Vec<_> = b
            .iter()
            .enumerate()
            .filter(|(i, p)| {
                !used.contains(i)
                    && identifier(&p.name) == identifier(&original.name)
                    && identifier(&p.module) == identifier(&original.module)
                    && p.value["parent_scope"] == original.value["parent_scope"]
            })
            .collect();
        let exact_address: Vec<_> = same_name
            .iter()
            .filter(|(_, p)| p.address == original.address)
            .collect();
        let matched = if exact_address.len() == 1 {
            Some(exact_address[0].0)
        } else if same_name.len() == 1 {
            Some(same_name[0].0)
        } else {
            let address: Vec<_> = b
                .iter()
                .enumerate()
                .filter(|(i, p)| !used.contains(i) && p.address == original.address)
                .collect();
            if address.len() == 1 {
                Some(address[0].0)
            } else {
                None
            }
        };
        if let Some(i) = matched {
            used.insert(i);
            result.push(pair(Some(original), Some(&b[i])));
        } else {
            let mut row = pair(Some(original), None);
            if same_name.len() > 1 {
                row.status = "unproven";
                row.signature_status = "unproven";
                row.named_frame_layout_status = "unproven";
                row.differences.clear();
                used.extend(same_name.iter().map(|(i, _)| *i));
                row.uncertainties.push(Uncertainty {
                    field: "procedure_pairing".into(),
                    side: "rebuilt".into(),
                    reason: format!(
                        "{} same-name candidates; no unique address match",
                        same_name.len()
                    ),
                });
            }
            result.push(row);
        }
    }
    for (i, rebuilt) in b
        .iter()
        .enumerate()
        .filter(|(i, p)| !used.contains(i) && p.name.to_ascii_lowercase().contains(&needle))
    {
        let _ = i;
        result.push(pair(None, Some(rebuilt)));
    }
    result
}

pub fn command(original: &Path, rebuilt: &Path, selector: &str, json_output: bool) -> Result<i32> {
    let a = DebugInfo::open_comparison(original)?;
    let b = DebugInfo::open_comparison(rebuilt)?;
    let procedures = compare_procedures(&procedures(&a)?, &procedures(&b)?, selector);
    ensure!(
        !procedures.is_empty(),
        "No TD32 procedure matches {selector} in either executable"
    );
    let report = Comparison {
        original: original.display().to_string(),
        rebuilt: rebuilt.display().to_string(),
        selector: selector.into(),
        executable_bytes_equal: fs::read(original)? == fs::read(rebuilt)?,
        td32_bytes_equal: a.debug_bytes == b.debug_bytes,
        exact: procedures.iter().filter(|p| p.status == "exact").count(),
        mismatches: procedures.iter().filter(|p| p.status == "mismatch").count(),
        unproven: procedures.iter().filter(|p| p.status == "unproven").count(),
        signatures: counts(procedures.iter().map(|p| p.signature_status)),
        named_frame_layouts: counts(procedures.iter().map(|p| p.named_frame_layout_status)),
        procedures,
        type_policy: "Case-insensitive Pascal identifiers; source-.dpr program-root type owners resolved through unique matching typedefs; class identity is nominal (owner/name/kind/size/properties), value records compare ordered fields; unknown leaves remain unproven. D5 writer $459CCC leaves pointer bytes +10..12 and procedure/method-pointer byte +9 or method byte +17 unwritten; those heap bytes are excluded only from semantic comparison and remain in strict byte equality. Addresses, sizes, lexical parents, storage locations and ordered symbols must agree. Source lines and executable instructions are not semantic TD32 fields. Named frame layout evidence considers only explicit nonempty frame-local names not starting with $, independently of registers and optimized records; full metadata retains all records and dollar labels.",
    };
    if json_output {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "TD32: {} exact, {} mismatched, {} unproven",
            report.exact, report.mismatches, report.unproven
        );
        println!(
            "Signatures: {} exact, {} mismatched, {} unproven",
            report.signatures.exact, report.signatures.mismatches, report.signatures.unproven
        );
        println!(
            "Named frame layouts: {} exact, {} mismatched, {} unproven (only explicit frame names, excludes empty/$ names; registers and optimized variables remain in full metadata)",
            report.named_frame_layouts.exact,
            report.named_frame_layouts.mismatches,
            report.named_frame_layouts.unproven
        );
        println!(
            "Strict bytes: executable={}, TD32={}",
            report.executable_bytes_equal, report.td32_bytes_equal
        );
        for p in &report.procedures {
            println!(
                "{}: {} -> {} [symbol bytes {:?}]",
                p.status,
                p.original_name.as_deref().unwrap_or("<missing>"),
                p.rebuilt_name.as_deref().unwrap_or("<missing>"),
                p.symbol_bytes_equal
            );
            for d in &p.differences {
                println!("  {}: {} -> {}", d.field, d.original, d.rebuilt);
            }
            for d in &p.unproven_differences {
                println!(
                    "  unproven difference {}: {} -> {}",
                    d.field, d.original, d.rebuilt
                );
            }
            for u in &p.uncertainties {
                println!("  unproven {} {}: {}", u.side, u.field, u.reason);
            }
        }
    }
    Ok(if report.mismatches > 0 {
        1
    } else if report.unproven > 0 {
        2
    } else {
        0
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proc(name: &str, address: u32) -> SemanticProcedure {
        SemanticProcedure {
            name: name.into(),
            module: "Unit".into(),
            address,
            parent: None,
            value: json!({"name":identifier(name),"module":"unit","address":address,
                "signature":{"result":{"primitive":3}},"symbols":[],"parent_scope":[]}),
            uncertainties: vec![],
            raw: vec![1, 2, 3],
        }
    }
    #[test]
    fn moved_and_renamed_procedures_are_explicit_differences() {
        let a = proc("Unit.One", 0x401000);
        let b = proc("Unit.One", 0x402000);
        let result = compare_procedures(std::slice::from_ref(&a), &[b], "One");
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].status, "mismatch");
        assert_eq!(result[0].differences[0].field, "address");
        let result = compare_procedures(&[a], &[proc("Unit.Renamed", 0x401000)], "One");
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].differences[0].field, "name");
    }
    #[test]
    fn local_names_types_offsets_and_registers_are_not_interchangeable() {
        let mut a = proc("Unit.One", 0x401000);
        a.value["symbols"] = json!([
            {"kind":"frame_local","name":"position","offset":-8,"type":{"primitive":0x41}},
            {"kind":"register","name":"Result","register":17,"type":{"primitive":0x74}}
        ]);
        for (path, value) in [
            ("name", json!("other")),
            ("offset", json!(-12)),
            ("type", json!({"primitive":0x40})),
        ] {
            let mut b = a.clone();
            b.value["symbols"][0][path] = value;
            assert_eq!(pair(Some(&a), Some(&b)).status, "mismatch");
        }
        let mut b = a.clone();
        b.value["symbols"][1]["register"] = json!(18);
        assert_eq!(
            pair(Some(&a), Some(&b)).differences[0].field,
            "symbols[1].register"
        );
        b = a.clone();
        b.value["symbols"].as_array_mut().unwrap().swap(0, 1);
        assert_eq!(pair(Some(&a), Some(&b)).status, "mismatch");
    }
    #[test]
    fn uncertain_equal_payloads_never_count_as_semantic_exact() {
        let mut a = proc("Unit.One", 0x401000);
        a.uncertainties
            .push(("signature".into(), "unknown leaf".into()));
        let row = pair(Some(&a), Some(&a));
        assert_eq!(row.status, "unproven");
        assert_eq!(row.symbol_bytes_equal, Some(true));
        assert!(row.differences.is_empty());
        assert_eq!(row.uncertainties.len(), 2);
    }
    #[test]
    fn changed_unknown_payload_is_unproven_instead_of_a_claimed_semantic_difference() {
        let mut a = proc("Unit.One", 0x401000);
        a.value["symbols"] = json!([{"kind":"optimized_variable","payload":"10"}]);
        a.uncertainties.push((
            "symbols[0]".into(),
            "Uninterpreted optimized location".into(),
        ));
        let mut b = a.clone();
        b.value["symbols"][0]["payload"] = json!("11");
        let row = pair(Some(&a), Some(&b));
        assert_eq!(row.status, "unproven");
        assert!(row.differences.is_empty());
        assert_eq!(row.unproven_differences[0].field, "symbols[0].payload");
    }
    #[test]
    fn duplicate_name_pairing_requires_a_unique_address() {
        let a = proc("Unit.One", 0x401000);
        let b = vec![proc("Unit.One", 0x402000), proc("Unit.One", 0x403000)];
        let rows = compare_procedures(&[a], &b, "One");
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].status, "unproven");
        assert!(rows[0].differences.is_empty());
        assert_eq!(rows[0].uncertainties[0].field, "procedure_pairing");
    }
    fn record(kind: u16, n: usize) -> Vec<u8> {
        let mut r = vec![0; n];
        put16(&mut r, 0, (n - 2) as u16);
        put16(&mut r, 2, kind);
        r
    }
    fn put16(r: &mut [u8], p: usize, x: u16) {
        r[p..p + 2].copy_from_slice(&x.to_le_bytes());
    }
    fn put32(r: &mut [u8], p: usize, x: u32) {
        r[p..p + 4].copy_from_slice(&x.to_le_bytes());
    }
    fn info(names: &[&str], types: Vec<Vec<u8>>, symbols: Vec<u8>) -> DebugInfo {
        DebugInfo {
            names: names.iter().map(|s| (*s).into()).collect(),
            types,
            procedures: vec![],
            raw_symbols: vec![("Unit".into(), symbols)],
            debug_bytes: vec![],
            segment_bases: vec![0x401000],
            program_modules: BTreeSet::from(["program".into()]),
        }
    }
    fn signature(args: u32) -> Vec<u8> {
        let mut r = record(8, 16);
        put32(&mut r, 4, 3);
        r[8] = 12;
        put16(&mut r, 10, 1);
        put32(&mut r, 12, args);
        r
    }
    fn arguments(typ: u32) -> Vec<u8> {
        let mut r = record(0x201, 10);
        put16(&mut r, 4, 1);
        put32(&mut r, 6, typ);
        r
    }
    fn pointer(typ: u32) -> Vec<u8> {
        let mut r = record(2, 12);
        put16(&mut r, 4, 0x2a);
        put32(&mut r, 6, typ);
        r
    }
    #[test]
    fn signatures_canonicalize_renumbered_type_graphs_but_keep_real_types() {
        let a = info(
            &[""],
            vec![signature(0x1001), arguments(0x1002), pointer(0x41)],
            vec![0; 4],
        );
        let b = info(
            &[""],
            vec![pointer(0x41), signature(0x1002), arguments(0x1000)],
            vec![0; 4],
        );
        assert_eq!(
            Types::new(&a).unwrap().get(0x1000),
            Types::new(&b).unwrap().get(0x1001)
        );
        let c = info(
            &[""],
            vec![pointer(0x40), signature(0x1002), arguments(0x1000)],
            vec![0; 4],
        );
        assert_ne!(
            Types::new(&a).unwrap().get(0x1000).0,
            Types::new(&c).unwrap().get(0x1001).0
        );
        let unknown = info(&[""], vec![record(0x1234, 4)], vec![0; 4]);
        assert!(!Types::new(&unknown).unwrap().get(0x1000).1.is_empty());
    }
    #[test]
    fn unwritten_heap_padding_is_distinct_from_pointer_attributes_and_calling_conventions() {
        let mut method = record(9, 28);
        put32(&mut method, 4, 3);
        put32(&mut method, 8, 0x74);
        put32(&mut method, 12, 0x1000);
        method[16] = 12;
        put16(&mut method, 18, 1);
        put32(&mut method, 20, 0x1001);
        let types = vec![pointer(0x74), arguments(0x1000), signature(0x1001), method];
        let a = info(&[""], types.clone(), vec![0; 4]);
        let mut garbage = types.clone();
        put16(&mut garbage[0], 10, 0xffff);
        garbage[2][9] = 112;
        garbage[3][17] = 80;
        let b = info(&[""], garbage, vec![0; 4]);
        assert_ne!(a.types, b.types);
        for index in [0x1000, 0x1002, 0x1003] {
            assert_eq!(
                Types::new(&a).unwrap().get(index),
                Types::new(&b).unwrap().get(index)
            );
        }
        let mut different = types.clone();
        put16(&mut different[0], 4, 0x2b);
        let c = info(&[""], different, vec![0; 4]);
        assert_ne!(
            Types::new(&a).unwrap().get(0x1000).0,
            Types::new(&c).unwrap().get(0x1000).0
        );
        let mut different = types;
        different[2][8] = 7;
        different[3][16] = 7;
        let c = info(&[""], different, vec![0; 4]);
        for index in [0x1002, 0x1003] {
            assert_ne!(
                Types::new(&a).unwrap().get(index).0,
                Types::new(&c).unwrap().get(index).0
            );
        }
    }
    #[test]
    fn enum_member_metadata_values_and_order_survive_type_renumbering() {
        // Native LF_ENUMERATE has a metadata dword between name and numeric
        // value; a two-byte value is followed by F2/F1 padding.
        let mut fields = record(0x204, 4);
        for i in 0..5 {
            let mut member = vec![0; 16];
            put16(&mut member, 0, 0x403);
            put32(&mut member, 4, i + 2);
            put16(&mut member, 12, i as u16);
            member[14] = 0xf2;
            member[15] = 0xf1;
            fields.extend(member);
        }
        let n = fields.len();
        put16(&mut fields, 0, (n - 2) as u16);
        let mut enumeration = record(7, 22);
        put16(&mut enumeration, 4, 5);
        put32(&mut enumeration, 6, 0x10);
        put32(&mut enumeration, 10, 0x1001);
        put32(&mut enumeration, 18, 1);
        let names = ["", "Unit.Mode", "Zero", "One", "Two", "Three", "Four"];
        let a = info(
            &names,
            vec![enumeration.clone(), fields.clone()],
            vec![0; 4],
        );
        put32(&mut enumeration, 10, 0x1000);
        let b = info(
            &names,
            vec![fields.clone(), enumeration.clone()],
            vec![0; 4],
        );
        let av = Types::new(&a).unwrap().get(0x1000);
        assert!(av.1.is_empty());
        assert_eq!(av.0["members"]["members"][4]["value"], 4);
        assert_eq!(av, Types::new(&b).unwrap().get(0x1001));
        let mut changed = fields.clone();
        put16(&mut changed, 4 + 4 * 16 + 12, 3);
        let c = info(&names, vec![changed, enumeration.clone()], vec![0; 4]);
        assert_ne!(av.0, Types::new(&c).unwrap().get(0x1001).0);
        let mut changed = fields;
        put32(&mut changed, 4 + 16 + 4, 4);
        let c = info(&names, vec![changed, enumeration], vec![0; 4]);
        assert_ne!(av.0, Types::new(&c).unwrap().get(0x1001).0);
    }
    #[test]
    fn named_frame_evidence_is_independent_of_dollar_labels_and_registers() {
        let mut a = proc("Unit.One", 0x401000);
        a.value["symbols"] = json!([
            {"kind":"frame_local","name":"index","offset":-4,"type":{"primitive":0x74}},
            {"kind":"frame_local","name":"$tmp1","offset":-8,"type":{"primitive":0x74}},
            {"kind":"register","name":"Result","register":17,"type":{"primitive":0x74}}
        ]);
        let mut b = a.clone();
        b.value["symbols"][1]["name"] = json!("$tmp9");
        b.value["symbols"][2]["register"] = json!(18);
        let row = pair(Some(&a), Some(&b));
        assert_eq!(row.status, "mismatch");
        assert_eq!(row.named_frame_layout_status, "exact");
        assert_eq!(row.signature_status, "exact");
        assert_eq!(row.original_named_frame_local_count, Some(1));
        b.value["symbols"][0]["type"] = json!({"unknown_leaf":0x1234});
        b.uncertainties
            .push(("symbols[0].type".into(), "Unknown type".into()));
        assert_eq!(
            pair(Some(&a), Some(&b)).named_frame_layout_status,
            "unproven"
        );
        b.value["symbols"][0]["offset"] = json!(-12);
        assert_eq!(
            pair(Some(&a), Some(&b)).named_frame_layout_status,
            "mismatch"
        );
    }
    fn nominal(name: u32) -> Vec<u8> {
        let mut r = record(4, 30);
        put32(&mut r, 24, name);
        put16(&mut r, 28, 16);
        r
    }
    fn typedef(typ: u32, name: u32) -> Vec<u8> {
        let mut r = record(4, 18);
        put32(&mut r, 4, typ);
        put16(&mut r, 8, 4);
        put32(&mut r, 10, name);
        r
    }
    #[test]
    fn program_qualification_resolves_only_through_declaring_typedef() {
        let mut symbols = vec![0; 4];
        symbols.extend(typedef(0x1000, 2));
        let a = info(
            &["", "@Program@Node", "@Unit@Node"],
            vec![nominal(1)],
            symbols,
        );
        let b = info(&["", "@Unit@Node"], vec![nominal(1)], vec![0; 4]);
        let c = info(&["", "@OtherUnit@Node"], vec![nominal(1)], vec![0; 4]);
        assert_eq!(
            Types::new(&a).unwrap().get(0x1000).0,
            Types::new(&b).unwrap().get(0x1000).0
        );
        assert_ne!(
            Types::new(&a).unwrap().get(0x1000).0,
            Types::new(&c).unwrap().get(0x1000).0
        );
        let mut symbols = vec![0; 4];
        symbols.extend(typedef(0x1000, 2));
        let aliased = info(
            &["", "@OtherUnit@Node", "@Unit@Node"],
            vec![nominal(1)],
            symbols,
        );
        assert_ne!(
            Types::new(&a).unwrap().get(0x1000).0,
            Types::new(&aliased).unwrap().get(0x1000).0
        );
    }
    fn procedure_record(name: u32, offset: u32, parent: u32, end: u32) -> Vec<u8> {
        let mut r = record(0x205, 48);
        put32(&mut r, 4, parent);
        put32(&mut r, 8, end);
        put32(&mut r, 12, end + 4);
        put32(&mut r, 16, 100);
        put32(&mut r, 28, offset);
        put16(&mut r, 32, 1);
        put32(&mut r, 36, 0x1000);
        put32(&mut r, 40, name);
        r
    }
    fn local_record(name: u32, offset: i32) -> Vec<u8> {
        let mut r = record(0x200, 20);
        put32(&mut r, 4, offset as u32);
        put32(&mut r, 8, 0x74);
        put32(&mut r, 12, name);
        r
    }
    fn register_record(name: u32, code: u16) -> Vec<u8> {
        let mut r = record(2, 18);
        put32(&mut r, 4, 0x74);
        put16(&mut r, 8, code);
        put32(&mut r, 10, name);
        r
    }
    #[test]
    fn raw_reader_preserves_nested_parent_scopes_and_restores_outer_locals() {
        // Outer:4, first local:52, inner:72, inner register:120,
        // inner end:138, outer second local:142, outer end:162.
        let mut symbols = vec![0; 4];
        symbols.extend(procedure_record(1, 0, 0, 162));
        symbols.extend(local_record(3, -4));
        symbols.extend(procedure_record(2, 16, 4, 138));
        symbols.extend(register_record(4, 17));
        symbols.extend(record(6, 4));
        symbols.extend(local_record(5, -8));
        symbols.extend(record(6, 4));
        let mut sig = signature(0x1001);
        put16(&mut sig, 10, 0);
        let args = record(0x201, 6);
        let debug = info(
            &["", "Unit.Outer", "Inner", "first", "Result", "second"],
            vec![sig, args],
            symbols,
        );
        let p = procedures(&debug).unwrap();
        assert_eq!(p.len(), 2);
        assert_eq!(p[0].value["symbols"].as_array().unwrap().len(), 2);
        assert_eq!(p[0].value["symbols"][1]["name"], "second");
        assert_eq!(p[1].value["symbols"][0]["register"], 17);
        assert_eq!(p[1].value["parent_scope"], json!(["unit.outer"]));
        assert_eq!(p[0].value["nested_procedures"].as_array().unwrap().len(), 1);
        let mut missing = p.clone();
        missing[0].value["nested_procedures"] = json!([]);
        let rows = compare_procedures(&p, &missing, "Outer");
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].status, "mismatch");
        assert!(
            rows[0]
                .differences
                .iter()
                .any(|d| d.field == "nested_procedures")
        );
        let mut changed = p.clone();
        changed[1].value["parent_scope"] = json!([]);
        let row = pair(Some(&p[1]), Some(&changed[1]));
        assert_eq!(row.status, "mismatch");
        assert_eq!(row.differences[0].field, "parent_scope");
    }
    #[test]
    fn with_bounds_and_optimized_records_are_retained() {
        // Procedure4, with52, optimized84, end92.
        let mut symbols = vec![0; 4];
        symbols.extend(procedure_record(1, 0, 0, 92));
        let mut w = record(0x208, 32);
        put32(&mut w, 4, 4);
        put32(&mut w, 8, 20);
        put32(&mut w, 12, 7);
        put32(&mut w, 16, 1);
        put32(&mut w, 20, 0x74);
        put32(&mut w, 24, 2);
        symbols.extend(w);
        let mut optimized = record(0x230, 8);
        put32(&mut optimized, 4, 16);
        symbols.extend(optimized);
        symbols.extend(record(6, 4));
        let mut sig = signature(0x1001);
        put16(&mut sig, 10, 0);
        let debug = info(
            &["", "Unit.Scope", "temporary"],
            vec![sig, record(0x201, 6)],
            symbols,
        );
        let p = procedures(&debug).unwrap();
        assert_eq!(p[0].value["symbols"][0]["start"], 7);
        assert_eq!(p[0].value["symbols"][1]["kind"], "optimized_variable");
        assert_eq!(pair(Some(&p[0]), Some(&p[0])).status, "unproven");
        let mut b = p[0].clone();
        b.value["symbols"][0]["length"] = json!(21);
        assert_eq!(pair(Some(&p[0]), Some(&b)).status, "mismatch");
    }
}
