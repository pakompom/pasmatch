//! Source migrations use the Pascal lexer and explicit native correspondences.
//! Code literals are inventoried separately; only comments are rewritten.
use anyhow::{Result, ensure};
use pasmatch::pascal::lexer::{self, Kind};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, path::PathBuf};

#[derive(clap::Args)]
pub struct Args {
    source: PathBuf,
    #[arg(long)]
    map: Option<PathBuf>,
    #[arg(long, requires = "map")]
    apply: bool,
    #[arg(short, long)]
    output: PathBuf,
}

#[derive(Default, Deserialize)]
struct Crosswalk {
    /// Half-open native address interval inventoried in the source. Older SR1
    /// crosswalks omit this field and retain their original address interval.
    #[serde(default)]
    source_range: Option<[u32; 2]>,
    #[serde(default)]
    points: BTreeMap<String, String>,
    /// Explicit exclusive routine ends, which can differ from a routine start
    /// at the same old address when code is inserted or removed between them.
    #[serde(default)]
    end_points: BTreeMap<String, String>,
    #[serde(default)]
    spans: Vec<Span>,
}

#[derive(Deserialize)]
struct Span {
    old: u32,
    new: u32,
    size: u32,
}

impl Crosswalk {
    fn contains(&self, address: u32, end: bool) -> bool {
        let [start, stop] = self.source_range.unwrap_or([0x401000, 0x624000]);
        start <= address && (address < stop || end && address == stop)
    }

    fn at(&self, address: u32, end: bool) -> Option<u32> {
        let points = if end { &self.end_points } else { &self.points };
        if let Some(value) = points.get(&format!("{address:08X}")) {
            return u32::from_str_radix(value, 16).ok();
        }
        let mut candidates = std::collections::BTreeSet::new();
        for span in &self.spans {
            if span.old <= address
                && (address < span.old + span.size || end && address == span.old + span.size)
            {
                candidates.insert(span.new + address - span.old);
            }
        }
        if candidates.len() == 1 {
            candidates.first().copied()
        } else {
            None
        }
    }
}

#[derive(Serialize)]
struct Address {
    path: String,
    line: usize,
    old: u32,
    new: Option<u32>,
    role: String,
    required: bool,
    code: bool,
    context: String,
}

/// A scalar annotation owns its first value, not every later number in the
/// comment. Quoted lists such as @calls own addresses only inside the quotes.
fn role_at(raw: &str, address_start: usize) -> &str {
    let Some((_, suffix)) = raw[..address_start].rsplit_once('@') else {
        return "";
    };
    let end = suffix
        .find(|c: char| !c.is_ascii_alphabetic() && c != '-')
        .unwrap_or(suffix.len());
    let role = &suffix[..end];
    let before_value = suffix[end..].trim_start();
    if before_value.is_empty() {
        return role;
    }
    if let Some(quoted) = before_value.strip_prefix('"') {
        let mut escaped = false;
        for ch in quoted.chars() {
            if ch == '"' && !escaped {
                return "";
            }
            escaped = ch == '\\' && !escaped;
        }
        return role;
    }
    ""
}

pub fn run(args: Args) -> Result<()> {
    let crosswalk: Crosswalk = args
        .map
        .as_ref()
        .map(|p| -> Result<_> { Ok(serde_json::from_slice(&fs::read(p)?)?) })
        .transpose()?
        .unwrap_or_default();
    if let Some([start, end]) = crosswalk.source_range {
        ensure!(
            start < end,
            "Crosswalk source_range must be a nonempty half-open interval"
        );
    }
    let mut pending = vec![args.source];
    let mut files = Vec::new();
    while let Some(path) = pending.pop() {
        if path.is_dir() {
            for entry in fs::read_dir(path)? {
                pending.push(entry?.path());
            }
        } else if matches!(
            path.extension().and_then(|v| v.to_str()),
            Some("pas" | "dpr")
        ) {
            files.push(path);
        }
    }
    files.sort();
    let mut addresses = Vec::new();
    let mut updates = Vec::new();
    for path in files {
        let source = path.display().to_string();
        let text = fs::read_to_string(&path)?;
        let tokens = lexer::scan(&text, &source)?;
        let mut edits = Vec::new();
        for token in tokens
            .iter()
            .filter(|t| matches!(t.kind, Kind::Comment | Kind::Number))
        {
            let raw = &text[token.start..token.end];
            let bytes = raw.as_bytes();
            let mut pos = 0;
            while pos < bytes.len() {
                let prefix = if bytes[pos] == b'$' {
                    1
                } else if bytes[pos..].starts_with(b"0x") {
                    2
                } else {
                    pos += 1;
                    continue;
                };
                let start = pos;
                pos += prefix;
                let digits = pos;
                while pos < bytes.len() && bytes[pos].is_ascii_hexdigit() {
                    pos += 1;
                }
                let Ok(old) = u32::from_str_radix(&raw[digits..pos], 16) else {
                    continue;
                };
                let role = role_at(raw, start);
                if !crosswalk.contains(old, role == "codeend") {
                    continue;
                }
                let required = matches!(
                    role,
                    "addr"
                        | "codeend"
                        | "routine"
                        | "end"
                        | "nested"
                        | "unit-initialization"
                        | "unit-finalization"
                        | "calls"
                        | "indexrefs"
                );
                let code = token.kind == Kind::Number;
                let new = crosswalk.at(old, role == "codeend");
                addresses.push(Address {
                    path: source.clone(),
                    line: token.line,
                    old,
                    new,
                    role: role.into(),
                    required,
                    code,
                    context: raw.into(),
                });
                if !code && let Some(new) = new {
                    let replacement = if prefix == 1 {
                        format!("${new:X}")
                    } else {
                        format!("0x{new:08X}")
                    };
                    edits.push((token.start + start, token.start + pos, replacement));
                }
            }
        }
        let mut changed = text;
        for (start, end, replacement) in edits.into_iter().rev() {
            changed.replace_range(start..end, &replacement);
        }
        updates.push((path, changed));
    }
    let missing = addresses
        .iter()
        .filter(|a| a.required && a.new.is_none())
        .count();
    fs::write(&args.output, serde_json::to_vec_pretty(&addresses)?)?;
    println!(
        "{} address occurrences; {missing} required addresses unmapped; {} source literals left for inspection",
        addresses.len(),
        addresses.iter().filter(|a| a.code).count()
    );
    if args.apply {
        ensure!(
            missing == 0,
            "Resolve required addresses before applying the crosswalk"
        );
        for (path, text) in updates {
            fs::write(path, text)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_role_does_not_extend_into_following_prose() {
        let raw = "// @addr $87AEA8 Native descriptors at $538D8C..$538DDC.";
        assert_eq!(role_at(raw, raw.find("$87AEA8").unwrap()), "addr");
        assert_eq!(role_at(raw, raw.find("$538D8C").unwrap()), "");
        assert_eq!(role_at(raw, raw.find("$538DDC").unwrap()), "");
    }

    #[test]
    fn call_list_role_stops_at_its_closing_quote() {
        let raw = "// @calls \"0x401010,0x401020\" evidence at 0x401030 @addr $402000";
        assert_eq!(role_at(raw, raw.find("0x401010").unwrap()), "calls");
        assert_eq!(role_at(raw, raw.find("0x401020").unwrap()), "calls");
        assert_eq!(role_at(raw, raw.find("0x401030").unwrap()), "");
        assert_eq!(role_at(raw, raw.find("$402000").unwrap()), "addr");
    }

    #[test]
    fn indexed_reference_list_does_not_reclassify_the_array_address() {
        let raw = "// @addr $87ACF8 @indexrefs \"$501E3F,$501E4F\"";
        assert_eq!(role_at(raw, raw.find("$87ACF8").unwrap()), "addr");
        assert_eq!(role_at(raw, raw.find("$501E3F").unwrap()), "indexrefs");
        assert_eq!(role_at(raw, raw.find("$501E4F").unwrap()), "indexrefs");
    }

    #[test]
    fn explicit_source_range_includes_hd_data_and_excludes_unrelated_literals() {
        let crosswalk: Crosswalk =
            serde_json::from_str(r#"{"source_range":[4198400,8978432],"points":{}}"#).unwrap();
        assert!(crosswalk.contains(0x885000, false));
        assert!(!Crosswalk::default().contains(0x885000, false));
        assert!(!crosswalk.contains(0x400000, false));
        assert!(!crosswalk.contains(8978432, false));
        assert!(crosswalk.contains(8978432, true));
    }

    #[test]
    fn explicit_ends_are_distinct_from_starts_at_the_same_address() {
        let crosswalk: Crosswalk = serde_json::from_str(
            r#"{"points":{"00402000":"00403020"},"end_points":{"00402000":"00403000"}}"#,
        )
        .unwrap();
        assert_eq!(crosswalk.at(0x402000, false), Some(0x403020));
        assert_eq!(crosswalk.at(0x402000, true), Some(0x403000));
    }

    #[test]
    fn legacy_span_ends_remain_supported_and_ambiguous_spans_do_not_map() {
        let crosswalk: Crosswalk = serde_json::from_str(
            r#"{"spans":[{"old":4198400,"new":4202496,"size":16},{"old":4198416,"new":4202544,"size":16}]}"#,
        ).unwrap();
        assert_eq!(crosswalk.at(0x40100f, false), Some(0x40200f));
        assert_eq!(crosswalk.at(0x401010, false), Some(0x402030));
        assert_eq!(crosswalk.at(0x401010, true), None);
        assert_eq!(crosswalk.at(0x401020, true), Some(0x402040));
    }
}
