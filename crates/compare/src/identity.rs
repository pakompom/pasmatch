//! Identity evidence that does not depend on symbol names or unit order.
use super::model::Function;
use std::collections::{BTreeMap, BTreeSet};

/// Translated diagnostics often retain a fully qualified Delphi method name.
/// Match the complete identifier, never a generic error/category prefix.
pub fn same_diagnostic(a: &str, b: &str) -> bool {
    let (a, b) = (a.trim(), b.trim());
    if a.starts_with(b) || b.starts_with(a) {
        return true;
    }
    fn methods(s: &str) -> BTreeSet<&str> {
        s.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .map(|s| s.trim_matches('.'))
            .filter(|s| {
                let Some((class, method)) = s.split_once('.') else {
                    return false;
                };
                class.starts_with('T')
                    && class.as_bytes().get(1).is_some_and(u8::is_ascii_uppercase)
                    && class.len() >= 3
                    && method.len() >= 3
                    && !method.contains('.')
                    && s.len() >= 10
            })
            .collect()
    }
    let aa = methods(a);
    !aa.is_empty() && !aa.is_disjoint(&methods(b))
}

pub struct NamedSite<'a> {
    pub target: u32,
    pub before_call: u32,
    pub after_call: u32,
    pub shape: &'a [u64],
}

/// A literal feeds one call, then a code pointer feeds a second call. Both
/// operator identities and this local instruction shape must agree across
/// binaries before the label is used. The next registration's label is irrelevant.
pub fn named_sites(f: &Function) -> BTreeMap<&str, Vec<NamedSite<'_>>> {
    let mut result = BTreeMap::<_, Vec<_>>::new();
    for site in &f.code_sites {
        let p = site.instruction;
        let Some(label) = f.string_sites.iter().rev().find(|s| s.instruction < p) else {
            continue;
        };
        if p - label.instruction > 8 || label.text.len() < 3 {
            continue;
        }
        let Some(before) = f.call_sites.iter().rev().find(|s| s.instruction < p) else {
            continue;
        };
        let Some(after) = f.call_sites.iter().find(|s| s.instruction > p) else {
            continue;
        };
        if before.instruction <= label.instruction
            || p - before.instruction > 3
            || after.instruction - p > 3
            || f.string_sites
                .iter()
                .any(|s| s.instruction > p && s.instruction <= after.instruction)
            || f.code_sites
                .iter()
                .filter(|s| s.instruction > label.instruction && s.instruction <= after.instruction)
                .count()
                != 1
        {
            continue;
        }
        let Some(shape) = f
            .coarse
            .get(label.instruction as usize..=after.instruction as usize)
        else {
            continue;
        };
        result
            .entry(label.text.as_str())
            .or_default()
            .push(NamedSite {
                target: site.target,
                before_call: before.target,
                after_call: after.target,
                shape,
            });
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn translated_method_diagnostics_keep_identity_without_merging_categories() {
        assert!(same_diagnostic(
            "Ошибка в procedure TPlanet.NextDay",
            "Error in procedure TPlanet.NextDay"
        ));
        assert!(!same_diagnostic(
            "Error in procedure TPlanet.NextDay",
            "Error in procedure TPlanet.Load"
        ));
        assert!(!same_diagnostic(
            "Error.Script OneOperation",
            "Error.Script AnotherOperation"
        ));
    }
}
