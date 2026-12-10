//! Native constraints from full decoded bodies. No text-assembly parsing or fuzzy ranking.
use super::model::{self, Procedure, Stage};
use anyhow::Result;
use pasmatch::{
    matching::{Comparison, Function},
    native::x86::{Decoder, register_name_family},
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Serialize, Deserialize)]
pub struct Evidence {
    pub line: u32,
    pub weight: i32,
    pub references: usize,
    pub source: String,
}
#[derive(Serialize, Deserialize)]
pub struct Requirement {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cached_expression: Option<String>,
    pub slot: usize,
    pub rebuilt: String,
    pub native: String,
    pub score: i32,
    pub cause: String,
    pub evidence: Vec<Evidence>,
}
#[derive(Serialize, Deserialize)]
pub struct Difference {
    pub original_address: u32,
    pub rebuilt_address: u32,
    pub original: String,
    pub rebuilt: String,
}
#[derive(Serialize, Deserialize)]
pub struct CallEvidence {
    pub target: String,
    #[serde(default)]
    pub group: u32,
    pub line: Option<u32>,
    pub arguments: Vec<String>,
    pub native_setup: Vec<String>,
    pub rebuilt_setup: Vec<String>,
    pub declaration_order_hint: Option<String>,
    #[serde(default)]
    pub provisional_pressure: Vec<String>,
}

fn provisional_field_bases(call: &super::arguments::Call, p: &Procedure) -> Vec<String> {
    fn visit(e: &model::Expression, p: &Procedure, found: &mut BTreeMap<usize, String>) {
        if e.kind == 0x1b
            && e.constraint == 0
            && let Some(base) = &e.right
            && let Some(candidate) = p.before.iter().take(2).find(|c| c.symbol == base.node)
        {
            found.insert(candidate.slot, format!(
                "{} [{}], score {}: field reads have zero pressure. D7 provisionally marks eligible candidates 0 and 1 as register-resident before liveness; crossing that rank can change argument priorities even when final register homes stay the same.",
                candidate.name, candidate.slot, candidate.score
            ));
        }
        if let Some(left) = &e.left {
            visit(left, p, found);
        }
        if let Some(right) = &e.right {
            visit(right, p, found);
        }
    }
    let mut found = BTreeMap::new();
    for argument in &call.entries {
        visit(&argument.expression, p, &mut found);
    }
    found.into_values().collect()
}
#[derive(Serialize, Deserialize)]
pub struct FrameHome {
    pub name: String,
    pub rebuilt: i32,
    pub native: Vec<i64>,
    pub size: i32,
    pub alignment: u8,
    #[serde(default)]
    pub pressure_origins: Vec<String>,
}
#[derive(Serialize, Deserialize)]
pub struct ExceptionRemovalEvidence {
    pub native_address: u32,
    pub rebuilt_address: u32,
    pub native_compact: bool,
    pub rebuilt_compact: bool,
    pub observed: model::ExceptionRemoval,
}

fn exception_removals(body: &Function) -> Vec<(u32, bool)> {
    let compact: &[&[u8]] = &[
        &[0x33, 0xc0],
        &[0x5a],
        &[0x59],
        &[0x59],
        &[0x64, 0x89, 0x10],
    ];
    let preserving: &[&[u8]] = &[&[0x64, 0x8f, 5, 0, 0, 0, 0], &[0x83, 0xc4, 8]];
    body.instructions
        .iter()
        .enumerate()
        .filter_map(|(index, instruction)| {
            for (pattern, is_compact) in [(compact, true), (preserving, false)] {
                if body
                    .instructions
                    .get(index..index + pattern.len())
                    .is_some_and(|items| {
                        items
                            .iter()
                            .zip(pattern)
                            .all(|(item, bytes)| item.raw == *bytes)
                    })
                {
                    return Some((instruction.address, is_compact));
                }
            }
            None
        })
        .collect()
}
#[derive(Serialize, Deserialize)]
pub struct TrySetupEvidence {
    pub observed: model::TrySetup,
    pub reserved: Vec<String>,
}
#[derive(Serialize, Deserialize)]
pub struct Report {
    pub routine: String,
    pub exact: bool,
    pub native_bytes: usize,
    pub rebuilt_bytes: usize,
    pub verified_decisions: usize,
    pub verified_scores: usize,
    pub classification: String,
    pub compared_instructions: usize,
    pub register_mapping: BTreeMap<String, String>,
    pub requirements: Vec<Requirement>,
    pub first_difference: Option<Difference>,
    pub call: Option<CallEvidence>,
    pub verified_calls: usize,
    #[serde(default)]
    pub correspondence: super::correspondence::Correspondence,
    #[serde(default)]
    pub frame_homes: Vec<FrameHome>,
    #[serde(default)]
    pub exception_removals: Vec<ExceptionRemovalEvidence>,
    #[serde(default)]
    pub call_results: Vec<model::CallResult>,
    #[serde(default)]
    pub try_setups: Vec<TrySetupEvidence>,
    #[serde(default)]
    pub implicit_setups: Vec<model::ImplicitSetup>,
}
fn register(a: &str, b: &str, mapping: &mut BTreeMap<String, String>) -> bool {
    let native = register_name_family(a);
    let rebuilt = register_name_family(b);
    if matches!(a, "ah" | "bh" | "ch" | "dh") != matches!(b, "ah" | "bh" | "ch" | "dh") {
        return false;
    }
    if !model::REGISTERS.contains(&native) || !model::REGISTERS.contains(&rebuilt) {
        return a == b;
    }
    if let Some(value) = mapping.get(rebuilt) {
        return value == native;
    }
    if mapping.values().any(|v| v == native) {
        return false;
    }
    mapping.insert(rebuilt.to_owned(), native.to_owned());
    true
}
fn operands(a: &Value, b: &Value, mapping: &mut BTreeMap<String, String>) -> bool {
    let (Some(a), Some(b)) = (a.as_array(), b.as_array()) else {
        return a == b;
    };
    if a.len() != b.len() || a.first() != b.first() {
        return false;
    }
    match a.first().and_then(Value::as_str) {
        Some("reg") => {
            a[1] == b[1]
                && register(
                    a[2].as_str().unwrap_or(""),
                    b[2].as_str().unwrap_or(""),
                    mapping,
                )
        }
        Some("mem") => {
            a[1] == b[1]
                && a[2] == b[2]
                && a[5..] == b[5..]
                && register(
                    a[3].as_str().unwrap_or(""),
                    b[3].as_str().unwrap_or(""),
                    mapping,
                )
                && register(
                    a[4].as_str().unwrap_or(""),
                    b[4].as_str().unwrap_or(""),
                    mapping,
                )
        }
        _ => a == b,
    }
}
fn saves(f: &Function) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    for (i, s) in f.instructions.iter().enumerate() {
        if s.token[0] == "push" && s.token[1][0] == "reg" {
            found.insert(i);
        } else if (s.token[0] == "mov" && s.token[1][2] == "ebp" && s.token[2][2] == "esp")
            || (["add", "sub"].iter().any(|x| s.token[0] == *x) && s.token[1][2] == "esp")
        {
        } else {
            break;
        }
    }
    for (i, s) in f.instructions.iter().enumerate().rev() {
        if s.token[0] == "ret" {
            continue;
        }
        if s.token[0] == "pop" && s.token[1][0] == "reg" {
            found.insert(i);
        } else {
            break;
        }
    }
    found
}
pub fn diagnose(
    p: &Procedure,
    a: &Function,
    b: &Function,
    comparison: &Comparison,
    source: &str,
) -> Result<Report> {
    let mut mapping: BTreeMap<String, String> = ["eax", "edx", "ecx", "esp"]
        .into_iter()
        .map(|s| (s.into(), s.into()))
        .collect();
    let preserved_a = saves(a);
    let preserved_b = saves(b);
    let decoder = Decoder::new()?;
    let mut matched = 0;
    let mut first = None;
    for (i, (left, right)) in a.instructions.iter().zip(&b.instructions).enumerate() {
        let same = if preserved_a.contains(&i) || preserved_b.contains(&i) {
            preserved_a.contains(&i) && preserved_b.contains(&i) && left.token == right.token
        } else {
            let aa = left.token.as_array();
            let bb = right.token.as_array();
            if let (Some(aa), Some(bb)) = (aa, bb) {
                aa.len() == bb.len()
                    && aa[0] == bb[0]
                    && aa[1..]
                        .iter()
                        .zip(&bb[1..])
                        .all(|(a, b)| operands(a, b, &mut mapping))
            } else {
                false
            }
        };
        // Implicit operands (MUL, string instructions, x87, flags, call stack) are
        // constraints too. They must never disappear through textual normalization.
        let implicit = if same && !preserved_a.contains(&i) {
            match (
                decoder.decode(left.address, &left.raw),
                decoder.decode(right.address, &right.raw),
            ) {
                (Ok(l), Ok(r)) if l.len() == 1 && r.len() == 1 => {
                    let l = &l[0];
                    let r = &r[0];
                    l.read.len() == r.read.len()
                        && l.written.len() == r.written.len()
                        && l.read
                            .iter()
                            .chain(&l.written)
                            .zip(r.read.iter().chain(&r.written))
                            .all(|(a, b)| {
                                register(&decoder.reg_name(*a), &decoder.reg_name(*b), &mut mapping)
                            })
                }
                _ => left.token == right.token,
            }
        } else {
            same
        };
        if !same || !implicit {
            first = Some(Difference {
                original_address: left.address,
                rebuilt_address: right.address,
                original: left.diagnostic_text(),
                rebuilt: right.diagnostic_text(),
            });
            break;
        }
        matched += 1;
    }
    let complete = matched == a.instructions.len()
        && matched == b.instructions.len()
        && comparison.unresolved.is_empty();
    let mut requirements = vec![];
    if complete && !comparison.exact {
        for s in &p.after {
            let rebuilt = model::register(s.reg);
            let Some(native) = mapping.get(&rebuilt).filter(|n| *n != &rebuilt) else {
                continue;
            };
            let native_mask = model::REGISTERS
                .iter()
                .position(|r| r == native)
                .map(|i| 1 << i)
                .unwrap_or(0);
            let own = p.before.iter().find(|c| c.symbol == s.symbol).unwrap();
            let target = p.after.iter().find(|other| {
                other.reg == native_mask
                    && other.symbol != s.symbol
                    && own.conflict & (1 << other.slot) != 0
            });
            let mut cause =
                format!("The complete instruction stream requires {rebuilt} -> {native}.");
            if let Some(other) = target {
                let first_selection = |slot| {
                    p.decisions
                        .iter()
                        .position(|d| d.stage == Stage::Select && d.slot == Some(slot))
                };
                let before = &p.before[other.slot];
                let incoming = p
                    .decisions
                    .iter()
                    .find(|d| d.stage == Stage::Param && d.slot == Some(s.slot));
                let eviction = p.decisions.iter().find(|d| {
                    d.stage == Stage::Evict
                        && d.evicted.is_some_and(|mask| mask & (1 << s.slot) != 0)
                });
                if let (Some(incoming), Some(eviction)) = (incoming, eviction) {
                    let evictor = &p.before[eviction.slot.unwrap()];
                    cause = format!(
                        "{} initially retains incoming {}, so it is skipped during score selection. {} takes {}; {} evicts {} from its incoming register. {} is reconsidered after eviction and receives {}. This is not a direct score-order crossing between {} and {}: their current slots are {} and {}. Inspect {}'s selection relative to {}.",
                        own.name,
                        model::register(incoming.reg.unwrap()),
                        before.name,
                        native,
                        evictor.name,
                        own.name,
                        own.name,
                        rebuilt,
                        own.name,
                        before.name,
                        own.slot,
                        before.slot,
                        evictor.name,
                        before.name
                    );
                } else if first_selection(other.slot) < first_selection(s.slot)
                    && before.constraint == own.constraint
                {
                    let n = p
                        .normalizations
                        .iter()
                        .find(|n| n.symbol == s.symbol)
                        .unwrap();
                    let other_n = p
                        .normalizations
                        .iter()
                        .find(|n| n.symbol == other.symbol)
                        .unwrap();
                    let earlier = p.normalizations.iter().position(|n| n.symbol == s.symbol)
                        < p.normalizations
                            .iter()
                            .position(|n| n.symbol == other.symbol);
                    let bound = other_n.normalized + if earlier { 0 } else { 1 };
                    if n.normalized < bound {
                        cause = format!(
                            "{} takes {} first. Both candidates interfere and have pressure {:#06x}; {} is selected {}. Current normalized scores: {}={}, {}={}. For the score-order crossing, {} needs >= {}{} (including stable ties). Recompute liveness after a source edit.",
                            before.name,
                            native,
                            own.constraint,
                            before.name,
                            if before.slot < 3 {
                                "in the first-three priority group"
                            } else {
                                "by pressure priority"
                            },
                            own.name,
                            n.normalized,
                            before.name,
                            other_n.normalized,
                            own.name,
                            bound,
                            n.minimum_raw(bound)
                                .map(|r| format!(", raw >= {r}"))
                                .unwrap_or_default()
                        );
                    }
                }
            }
            let mut groups: BTreeMap<(u32, i32), usize> = BTreeMap::new();
            for c in p.contributions.iter().filter(|c| c.symbol == s.symbol) {
                *groups.entry((c.scope_line, c.weight)).or_default() += 1;
            }
            let lines = source.lines().collect::<Vec<_>>();
            let mut evidence = groups
                .into_iter()
                .map(|((line, weight), references)| Evidence {
                    line,
                    weight,
                    references,
                    source: line
                        .checked_sub(1)
                        .and_then(|i| lines.get(i as usize))
                        .unwrap_or(&"")
                        .trim()
                        .into(),
                })
                .collect::<Vec<_>>();
            evidence.sort_by_key(|e| std::cmp::Reverse(e.weight as i64 * e.references as i64));
            evidence.truncate(6);
            requirements.push(Requirement {
                name: s.name.clone(),
                cached_expression: p
                    .contributions
                    .iter()
                    .filter(|c| c.symbol == s.symbol)
                    .find_map(|c| c.cached_expression.as_ref())
                    .map(super::arguments::expression),
                slot: s.slot,
                rebuilt,
                native: native.clone(),
                score: own.score,
                cause,
                evidence,
            });
        }
    }
    let next_call = |f: &Function| {
        f.instructions
            .iter()
            .enumerate()
            .skip(matched)
            .find(|(_, i)| i.call.is_some())
            .map(|(i, _)| i)
    };
    let mut call = None;
    if !complete
        && let (Some(na), Some(nb)) = (next_call(a), next_call(b))
        && na <= matched + 6
        && nb <= matched + 6
        && a.instructions[na].call == b.instructions[nb].call
    {
        let target = a.instructions[na].call.as_ref().unwrap();
        let same = p
            .calls
            .iter()
            .filter(|c| {
                c.target.as_ref().is_some_and(|t| {
                    pasmatch::matching::symbols::key(t) == pasmatch::matching::symbols::key(target)
                })
            })
            .collect::<Vec<_>>();
        // Argument journals are emitted while lowering calls. For flat arguments,
        // repeated calls to one target follow their order in the emitted body.
        // Nested calls can reverse that order; keep those unresolved here.
        fn nested_call(e: &model::Expression) -> bool {
            matches!(e.kind, 0xa7 | 0xa8)
                || e.left.as_deref().is_some_and(nested_call)
                || e.right.as_deref().is_some_and(nested_call)
        }
        let occurrences = b
            .instructions
            .iter()
            .filter(|i| i.call.as_ref() == Some(target))
            .count();
        let occurrence = b.instructions[..nb]
            .iter()
            .filter(|i| i.call.as_ref() == Some(target))
            .count();
        let selected = if same.len() == 1 {
            same.first().copied()
        } else if same.len() == occurrences
            && same
                .iter()
                .all(|c| c.entries.iter().all(|e| !nested_call(&e.expression)))
        {
            same.get(occurrence).copied()
        } else {
            None
        };
        if let Some(c) = selected {
            let setup = |f: &Function, i: usize| {
                f.instructions[i.saturating_sub(6)..i]
                    .iter()
                    .map(|i| format!("{:#x} {}", i.address, i.diagnostic_text()))
                    .collect()
            };
            let native_order = na.checked_sub(c.entries.len()).and_then(|start| {
                a.instructions[start..na]
                    .iter()
                    .map(|i| {
                        if i.token[0] != "lea" || i.token[1][0] != "reg" {
                            return None;
                        }
                        let reg = i.token[1][2].as_str()?;
                        model::REGISTERS
                            .iter()
                            .position(|r| *r == reg)
                            .map(|i| 1 << i)
                    })
                    .collect::<Option<Vec<u32>>>()
            });
            let declaration_order_hint = if c.entries.iter().all(|e| e.expression.kind == 0x1e)
                && native_order.as_ref().is_some_and(|order| {
                    order.iter().copied().collect::<BTreeSet<_>>()
                        == c.entries.iter().map(|e| e.mask).collect()
                })
                && native_order != Some(c.entries.iter().map(|e| e.mask).collect())
                && native_order == super::arguments::delayed_order(c)
            {
                Some("Declaration-order evidence: replaying these address insertions with the later free mask yields the native LEA order. Check whether stack-only inputs should precede them in the callee declaration: float inputs can precede EAX/EDX parameters without changing ABI locations. Review the declaration and its callers together; this is a source hypothesis, not an automatic rewrite.".into())
            } else {
                None
            };
            call = Some(CallEvidence {
                target: target.clone(),
                group: c.group,
                line: c
                    .line
                    .filter(|line| *line > 0 && *line as usize <= source.lines().count()),
                arguments: c
                    .entries
                    .iter()
                    .enumerate()
                    .map(|(i, e)| {
                        format!(
                            "{} -> {}; priority {:#06x}, suffix {:#06x}, insertion free {}",
                            super::arguments::expression(&e.expression),
                            model::register(e.mask),
                            e.priority,
                            c.suffixes[i],
                            model::register(e.insertion_free)
                        )
                    })
                    .collect(),
                native_setup: setup(a, na),
                rebuilt_setup: setup(b, nb),
                declaration_order_hint,
                provisional_pressure: provisional_field_bases(c, p),
            });
        }
    }
    let classification = if comparison.exact {
        "exact"
    } else if complete {
        "whole-body register permutation"
    } else {
        "instruction structure, scheduling, or local allocation differs"
    }
    .into();
    let correspondence = if complete {
        Default::default()
    } else {
        super::correspondence::inspect(a, b)
    };
    let frame_homes = p
        .after
        .iter()
        .filter(|s| s.reg == 0 && s.flags & 0x10 != 0 && s.location < 0 && s.alignment != 0)
        .map(|s| FrameHome {
            name: s.name.clone(),
            rebuilt: s.location,
            native: correspondence
                .frame_slots
                .iter()
                .filter(|slot| slot.rebuilt == i64::from(s.location))
                .map(|slot| slot.native)
                .collect(),
            size: s.size,
            alignment: s.alignment,
            pressure_origins: p
                .pressures
                .iter()
                .filter(|event| event.symbol == s.symbol)
                .map(|event| {
                    let location = event
                        .line
                        .and_then(|line| {
                            source
                                .lines()
                                .nth(line.checked_sub(1)? as usize)
                                .map(|text| format!("staged line {line}: {}", text.trim()))
                        })
                        .unwrap_or_else(|| format!("compiler caller {:#x}", event.caller));
                    format!(
                        "pressure {:#06x} -> {:#06x}, {location}",
                        event.before, event.after
                    )
                })
                .collect(),
        })
        .collect();
    let native_removals = exception_removals(a);
    let rebuilt_removals = exception_removals(b);
    let exception_removals = if native_removals.len() == p.exception_removals.len()
        && rebuilt_removals.len() == p.exception_removals.len()
        && rebuilt_removals
            .iter()
            .zip(&p.exception_removals)
            .all(|((_, compact), observed)| *compact == (observed.free & 7 == 7))
    {
        native_removals
            .into_iter()
            .zip(rebuilt_removals)
            .zip(&p.exception_removals)
            .map(
                |(
                    ((native_address, native_compact), (rebuilt_address, rebuilt_compact)),
                    observed,
                )| {
                    ExceptionRemovalEvidence {
                        native_address,
                        rebuilt_address,
                        native_compact,
                        rebuilt_compact,
                        observed: observed.clone(),
                    }
                },
            )
            .collect()
    } else {
        vec![]
    };
    Ok(Report {
        routine: p.name.clone(),
        exact: comparison.exact,
        native_bytes: comparison.original_bytes,
        rebuilt_bytes: comparison.rebuilt_bytes,
        verified_decisions: p.decisions.len(),
        verified_scores: p.contributions.len(),
        classification,
        compared_instructions: matched,
        register_mapping: if complete { mapping } else { BTreeMap::new() },
        requirements,
        first_difference: first,
        call,
        verified_calls: p.calls.len(),
        correspondence,
        frame_homes,
        exception_removals,
        call_results: p.call_results.clone(),
        implicit_setups: p.implicit_setups.clone(),
        try_setups: p
            .try_setups
            .iter()
            .map(|setup| TrySetupEvidence {
                observed: setup.clone(),
                reserved: p
                    .after
                    .iter()
                    .filter(|c| c.reg != 0 && (setup.touched | setup.live_in) & (1 << c.slot) != 0)
                    .map(|c| {
                        format!(
                            "{} [{}] in {} ({})",
                            c.name,
                            c.slot,
                            model::register(c.reg),
                            match (
                                setup.touched & (1 << c.slot) != 0,
                                setup.live_in & (1 << c.slot) != 0
                            ) {
                                (true, true) => "touched, live in",
                                (true, false) => "touched",
                                _ => "live in",
                            }
                        )
                    })
                    .collect(),
            })
            .collect(),
    })
}
impl Report {
    pub fn render(&self, reused: bool) -> String {
        let mut lines = vec![
            format!(
                "{}: {} ({} -> {} bytes){}",
                self.routine,
                self.classification,
                self.native_bytes,
                self.rebuilt_bytes,
                if reused { " [cached]" } else { "" }
            ),
            format!(
                "Verified {} score updates and {} allocation decisions; {} paired instructions.",
                self.verified_scores, self.verified_decisions, self.compared_instructions
            ),
        ];
        for setup in &self.implicit_setups {
            lines.push(format!(
                "Implicit cleanup setup: free {}. Uses entry liveness; explicit Try also excludes registers touched inside its body.",
                model::register(setup.free)
            ));
        }
        if !self.register_mapping.is_empty() && !self.exact {
            lines.push("Body calls, branches and explicit/implicit operands agree under the mapping; saved-register prologue/epilogue agree verbatim. This is a diagnosis, not an exact-match verdict.".into());
        }
        for r in &self.requirements {
            lines.push(format!(
                "{} [{}]: rebuilt {}, native {}. {}",
                r.name, r.slot, r.rebuilt, r.native, r.cause
            ));
            if let Some(expression) = &r.cached_expression {
                lines.push(format!("  Cached expression: {expression}"));
            }
            for e in &r.evidence {
                lines.push(format!(
                    "  staged line {}: {} x {} = {}  {}",
                    e.line,
                    e.references,
                    e.weight,
                    e.references as i64 * e.weight as i64,
                    e.source
                ));
            }
        }
        if let Some(d) = &self.first_difference {
            lines.push(format!(
                "First unsupported correspondence: native {:#x} {}, rebuilt {:#x} {}",
                d.original_address, d.original, d.rebuilt_address, d.rebuilt
            ));
        }
        if let Some(c) = &self.call {
            lines.push(format!(
                "Compiler argument order for {} (journal group {}, staged line {}; {} call tables verified):",
                c.target,
                c.group,
                c.line
                    .map(|l| l.to_string())
                    .unwrap_or_else(|| "unknown".into()),
                self.verified_calls
            ));
            lines.extend(c.arguments.iter().map(|a| format!("  {a}")));
            lines.extend(
                c.provisional_pressure
                    .iter()
                    .map(|hint| format!("  {hint}")),
            );
            lines.push("Native call setup:".into());
            lines.extend(c.native_setup.iter().map(|s| format!("  {s}")));
            lines.push("Rebuilt call setup:".into());
            lines.extend(c.rebuilt_setup.iter().map(|s| format!("  {s}")));
            if let Some(hint) = &c.declaration_order_hint {
                lines.push(hint.clone());
            }
        }
        for removal in &self.exception_removals {
            if removal.native_compact != removal.rebuilt_compact {
                lines.push(format!(
                    "Exception teardown at native {:#x}, rebuilt {:#x}: D7 observed free mask {:#04x} after staged line {}. {} The removal emitter uses the existing mask; inspect the preceding expression's register release.",
                    removal.native_address, removal.rebuilt_address, removal.observed.free,
                    removal.observed.last_statement_line,
                    if removal.native_compact {
                        "Native requires EAX, EDX and ECX all free."
                    } else {
                        "Native requires at least one of EAX, EDX or ECX reserved."
                    }
                ));
                if let Some(call) = self.call_results.iter().rev().find(|c| {
                    c.phase == "release" && c.output_offset == removal.observed.output_offset
                }) {
                    lines.push(format!(
                        "  Preceding call {}: result-location code {:#x}, dependencies {}, flags {:#x}. Free mask before result release: {}.",
                        call.target, call.result_code,
                        if call.dependencies == 0 { "none".into() } else { model::register(call.dependencies) },
                        call.flags, model::register(call.free)
                    ));
                    if call.result_code >= 125 {
                        lines.push("  Invalid location code: D7 reads beyond its 125-entry dependency table.".into());
                    }
                    if call.flags & 8 != 0
                        && let Some(entry) = self
                            .call_results
                            .iter()
                            .find(|c| c.phase == "in_place" && c.node == call.node)
                    {
                        lines.push(format!(
                                "  In-place managed result: location byte at {:#x} was {:#x} before emission and is {:#x} at release. D7's in-place path does not initialize it. Use --watch {:#x} to trace its allocation history with unchanged compilation inputs.",
                                call.node + 12, entry.result_code, call.result_code, call.node + 12
                            ));
                    }
                }
            }
        }
        if !self.exact {
            for setup in &self.try_setups {
                lines.push(format!(
                    "Try setup at staged line {}: free {}. Reserved by {}.",
                    setup.observed.line,
                    model::register(setup.observed.free),
                    setup.reserved.join(", ")
                ));
            }
        }
        if !self.correspondence.changes.is_empty() {
            lines.push(format!("Inspection alignment: {} paired instructions, {} change groups after abstracting local branch targets and EBP slots. This does not establish equivalence.", self.correspondence.paired, self.correspondence.changes.len()));
            let mut shifts = BTreeMap::<i64, usize>::new();
            for slot in &self.correspondence.frame_slots {
                *shifts.entry(slot.rebuilt - slot.native).or_default() += slot.uses;
            }
            if !shifts.is_empty() {
                lines.push(format!(
                    "Observed EBP displacement changes (rebuilt - native): {}",
                    shifts
                        .iter()
                        .map(|(delta, uses)| format!("{delta:+} at {uses} operands"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            for home in &self.frame_homes {
                if home.native == [i64::from(home.rebuilt)] {
                    continue;
                }
                let native = if home.native.is_empty() {
                    "no aligned operand".into()
                } else {
                    home.native
                        .iter()
                        .map(|offset| format!("EBP-{:#x}", offset.unsigned_abs()))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                lines.push(format!(
                    "  {}: rebuilt EBP-{:#x}, size {}, alignment {}; native {}",
                    home.name,
                    home.rebuilt.unsigned_abs(),
                    home.size,
                    home.alignment,
                    native
                ));
                if home.native.is_empty() {
                    lines.extend(
                        home.pressure_origins
                            .iter()
                            .map(|origin| format!("    {origin}")),
                    );
                }
            }
            for change in self.correspondence.changes.iter().take(8) {
                for line in change.original.iter().take(8) {
                    lines.push(format!("  - {line}"));
                }
                for line in change.rebuilt.iter().take(8) {
                    lines.push(format!("  + {line}"));
                }
                if change.original.len() > 8 || change.rebuilt.len() > 8 {
                    lines.push("    ... full group in --json".into());
                }
                if let Some(line) = &change.following {
                    lines.push(format!("    resumes at {line}"));
                }
            }
            if self.correspondence.changes.len() > 8 {
                lines.push(
                    "Remaining change groups and individual slot correspondences are in --json."
                        .into(),
                );
            }
        }
        lines.join("\n")
    }
}
