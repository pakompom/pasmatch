//! Versioned debugger records and independent D7 score/register replay.
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Record {
    pub version: u32,
    pub procedure: String,
    #[serde(flatten)]
    pub event: Event,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum Event {
    Memory {
        #[serde(flatten)]
        fields: BTreeMap<String, serde_json::Value>,
    },
    Prepare {
        proc_depth: u8,
    },
    Reset {
        site: u32,
        slot: usize,
        symbol: u32,
        previous_symbol: u32,
        before: i32,
        name: String,
    },
    Score(Contribution),
    Pressure(PressureContribution),
    ExceptionRemoval(ExceptionRemoval),
    CallResult(CallResult),
    TrySetup(TrySetup),
    ImplicitSetup(ImplicitSetup),
    Normalize(Normalization),
    Cutoff {
        count: usize,
        symbol: u32,
        before: i32,
    },
    Table {
        phase: String,
        count: usize,
        frame: i32,
        omit: u32,
    },
    Candidate {
        phase: String,
        #[serde(flatten)]
        value: Candidate,
    },
    Parameter(Parameter),
    Parameters {
        count: usize,
    },
    Allocation(Config),
    Decision(Decision),
    CallIr {
        arguments: u32,
        line: u32,
        target: String,
    },
    ArgCall {
        group: u32,
        arguments: u32,
        free: u32,
    },
    ArgInsert {
        group: u32,
        index: usize,
        mask: u32,
        priority: u32,
        free: u32,
        expression: Expression,
    },
    ArgSort {
        group: u32,
        count: usize,
    },
    ArgOrder {
        group: u32,
        index: usize,
        mask: u32,
        suffix: u32,
        expression: Expression,
    },
    ArgEmit {
        group: u32,
        index: usize,
        mask: u32,
        suffix: u32,
        remaining: u32,
        free: u32,
        expression: Expression,
    },
    Exit {
        status: u32,
    },
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Scope {
    pub kind: u8,
    pub line: u32,
    pub weight: i32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ExceptionRemoval {
    pub free: u32,
    pub last_statement_line: u32,
    pub caller: u32,
    pub output_offset: u32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CallResult {
    pub node: u32,
    pub phase: String,
    pub flags: u32,
    pub result_code: u8,
    pub dependencies: u32,
    pub free: u32,
    pub target_kind: u8,
    pub target: String,
    #[serde(default)]
    pub module: String,
    #[serde(default)]
    pub result_type: u8,
    #[serde(default)]
    pub result_symbol: u32,
    pub last_statement_line: u32,
    pub output_offset: u32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TrySetup {
    pub kind: u8,
    pub line: u32,
    pub touched: u32,
    pub live_in: u32,
    pub live_out: u32,
    pub free: u32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ImplicitSetup {
    pub free: u32,
    pub output_offset: u32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Expression {
    pub node: u32,
    pub kind: u8,
    pub storage: u32,
    pub constraint: u32,
    #[serde(rename = "type")]
    pub type_kind: u8,
    pub size: i32,
    pub payload0: u32,
    pub payload1: u32,
    pub name: Option<String>,
    pub left: Option<Box<Expression>>,
    pub right: Option<Box<Expression>>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Contribution {
    pub site: u32,
    pub slot: usize,
    pub symbol: u32,
    pub weight: i32,
    pub before: i32,
    pub after: i32,
    pub node: u32,
    pub scope_line: u32,
    pub scope: Vec<Scope>,
    // Cache wrapping occurs before pressure analysis. In this expression tree,
    // the raw constraint word still contains the preparation cache index.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cached_expression: Option<Expression>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache_count: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache_used: Option<usize>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PressureContribution {
    pub caller: u32,
    pub live: u32,
    pub pressure: u32,
    pub slot: usize,
    pub symbol: u32,
    pub name: String,
    pub before: u32,
    pub after: u32,
    pub statement: Option<u32>,
    pub kind: Option<u8>,
    pub line: Option<u32>,
    pub target: Option<String>,
    pub target_kind: Option<u8>,
    pub target_word: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub condition_expression: Option<Expression>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Normalization {
    pub symbol: u32,
    pub raw: i32,
    pub normalized: i32,
    pub flags: u32,
    pub kind: u8,
    #[serde(rename = "type")]
    pub type_kind: u8,
    pub size: i32,
    pub depth: u8,
    pub proc_depth: u8,
    pub name_byte: u8,
}
impl Normalization {
    fn address(&self) -> bool {
        self.flags & 32 != 0
            || (self.kind as i8 <= 1
                && self.type_kind as i8 > 11
                && self.size >= 0
                && (self.type_kind != 12 || self.size > 4 || self.size == 3)
                && (!matches!(self.type_kind, 14..=16) || self.flags & 2 != 0))
    }
    fn score(&self) -> i32 {
        if self.address() {
            if self.raw == 0 {
                return 0;
            }
            let score = (self.raw
                >> if self.depth as i8 > 0 && self.depth == self.proc_depth {
                    2
                } else {
                    1
                })
            .wrapping_sub(767);
            if score == 0 { -1 } else { score }
        } else if self.name_byte <= 1 {
            self.raw.wrapping_mul(2)
        } else {
            self.raw
        }
    }
    pub fn minimum_raw(&self, target: i32) -> Option<i64> {
        if target <= 0 {
            return None;
        }
        Some(if self.address() {
            (target as i64 + 767)
                * if self.depth as i8 > 0 && self.depth == self.proc_depth {
                    4
                } else {
                    2
                }
        } else if self.name_byte <= 1 {
            (target as i64 + 1) / 2
        } else {
            target as i64
        })
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Candidate {
    pub slot: usize,
    pub name: String,
    pub score: i32,
    pub conflict: u32,
    pub reg: u32,
    pub constraint: u32,
    pub preferred: u32,
    pub flags: u32,
    pub kind: u8,
    #[serde(rename = "type")]
    pub type_kind: u8,
    pub size: i32,
    #[serde(default)]
    pub alignment: u8,
    #[serde(default)]
    pub location: i32,
    pub symbol: u32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Parameter {
    pub slot: usize,
    pub symbol: u32,
    pub code: u32,
    pub offset: i32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Config {
    pub pool: u32,
    pub enabled: u32,
    pub byte: u32,
    pub mode: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "UPPERCASE")]
pub enum Stage {
    Param,
    Select,
    Choice,
    Evict,
    Assign,
    End,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Decision {
    pub stage: Stage,
    pub allocated: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub slot: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub score: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub constraint: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reg: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub free: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub allowed: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub type_mask: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub evicted: Option<u32>,
}
impl Decision {
    fn new(stage: Stage, s: Option<&Candidate>, allocated: u32) -> Self {
        Self {
            stage,
            allocated,
            slot: s.map(|s| s.slot),
            name: s.map(|s| s.name.clone()),
            score: s.map(|s| s.score),
            constraint: s.map(|s| s.constraint),
            reg: None,
            free: None,
            allowed: None,
            type_mask: None,
            evicted: None,
        }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Procedure {
    pub name: String,
    pub before: Vec<Candidate>,
    pub after: Vec<Candidate>,
    pub parameters: Vec<Parameter>,
    pub config: Config,
    pub decisions: Vec<Decision>,
    pub normalizations: Vec<Normalization>,
    pub contributions: Vec<Contribution>,
    pub pressures: Vec<PressureContribution>,
    pub exception_removals: Vec<ExceptionRemoval>,
    pub call_results: Vec<CallResult>,
    pub try_setups: Vec<TrySetup>,
    pub implicit_setups: Vec<ImplicitSetup>,
    pub calls: Vec<super::arguments::Call>,
}
pub fn decode(bytes: &[u8]) -> Result<Vec<Record>> {
    std::str::from_utf8(bytes)?
        .lines()
        .enumerate()
        .map(|(i, line)| {
            let r: Record = serde_json::from_str(line)
                .with_context(|| format!("Invalid trace record {}", i + 1))?;
            ensure!(r.version == 1, "Unsupported trace schema {}", r.version);
            Ok(r)
        })
        .collect()
}
pub fn verify(records: &[Record], expected: &str) -> Result<Procedure> {
    let (
        mut before,
        mut after,
        mut parameters,
        mut decisions,
        mut normalizations,
        mut contributions,
    ) = (vec![], vec![], vec![], vec![], vec![], vec![]);
    let mut scores: BTreeMap<u32, i32> = BTreeMap::new();
    let mut pressures = Vec::new();
    let mut exception_removals = Vec::new();
    let mut call_results = Vec::new();
    let mut try_setups = Vec::new();
    let mut implicit_setups = Vec::new();
    let mut owners = BTreeMap::new();
    let (mut started, mut ended, mut cutoff) = (false, false, false);
    let (mut config, mut parameter_count, mut phase) = (None, None, String::new());
    let (mut count, mut depth) = (0, 0);
    for (index, r) in records.iter().enumerate() {
        ensure!(
            r.version == 1 && !ended,
            "Invalid version or records after compiler exit"
        );
        if let Event::Exit { status } = r.event {
            ensure!(status == 0, "Traced compiler failed: {status}");
            ended = true;
            continue;
        }
        if matches!(r.event, Event::Memory { .. }) {
            continue;
        }
        ensure!(
            r.procedure.eq_ignore_ascii_case(expected),
            "Unexpected trace procedure {}",
            r.procedure
        );
        match &r.event {
            Event::Prepare { proc_depth } => {
                ensure!(!started, "Duplicate prepare");
                started = true;
                depth = *proc_depth;
                phase = "raw".into();
            }
            Event::Reset {
                site,
                slot,
                symbol,
                previous_symbol,
                before: old,
                ..
            } => {
                ensure!(
                    phase == "raw" && *slot <= 127 && [0x4388F2, 0x4386BD, 0x421FDC].contains(site),
                    "Invalid candidate reset"
                );
                if let Some(previous) = owners.insert(*slot, *symbol) {
                    ensure!(
                        *slot == 127
                            && previous == *previous_symbol
                            && scores.get(&previous) == Some(old),
                        "Inconsistent overflow reset"
                    );
                    scores.remove(&previous);
                }
                ensure!(
                    scores.insert(*symbol, 0).is_none(),
                    "Duplicate registered symbol"
                );
            }
            Event::Score(s) => {
                let late = [0x43406D, 0x4340C4, 0x434158].contains(&s.site);
                ensure!(
                    (late && phase == "normalized") || (!late && phase == "raw"),
                    "Score update in wrong phase"
                );
                ensure!(
                    [
                        0x43893F, 0x438DDA, 0x4382E3, 0x42212E, 0x422296, 0x439BB5, 0x42208A,
                        0x43406D, 0x4340C4, 0x434158
                    ]
                    .contains(&s.site),
                    "Unknown scoring instruction"
                );
                if ![0x43893F, 0x438DDA, 0x4382E3, 0x42212E, 0x422296].contains(&s.site) {
                    ensure!(s.weight == 256, "Invalid constant bonus");
                }
                ensure!(
                    scores.get(&s.symbol) == Some(&s.before)
                        && s.after == s.before.wrapping_add(s.weight),
                    "Score discontinuity at record {index}"
                );
                if !late {
                    ensure!(
                        owners.get(&s.slot) == Some(&s.symbol),
                        "Score owner changed"
                    );
                }
                scores.insert(s.symbol, s.after);
                contributions.push(s.clone());
            }
            Event::Normalize(n) => {
                ensure!(
                    matches!(phase.as_str(), "raw" | "normalized")
                        && !cutoff
                        && n.proc_depth == depth,
                    "Normalization phase/depth mismatch"
                );
                ensure!(
                    scores.get(&n.symbol) == Some(&n.raw) && n.score() == n.normalized,
                    "Normalization mismatch for {:#x}",
                    n.symbol
                );
                ensure!(
                    !normalizations
                        .iter()
                        .any(|x: &Normalization| x.symbol == n.symbol),
                    "Duplicate normalization"
                );
                scores.insert(n.symbol, n.normalized);
                normalizations.push(n.clone());
                phase = "normalized".into();
            }
            Event::Cutoff {
                count: n,
                symbol,
                before: old,
            } => {
                ensure!(
                    !cutoff && *n == normalizations.len() && *n >= 31,
                    "Invalid cutoff"
                );
                let mut order = normalizations.clone();
                order.sort_by_key(|n| std::cmp::Reverse(n.normalized));
                if let Some(owner) = order.get(31) {
                    ensure!(
                        owner.symbol == *symbol && owner.normalized == *old,
                        "Cutoff owner mismatch"
                    );
                    scores.insert(*symbol, -1);
                }
                cutoff = true;
            }
            Event::Table {
                phase: p, count: n, ..
            } => {
                ensure!(*n <= 31, "Invalid allocator table size");
                if p == "BEFORE" {
                    ensure!(
                        (phase == "normalized" || (phase == "raw" && *n == 0))
                            && *n == normalizations.len().min(31)
                            && (normalizations.len() < 31 || cutoff),
                        "Incomplete score phase"
                    );
                    count = *n;
                    ensure!(
                        normalizations.len() == owners.len().min(127),
                        "Missing normalization"
                    );
                } else {
                    ensure!(
                        p == "AFTER" && phase == "BEFORE" && *n == count,
                        "Invalid allocator boundary"
                    );
                }
                phase = p.clone();
            }
            Event::Candidate { phase: p, value: c } => {
                ensure!(p == &phase, "Candidate outside table");
                let dest = if p == "BEFORE" {
                    &mut before
                } else {
                    &mut after
                };
                ensure!(
                    c.slot == dest.len() && c.slot < count,
                    "Invalid candidate order"
                );
                if p == "BEFORE" {
                    ensure!(
                        scores.get(&c.symbol) == Some(&c.score),
                        "Allocator score mismatch"
                    );
                }
                dest.push(c.clone());
            }
            Event::Parameter(p) => parameters.push(p.clone()),
            Event::Parameters { count } => {
                ensure!(
                    parameter_count.replace(*count).is_none(),
                    "Duplicate parameter boundary"
                );
            }
            Event::Allocation(c) => {
                ensure!(
                    config.replace(c.clone()).is_none(),
                    "Duplicate allocator configuration"
                );
            }
            Event::Decision(d) => decisions.push(d.clone()),
            Event::Pressure(p) => pressures.push(p.clone()),
            Event::ExceptionRemoval(e) => {
                ensure!(phase == "AFTER", "Exception removal outside emission");
                exception_removals.push(e.clone());
            }
            Event::CallResult(e) => call_results.push(e.clone()),
            Event::Memory { .. } => {}
            Event::TrySetup(e) => {
                ensure!(phase == "AFTER", "Try setup outside emission");
                try_setups.push(e.clone());
            }
            Event::ImplicitSetup(e) => {
                ensure!(phase == "AFTER", "Implicit setup outside emission");
                implicit_setups.push(e.clone());
            }
            Event::CallIr { .. } => ensure!(phase == "raw", "Call IR outside preparation"),
            Event::ArgCall { .. }
            | Event::ArgInsert { .. }
            | Event::ArgSort { .. }
            | Event::ArgOrder { .. }
            | Event::ArgEmit { .. } => {
                ensure!(phase == "AFTER", "Argument lowering outside emission")
            }
            Event::Exit { .. } => unreachable!(),
        }
    }
    ensure!(
        started
            && ended
            && phase == "AFTER"
            && before.len() == count
            && after.len() == count
            && parameter_count == Some(parameters.len()),
        "Incomplete trace; no diagnosis produced"
    );
    let mut order = normalizations.clone();
    order.sort_by_key(|n| std::cmp::Reverse(n.normalized));
    ensure!(
        before
            .iter()
            .map(|s| s.symbol)
            .eq(order.iter().take(count).map(|n| n.symbol)),
        "Stable score sort mismatch"
    );
    let calls = super::arguments::verify(records)?;
    let p = Procedure {
        name: expected.into(),
        before,
        after,
        parameters,
        config: config.context("No allocator configuration")?,
        decisions,
        normalizations,
        contributions,
        pressures,
        exception_removals,
        call_results,
        try_setups,
        implicit_setups,
        calls,
    };
    let (result, events) = simulate(&p)?;
    ensure!(
        events == p.decisions,
        "Allocation decision replay differs: {:?}",
        events.iter().zip(&p.decisions).position(|(a, b)| a != b)
    );
    for (a, b) in result.iter().zip(&p.after) {
        ensure!(
            a.symbol == b.symbol
                && a.score == b.score
                && a.reg == b.reg
                && (a.flags ^ b.flags) & 8 == 0,
            "Final allocation differs for {}",
            a.name
        );
    }
    Ok(p)
}
fn compatible(pressure: u32, free: u32, c: &Config) -> u32 {
    let pressure = pressure | if c.mode & 2 != 0 { 0x2000 } else { 0 };
    if pressure == 0 {
        return c.enabled;
    }
    if free.count_ones() <= ((pressure & 0x3C0) >> 6).count_ones() || free & !(pressure >> 10) == 0
    {
        return 0;
    }
    let mut result = c.enabled & !(pressure >> 10);
    let demand = (pressure & 0x3C).count_ones();
    if demand > 0 && demand >= (c.byte & free).count_ones() {
        result &= !c.byte;
    }
    result
}
fn available(slots: &[Candidate], live: u32, pool: u32) -> u32 {
    pool - slots
        .iter()
        .filter(|s| live & (1 << s.slot) != 0)
        .fold(0, |a, s| a | s.reg)
}
pub fn simulate(p: &Procedure) -> Result<(Vec<Candidate>, Vec<Decision>)> {
    let mut slots = p.before.clone();
    let c = &p.config;
    let mut allocated = 0;
    let mut events = vec![];
    let mut free = c.enabled & if c.mode & 2 != 0 { !8 } else { 255 };
    for arg in &p.parameters {
        let Some(s) = slots.get_mut(arg.slot) else {
            continue;
        };
        ensure!(
            arg.symbol == s.symbol && arg.code < 128,
            "Invalid incoming parameter"
        );
        s.preferred = arg.code;
        if arg.code <= 7 {
            let reg = 1 << arg.code;
            if s.flags & 0x38 == 0 && reg & compatible(s.constraint, free, c) != 0 {
                allocated |= 1 << s.slot;
                let mut e = Decision::new(Stage::Param, Some(s), allocated);
                e.reg = Some(reg);
                events.push(e);
                s.reg = reg;
                s.flags |= 8;
                free -= reg;
            }
        } else if s.score <= 256 {
            s.score = -1;
        }
    }
    for _ in 0..10000 {
        let eligible = |s: &&Candidate| s.score > 0 && s.flags & 8 == 0;
        let first = slots
            .iter()
            .take(if c.mode & 2 != 0 { 2 } else { 3 })
            .find(eligible)
            .map(|s| s.slot);
        let index = first.or_else(|| {
            if c.mode & 2 != 0 {
                None
            } else {
                slots
                    .iter()
                    .filter(eligible)
                    .max_by_key(|s| (s.constraint & 0x3C0, std::cmp::Reverse(s.slot)))
                    .map(|s| s.slot)
            }
        });
        let Some(i) = index else {
            events.push(Decision::new(Stage::End, None, allocated));
            return Ok((slots, events));
        };
        events.push(Decision::new(Stage::Select, Some(&slots[i]), allocated));
        let mut allowed = c.enabled;
        let s = &mut slots[i];
        if s.flags & 32 == 0 && s.kind <= 1 {
            let (kind, size) = (s.type_kind, s.size);
            if kind <= 5 {
                if size == 1 {
                    allowed &= c.byte;
                }
            } else if kind <= 9 {
                if size > 4 {
                    s.score = -1;
                    continue;
                }
            } else if size >= 0 {
                if matches!(kind, 10 | 11) || (kind == 12 && (size > 4 || size == 3)) {
                    s.score = -1;
                    continue;
                }
                if kind == 12 {
                    if size == 1 {
                        allowed &= c.byte;
                    }
                } else if s.flags & 2 != 0 || !matches!(kind, 14..=16) {
                    s.flags |= 32;
                }
            }
        }
        let s = &slots[i];
        free = available(&slots, allocated & s.conflict, c.pool);
        let mut permitted = free & compatible(s.constraint, free, c);
        if s.kind >= 1 && s.preferred <= 7 {
            allowed &= !((1 << s.preferred) - 1);
        }
        let mut e = Decision::new(Stage::Choice, Some(s), allocated);
        e.free = Some(free);
        e.allowed = Some(permitted);
        e.type_mask = Some(allowed);
        events.push(e);
        if permitted & allowed == 0 {
            let mut victim = 0;
            for j in (0..slots.len()).rev() {
                let (s, v) = (&slots[i], &slots[j]);
                let remaining = allocated & !(1 << j);
                free = available(&slots, s.conflict & remaining, c.pool);
                let freed = free & allowed & compatible(s.constraint, free, c);
                if freed == 0 {
                    continue;
                }
                let mut retry = false;
                if allowed & !c.byte == 0 && c.byte & v.reg != 0 && v.size > 1 {
                    free = available(&slots, v.conflict & remaining, c.pool);
                    retry =
                        !(freed & freed.wrapping_neg()) & free & compatible(v.constraint, free, c)
                            != 0;
                }
                if retry || j > i {
                    let v = &mut slots[j];
                    v.flags &= !8;
                    v.reg = 0;
                    if !retry {
                        v.score = -1;
                    }
                    victim = 1 << j;
                    break;
                }
            }
            let mut e = Decision::new(Stage::Evict, Some(&slots[i]), allocated);
            e.evicted = Some(victim);
            events.push(e);
            if victim == 0 {
                slots[i].score = -1;
                continue;
            }
            allocated -= victim;
            free = available(&slots, allocated & slots[i].conflict, c.pool);
            permitted = free & compatible(slots[i].constraint, free, c);
            ensure!(
                permitted & allowed != 0,
                "Eviction failed to release a register"
            );
        }
        let reg = permitted & allowed;
        let reg = reg & reg.wrapping_neg();
        let mut e = Decision::new(Stage::Assign, Some(&slots[i]), allocated);
        e.reg = Some(reg);
        events.push(e);
        slots[i].reg = reg;
        slots[i].flags |= 8;
        allocated |= 1 << i;
    }
    bail!("Allocator replay did not converge")
}
pub const REGISTERS: [&str; 8] = ["eax", "edx", "ecx", "ebx", "esi", "edi", "ebp", "esp"];
pub fn register(mask: u32) -> String {
    if mask == 0 {
        "stack".into()
    } else {
        REGISTERS
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, s)| *s)
            .collect::<Vec<_>>()
            .join("|")
    }
}
