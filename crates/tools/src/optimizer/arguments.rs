//! Reproduce register-argument insertion, suffix constraints and consumption.
use super::model::{Event, Expression, Record};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Argument {
    pub mask: u32,
    pub priority: u32,
    pub insertion_free: u32,
    pub source_index: usize,
    pub expression: Expression,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Call {
    pub group: u32,
    pub target: Option<String>,
    pub line: Option<u32>,
    pub entries: Vec<Argument>,
    pub suffixes: Vec<u32>,
    pub order: Vec<u32>,
    pub emission: Vec<u32>,
    pub emission_free: Vec<u32>,
    #[serde(skip)]
    count: Option<usize>,
}
pub fn verify(records: &[Record]) -> Result<Vec<Call>> {
    let mut sources = BTreeMap::new();
    let mut calls: BTreeMap<u32, Call> = BTreeMap::new();
    for record in records {
        match &record.event {
            Event::CallIr {
                arguments,
                line,
                target,
            } => {
                sources.insert(*arguments, (*line, target.clone()));
            }
            Event::ArgCall {
                group, arguments, ..
            } => {
                let source = sources.get(arguments);
                ensure!(
                    calls
                        .insert(
                            *group,
                            Call {
                                group: *group,
                                target: source.map(|s| s.1.clone()),
                                line: source.map(|s| s.0),
                                entries: vec![],
                                suffixes: vec![],
                                order: vec![],
                                emission: vec![],
                                emission_free: vec![],
                                count: None
                            }
                        )
                        .is_none(),
                    "Duplicate argument group"
                );
            }
            Event::ArgInsert {
                group,
                index,
                mask,
                priority,
                free,
                expression,
            } => {
                let c = calls.get_mut(group).context("Argument before call group")?;
                ensure!(
                    c.count.is_none() && *index == c.entries.len() && *index < 4,
                    "Invalid argument insertion"
                );
                let mut i = c.entries.len();
                while i > 0
                    && (*priority > c.entries[i - 1].priority
                        || (*priority == c.entries[i - 1].priority && mask & free != 0))
                {
                    i -= 1;
                }
                c.entries.insert(
                    i,
                    Argument {
                        mask: *mask,
                        priority: *priority,
                        insertion_free: *free,
                        source_index: *index,
                        expression: expression.clone(),
                    },
                );
            }
            Event::ArgSort { group, count } => {
                let c = calls.get_mut(group).context("Sort before call group")?;
                ensure!(
                    c.count.replace(*count).is_none() && *count == c.entries.len(),
                    "Incomplete argument table"
                );
                c.suffixes = vec![0; *count];
                let mut suffix = 0;
                for i in (0..*count).rev() {
                    suffix |= c.entries[i].priority;
                    c.suffixes[i] = suffix;
                }
            }
            Event::ArgOrder {
                group,
                index,
                mask,
                suffix,
                expression,
            } => {
                let c = calls.get_mut(group).context("Order before call group")?;
                ensure!(
                    c.count.is_some() && *index == c.order.len(),
                    "Invalid argument order"
                );
                let e = c
                    .entries
                    .get(*index)
                    .context("Argument order outside table")?;
                ensure!(
                    e.expression.node == expression.node
                        && e.mask == *mask
                        && c.suffixes[*index] == *suffix,
                    "Argument sort replay disagrees"
                );
                c.order.push(expression.node);
            }
            Event::ArgEmit {
                group,
                index,
                mask,
                suffix,
                remaining,
                expression,
                free,
            } => {
                let c = calls.get_mut(group).context("Emission before call group")?;
                ensure!(
                    c.count == Some(c.order.len()) && *index == c.emission.len(),
                    "Invalid argument consumption"
                );
                let e = c
                    .entries
                    .get(*index)
                    .context("Argument emission outside table")?;
                ensure!(
                    e.expression.node == expression.node
                        && e.mask == *mask
                        && c.suffixes[*index] == *suffix
                        && c.suffixes.get(index + 1).copied().unwrap_or(0) == *remaining,
                    "Argument consumption replay disagrees"
                );
                c.emission.push(expression.node);
                c.emission_free.push(*free);
            }
            _ => (),
        }
    }
    ensure!(
        calls
            .values()
            .all(|c| c.count == Some(c.order.len()) && c.count == Some(c.emission.len())),
        "Incomplete argument lowering trace"
    );
    Ok(calls.into_values().collect())
}
/// Replay the same declaration-order insertions with the post-stack-argument free
/// mask. This changes neither argument types nor ABI target registers.
pub fn delayed_order(call: &Call) -> Option<Vec<u32>> {
    let free = *call.emission_free.first()?;
    let mut source = call.entries.iter().collect::<Vec<_>>();
    source.sort_by_key(|e| e.source_index);
    let mut table: Vec<&Argument> = vec![];
    for e in source {
        let mut i = table.len();
        while i > 0
            && (e.priority > table[i - 1].priority
                || (e.priority == table[i - 1].priority && e.mask & free != 0))
        {
            i -= 1;
        }
        table.insert(i, e);
    }
    Some(table.iter().map(|e| e.mask).collect())
}
pub fn expression(e: &Expression) -> String {
    if let Some(name) = &e.name {
        return name.clone();
    }
    let child = |n: &Option<Box<Expression>>| {
        n.as_ref()
            .map(|e| expression(e))
            .unwrap_or_else(|| "?".into())
    };
    match e.kind {
        0x19 => format!("{}", e.payload0 as i32),
        0x1e => format!("address({})", child(&e.left)),
        0x1a | 0x1b | 0x1d => format!("{}+{:#x}", child(&e.right), e.payload0),
        0xb5 => format!("cache({})", child(&e.right)),
        0xa9 => format!("convert({})", child(&e.left)),
        0x27 => format!("({}+{})", child(&e.left), child(&e.right)),
        0x28 => format!("({}-{})", child(&e.left), child(&e.right)),
        _ => format!("IR kind {:#x} at {:#x}", e.kind, e.node),
    }
}
