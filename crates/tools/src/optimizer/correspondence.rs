//! Locate changes without letting displaced frame slots obscure the whole body.
//! This is an inspection view; exactness still comes from the ordinary matcher.
use pasmatch::matching::{Function, matching_blocks};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Default, Serialize, Deserialize)]
pub struct Correspondence {
    pub paired: usize,
    pub frame_slots: Vec<FrameSlot>,
    pub changes: Vec<Change>,
}
#[derive(Serialize, Deserialize)]
pub struct FrameSlot {
    pub native: i64,
    pub rebuilt: i64,
    pub uses: usize,
}
#[derive(Serialize, Deserialize)]
pub struct Change {
    pub original: Vec<String>,
    pub rebuilt: Vec<String>,
    pub following: Option<String>,
}
fn frame_slot(token: &Value) -> Option<i64> {
    (token[0] == "mem" && token[3] == "ebp" && token[4] == "")
        .then(|| token[6].as_i64())
        .flatten()
        .filter(|offset| *offset < 0)
}
fn shape(token: &Value) -> Value {
    if frame_slot(token).is_some() {
        let mut token = token.clone();
        token[6] = Value::String("frame slot".into());
        token
    } else if let Some(items) = token.as_array() {
        Value::Array(items.iter().map(shape).collect())
    } else if token.as_str().is_some_and(|s| s.starts_with("local:")) {
        Value::String("local target".into())
    } else {
        token.clone()
    }
}
pub fn inspect(a: &Function, b: &Function) -> Correspondence {
    // Registers, field offsets, external identities and scalar constants remain
    // distinct. Only local branch identities and EBP local displacements relax.
    let keys = |f: &Function| {
        f.instructions
            .iter()
            .map(|i| shape(&i.token))
            .collect::<Vec<_>>()
    };
    let mut result = Correspondence::default();
    let mut slots = BTreeMap::<(i64, i64), usize>::new();
    let (mut left, mut right) = (0, 0);
    for (i, j, count) in matching_blocks(&keys(a), &keys(b)) {
        if i > left || j > right {
            let lines = |f: &Function, start, end| {
                f.instructions[start..end]
                    .iter()
                    .map(|i| format!("{:#x} {}", i.address, i.diagnostic_text()))
                    .collect()
            };
            result.changes.push(Change {
                original: lines(a, left, i),
                rebuilt: lines(b, right, j),
                following: a
                    .instructions
                    .get(i)
                    .map(|i| format!("{:#x} {}", i.address, i.diagnostic_text())),
            });
        }
        for (a, b) in a.instructions[i..i + count]
            .iter()
            .zip(&b.instructions[j..j + count])
        {
            if let (Some(a), Some(b)) = (a.token.as_array(), b.token.as_array()) {
                for (a, b) in a.iter().zip(b) {
                    if let (Some(a), Some(b)) = (frame_slot(a), frame_slot(b)) {
                        *slots.entry((a, b)).or_default() += 1;
                    }
                }
            }
        }
        result.paired += count;
        left = i + count;
        right = j + count;
    }
    result.frame_slots = slots
        .into_iter()
        .map(|((native, rebuilt), uses)| FrameSlot {
            native,
            rebuilt,
            uses,
        })
        .collect();
    result
}
