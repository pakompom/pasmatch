use super::*;
use matching::symbols::Symbols;
use pasmatch::{
    matching,
    native::{image::Image, x86::Decoder},
};

#[test]
fn condition_pressure_expression_survives_trace_artifact_round_trip() -> Result<()> {
    let mut input = serde_json::json!({
        "version": 1, "event": "pressure", "procedure": "Probe",
        "caller": 0x433469, "live": 3, "pressure": 0x1fc7,
        "slot": 1, "symbol": 256, "name": "ItemIndex",
        "before": 0x1c47, "after": 0x1fc7,
        "statement": 512, "kind": 182, "line": 7,
        "condition_expression": {
            "node": 512, "kind": 182, "storage": 0,
            "constraint": 0x1fc7, "type": 1, "size": 1,
            "payload0": 528, "payload1": 0,
            "name": null, "right": null,
            "left": {
                "node": 528, "kind": 0x72, "storage": 44,
                "constraint": 0x1fc7, "type": 1, "size": 1,
                "payload0": 544, "payload1": 560,
                "name": null, "left": null, "right": null
            }
        }
    });
    let records = model::decode(&serde_json::to_vec(&input)?)?;
    let stored = serde_json::to_value(&records)?;
    assert_eq!(
        stored[0]["condition_expression"],
        input["condition_expression"]
    );
    // Existing journals remain readable when the optional observation is absent.
    input
        .as_object_mut()
        .unwrap()
        .remove("condition_expression");
    let records = model::decode(&serde_json::to_vec(&input)?)?;
    assert!(
        serde_json::to_value(&records)?[0]
            .get("condition_expression")
            .is_none()
    );
    Ok(())
}

#[test]
fn cached_trace_inputs_restore_on_success_and_failure() -> Result<()> {
    let root = std::env::temp_dir().join(format!("trace-cached-sources-{}", std::process::id()));
    if root.exists() {
        fs::remove_dir_all(&root)?;
    }
    fs::create_dir_all(&root)?;
    fs::write(
        root.join("Types.pas"),
        "unit Types; interface implementation end.",
    )?;
    fs::write(root.join("Types.dcu"), b"accepted DCU")?;
    {
        let mut held = CachedUnitSources::hold(&root, &["Types"], "Caller")?;
        assert!(!root.join("Types.pas").exists());
        assert_eq!(fs::read(root.join("Types.dcu"))?, b"accepted DCU");
        held.restore()?;
    }
    assert!(root.join("Types.pas").exists());
    // A partial hold must unwind too, without deleting/recompiling the DCU.
    assert!(CachedUnitSources::hold(&root, &["Types", "Missing"], "Caller").is_err());
    assert!(root.join("Types.pas").exists());
    assert!(CachedUnitSources::hold(&root, &["Types"], "types").is_err());
    assert!(root.join("Types.pas").exists());
    assert_eq!(fs::read(root.join("Types.dcu"))?, b"accepted DCU");
    fs::remove_dir_all(&root)?;
    Ok(())
}

// Authored test journals: addresses and names are arbitrary except for the D7
// hook sites, which are part of the trace protocol. Expected allocations and
// queue orders are specified here, never obtained from the replay under test.
fn records(events: Vec<Value>) -> Vec<model::Record> {
    events
        .into_iter()
        .map(|mut event| {
            event["version"] = json!(1);
            event["procedure"] = json!("Probe");
            serde_json::from_value(event).unwrap()
        })
        .collect()
}

fn candidate(slot: usize, name: &str, score: i32, size: u32) -> Value {
    json!({
        "slot":slot, "name":name, "score":score, "conflict":u32::MAX,
        "reg":0, "constraint":0, "preferred":255, "flags":0,
        "kind":0, "type":1, "size":size, "symbol":0x100 + slot,
    })
}

fn decision(stage: &str, candidate: &Value, allocated: u32, extra: Value) -> Value {
    let mut event = json!({
        "event":"decision", "stage":stage, "allocated":allocated,
        "slot":candidate["slot"], "name":candidate["name"],
        "score":candidate["score"], "constraint":candidate["constraint"],
    });
    event
        .as_object_mut()
        .unwrap()
        .extend(extra.as_object().unwrap().clone());
    event
}

fn assigned(candidate: &Value, reg: u32) -> Value {
    let mut candidate = candidate.clone();
    candidate["reg"] = json!(reg);
    candidate["flags"] = json!(8);
    candidate
}

fn trace(
    before: &[Value],
    after: &[Value],
    allocation: Value,
    decisions: Vec<Value>,
) -> Vec<Value> {
    let mut events = vec![json!({"event":"prepare", "proc_depth":1})];
    for c in before {
        events.extend([
            json!({"event":"reset", "site":0x4388f2, "slot":c["slot"],
                "symbol":c["symbol"], "previous_symbol":0, "before":0, "name":c["name"]}),
            json!({"event":"score", "site":0x43893f, "slot":c["slot"],
                "symbol":c["symbol"], "weight":c["score"], "before":0,
                "after":c["score"], "node":0x200, "scope_line":1, "scope":[]}),
        ]);
    }
    for c in before {
        events.push(json!({"event":"normalize", "symbol":c["symbol"],
            "raw":c["score"], "normalized":c["score"], "flags":0, "kind":0,
            "type":1, "size":c["size"], "depth":1, "proc_depth":1, "name_byte":2}));
    }
    if before.len() >= 31 {
        let last = before.last().unwrap();
        events.push(json!({"event":"cutoff", "count":before.len(),
            "symbol":last["symbol"], "before":last["score"]}));
    }
    let count = before.len().min(31);
    events.push(json!({"event":"table", "phase":"BEFORE", "count":count, "frame":0, "omit":0}));
    for c in before.iter().take(count) {
        let mut event = c.clone();
        event["event"] = json!("candidate");
        event["phase"] = json!("BEFORE");
        events.push(event);
    }
    events.push(json!({"event":"parameters", "count":0}));
    events.push(allocation);
    events.extend(decisions);
    events.push(json!({"event":"table", "phase":"AFTER", "count":count, "frame":0, "omit":0}));
    for c in after {
        let mut event = c.clone();
        event["event"] = json!("candidate");
        event["phase"] = json!("AFTER");
        events.push(event);
    }
    events.push(json!({"event":"exit", "status":0}));
    events
}

fn allocation(pool: u32, byte: u32) -> Value {
    json!({"event":"allocation", "pool":pool, "enabled":pool, "byte":byte, "mode":0})
}

fn single_candidate_trace() -> Vec<Value> {
    let c = candidate(0, "Value", 12, 4);
    trace(
        std::slice::from_ref(&c),
        &[assigned(&c, 1)],
        allocation(127, 15),
        vec![
            decision("SELECT", &c, 0, json!({})),
            decision(
                "CHOICE",
                &c,
                0,
                json!({"free":127, "allowed":127, "type_mask":127}),
            ),
            decision("ASSIGN", &c, 0, json!({"reg":1})),
            json!({"event":"decision", "stage":"END", "allocated":1}),
        ],
    )
}

#[test]
fn score_normalization_replays_named_unnamed_and_address_candidates() -> Result<()> {
    // Each case normalizes to 12. Address candidates in the current scope
    // divide by four before the 767 penalty; enclosing scopes divide by two.
    for (raw, flags, depth, name_byte) in [
        (12, 0, 1, 2),
        (6, 0, 1, 0),
        (3116, 32, 1, 2),
        (1558, 32, 0, 2),
    ] {
        let mut events = single_candidate_trace();
        for event in &mut events {
            match event["event"].as_str().unwrap() {
                "score" => {
                    event["weight"] = json!(raw);
                    event["after"] = json!(raw);
                }
                "normalize" => {
                    event["raw"] = json!(raw);
                    event["flags"] = json!(flags);
                    event["depth"] = json!(depth);
                    event["name_byte"] = json!(name_byte);
                }
                "candidate" => {
                    let allocated = if event["phase"] == "AFTER" { 8 } else { 0 };
                    event["flags"] = json!(flags | allocated);
                }
                _ => {}
            }
        }
        let mut r = records(events);
        let p = model::verify(&r, "Probe")?;
        assert_eq!(p.normalizations[0].minimum_raw(12), Some(raw));
        assert_eq!((p.after[0].score, p.after[0].reg), (12, 1));
        for event in &mut r {
            if let model::Event::Normalize(n) = &mut event.event {
                n.normalized += 1;
            }
        }
        assert!(model::verify(&r, "Probe").is_err());
    }
    Ok(())
}

fn address_expression(node: u32) -> Value {
    json!({"node":node, "kind":0x1e, "storage":0, "constraint":0,
        "type":1, "size":4, "payload0":0, "payload1":0,
        "name":null, "left":null, "right":null})
}

fn call_trace(later_free: bool) -> Vec<model::Record> {
    let mut events = single_candidate_trace();
    events.insert(
        1,
        json!({"event":"call_ir", "arguments":0x300, "line":2, "target":"Consume"}),
    );
    events.pop(); // Append lowering events before compiler exit.
    let free = if later_free { 0x7e } else { 0x6c };
    events.push(json!({"event":"arg_call", "group":1, "arguments":0x300, "free":free}));
    for (index, mask) in [1, 2].into_iter().enumerate() {
        events.push(json!({"event":"arg_insert", "group":1, "index":index,
            "mask":mask, "priority":0x40, "free":free, "expression":address_expression(mask)}));
    }
    events.push(json!({"event":"arg_sort", "group":1, "count":2}));
    let order = if later_free { [2, 1] } else { [1, 2] };
    for event in ["arg_order", "arg_emit"] {
        for (index, mask) in order.into_iter().enumerate() {
            events.push(json!({"event":event, "group":1, "index":index,
                "mask":mask, "suffix":0x40, "remaining":if index == 0 { 0x40 } else { 0 },
                "free":0x7e, "expression":address_expression(mask)}));
        }
    }
    events.push(json!({"event":"exit", "status":0}));
    records(events)
}

fn functions(left: &[u8], right: &[u8]) -> Result<(matching::Function, matching::Function)> {
    let native = Image::fixture(0x1000, left.to_vec(), vec![]);
    let rebuilt = Image::fixture(0x2000, right.to_vec(), vec![]);
    let mut symbols = Symbols {
        images: [&native, &rebuilt],
        evidence: Default::default(),
        linked: Default::default(),
        link_names: Default::default(),
        states: Default::default(),
        pending: vec![],
        short_comparisons: Default::default(),
        short_copies: Default::default(),
        literal_calls: Default::default(),
    };
    symbols.evidence.names.insert(0x3000, "Consume".into());
    symbols.linked.insert(0x4000, 0x3000);
    let decoder = Decoder::new()?;
    Ok((
        matching::function(
            0,
            0x1000,
            &[(0x1000, 0x1000 + left.len() as u32)],
            &symbols,
            &decoder,
            true,
        )?,
        matching::function(
            1,
            0x2000,
            &[(0x2000, 0x2000 + right.len() as u32)],
            &symbols,
            &decoder,
            true,
        )?,
    ))
}

fn call_bodies() -> Result<(matching::Function, matching::Function)> {
    // Two independent stack addresses followed by a call. The native order is
    // EDX, EAX; the rebuilt order is EAX, EDX. Each call targets Consume.
    functions(
        &[
            0x8d, 0x54, 0x24, 8, 0x8d, 0x44, 0x24, 4, 0xe8, 0xf3, 0x1f, 0, 0, 0xc3,
        ],
        &[
            0x8d, 0x44, 0x24, 4, 0x8d, 0x54, 0x24, 8, 0xe8, 0xf3, 0x1f, 0, 0, 0xc3,
        ],
    )
}

#[test]
fn argument_trace_explains_declaration_order_without_changing_abi_registers() -> Result<()> {
    let p = model::verify(&call_trace(false), "Probe")?;
    let c = &p.calls[0];
    assert_eq!(c.entries.iter().map(|e| e.mask).collect::<Vec<_>>(), [1, 2]);
    assert_eq!(arguments::delayed_order(c), Some(vec![2, 1]));
    let corrected = model::verify(&call_trace(true), "Probe")?;
    assert_eq!(
        corrected.calls[0]
            .entries
            .iter()
            .map(|e| e.mask)
            .collect::<Vec<_>>(),
        [2, 1]
    );
    let (a, b) = call_bodies()?;
    let comparison = matching::compare(&p.name, &a, &b);
    assert!(comparison.unresolved.is_empty());
    let report = native::diagnose(&p, &a, &b, &comparison, "")?;
    assert!(!report.exact && report.register_mapping.is_empty());
    assert!(report.call.unwrap().declaration_order_hint.is_some());
    Ok(())
}

#[test]
fn byte_register_eviction_requeues_a_wider_value() -> Result<()> {
    let wide = candidate(0, "Wide", 64, 4);
    let byte = candidate(1, "Byte", 32, 1);
    // Only EAX and ESI are available. Wide first takes EAX; Byte needs its byte
    // view, so Wide is evicted without losing its score and retried in ESI.
    let events = trace(
        &[wide.clone(), byte.clone()],
        &[assigned(&wide, 16), assigned(&byte, 1)],
        allocation(17, 1),
        vec![
            decision("SELECT", &wide, 0, json!({})),
            decision(
                "CHOICE",
                &wide,
                0,
                json!({"free":17, "allowed":17, "type_mask":17}),
            ),
            decision("ASSIGN", &wide, 0, json!({"reg":1})),
            decision("SELECT", &byte, 1, json!({})),
            decision(
                "CHOICE",
                &byte,
                1,
                json!({"free":16, "allowed":16, "type_mask":1}),
            ),
            decision("EVICT", &byte, 1, json!({"evicted":1})),
            decision("ASSIGN", &byte, 0, json!({"reg":1})),
            decision("SELECT", &wide, 2, json!({})),
            decision(
                "CHOICE",
                &wide,
                2,
                json!({"free":16, "allowed":16, "type_mask":17}),
            ),
            decision("ASSIGN", &wide, 2, json!({"reg":16})),
            json!({"event":"decision", "stage":"END", "allocated":3}),
        ],
    );
    let r = records(events);
    let p = model::verify(&r, "Probe")?;
    assert_eq!(
        (p.after[0].reg, p.after[0].score, p.after[1].reg),
        (16, 64, 1)
    );
    let mut changed = r;
    for event in &mut changed {
        if let model::Event::Decision(d) = &mut event.event
            && d.stage == model::Stage::Evict
        {
            d.evicted = Some(0);
        }
    }
    assert!(model::verify(&changed, "Probe").is_err());
    Ok(())
}

#[test]
fn candidate_cutoff_and_stable_ties_are_verified() -> Result<()> {
    for count in [0, 30, 31, 32] {
        // Nonpositive scores leave all candidates on the stack; identical
        // scores make the input order the only tie breaker at the cutoff.
        let before = (0..count)
            .map(|slot| candidate(slot, "Unused", -2, 4))
            .collect::<Vec<_>>();
        let after = &before[..count.min(31)];
        let r = records(trace(
            &before,
            after,
            allocation(127, 15),
            vec![json!({"event":"decision", "stage":"END", "allocated":0})],
        ));
        assert_eq!(model::verify(&r, "Probe")?.before.len(), count.min(31));
        if count >= 31 {
            let without_cutoff = r
                .iter()
                .filter(|r| !matches!(r.event, model::Event::Cutoff { .. }))
                .cloned()
                .collect::<Vec<_>>();
            assert!(model::verify(&without_cutoff, "Probe").is_err());
        }
        if count == 32 {
            let mut wrong_owner = r.clone();
            for event in &mut wrong_owner {
                if let model::Event::Cutoff { symbol, .. } = &mut event.event {
                    *symbol = 0x100;
                }
            }
            assert!(model::verify(&wrong_owner, "Probe").is_err());
            let mut wrong_tie = r;
            let mut normalizations = wrong_tie
                .iter_mut()
                .filter(|r| matches!(r.event, model::Event::Normalize(_)));
            std::mem::swap(
                &mut normalizations.next().unwrap().event,
                &mut normalizations.next().unwrap().event,
            );
            assert!(model::verify(&wrong_tie, "Probe").is_err());
        }
    }
    Ok(())
}

#[test]
fn incomplete_or_altered_observations_are_rejected() {
    let original = call_trace(false);
    for missing in [
        "exit",
        "score",
        "normalize",
        "decision",
        "arg_insert",
        "arg_order",
        "arg_emit",
    ] {
        let mut r = original.clone();
        let i = r
            .iter()
            .position(|r| serde_json::to_value(r).unwrap()["event"] == missing)
            .unwrap();
        r.remove(i);
        assert!(model::verify(&r, "Probe").is_err(), "Missing {missing}");
    }
    let mut changed = original.clone();
    changed[0].version = 99;
    assert!(model::verify(&changed, "Probe").is_err());
    let mut changed = original.clone();
    for r in &mut changed {
        if let model::Event::ArgInsert { free, .. } = &mut r.event {
            *free = 0x7e;
        }
    }
    assert!(model::verify(&changed, "Probe").is_err());
    assert!(model::verify(&original, "AnotherRoutine").is_err());
    let journal = original
        .iter()
        .map(|r| serde_json::to_string(r).unwrap())
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(
        model::decode(journal.as_bytes()).unwrap().len(),
        original.len()
    );
    assert!(model::decode(b"{bad json}\n").is_err());
}

#[test]
fn a_similar_call_is_not_a_declaration_order_diagnosis() -> Result<()> {
    let mut p = model::verify(&call_trace(false), "Probe")?;
    let (a, b) = call_bodies()?;
    let comparison = matching::compare(&p.name, &a, &b);
    p.calls[0].emission_free[0] = 0x6c;
    assert!(
        native::diagnose(&p, &a, &b, &comparison, "")?
            .call
            .unwrap()
            .declaration_order_hint
            .is_none()
    );
    p.calls[0].target = Some("DifferentCallee".into());
    assert!(
        native::diagnose(&p, &a, &b, &comparison, "")?
            .call
            .is_none()
    );
    Ok(())
}

#[test]
fn full_body_constraints_do_not_turn_similarity_into_exactness() -> Result<()> {
    let first = candidate(0, "First", 20, 4);
    let second = candidate(1, "Second", 10, 4);
    let p = model::verify(
        &records(trace(
            &[first.clone(), second.clone()],
            &[assigned(&first, 16), assigned(&second, 32)],
            allocation(48, 0),
            vec![
                decision("SELECT", &first, 0, json!({})),
                decision(
                    "CHOICE",
                    &first,
                    0,
                    json!({"free":48, "allowed":48, "type_mask":48}),
                ),
                decision("ASSIGN", &first, 0, json!({"reg":16})),
                decision("SELECT", &second, 1, json!({})),
                decision(
                    "CHOICE",
                    &second,
                    1,
                    json!({"free":32, "allowed":32, "type_mask":48}),
                ),
                decision("ASSIGN", &second, 1, json!({"reg":32})),
                json!({"event":"decision", "stage":"END", "allocated":3}),
            ],
        )),
        "Probe",
    )?;
    // Save both homes, load two fields and subtract them. Exchanging ESI/EDI
    // changes the allocation but preserves the operation and save/restore order.
    let (original, mut rebuilt) = functions(
        &[
            0x56, 0x57, 0x8b, 0x38, 0x8b, 0x70, 4, 0x2b, 0xfe, 0x89, 0xf8, 0x5f, 0x5e, 0xc3,
        ],
        &[
            0x56, 0x57, 0x8b, 0x30, 0x8b, 0x78, 4, 0x2b, 0xf7, 0x89, 0xf0, 0x5f, 0x5e, 0xc3,
        ],
    )?;
    let comparison = matching::compare(&p.name, &original, &rebuilt);
    assert!(comparison.unresolved.is_empty());
    let report = native::diagnose(&p, &original, &rebuilt, &comparison, "")?;
    assert!(!report.exact);
    assert_eq!(report.classification, "whole-body register permutation");
    assert_eq!(report.compared_instructions, 9);
    assert_eq!(report.register_mapping["esi"], "edi");
    assert_eq!(report.register_mapping["edi"], "esi");
    assert!(
        report
            .requirements
            .iter()
            .any(|r| r.name == "Second" && r.cause.contains("needs >= 21"))
    );
    // A changed late instruction invalidates the entire inferred home mapping.
    rebuilt.instructions.last_mut().unwrap().token[0] = "int3".into();
    let comparison = matching::compare(&p.name, &original, &rebuilt);
    let report = native::diagnose(&p, &original, &rebuilt, &comparison, "")?;
    assert!(report.requirements.is_empty() && report.register_mapping.is_empty());
    Ok(())
}
