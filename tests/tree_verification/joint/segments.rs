use super::super::groups::counter_example;
use super::*;

#[path = "segments/cuts.rs"]
mod cuts;
#[path = "segments/oracle.rs"]
mod oracle;

fn domain() -> InputContract {
    let mut c = InputContract::fixed_length(8);
    c.map = Some(MapContract {
        id: 1,
        kind: MapKind::Array,
        entries: 1,
        value_bytes: 4,
    });
    c.fixed_inputs.insert("map_value_0".into(), u32::MAX.into());
    c
}

fn start() -> Example {
    let mut p = Example::new();
    p.entry = counter_example(1, false, &domain()).entry;
    p.exclusive = true;
    p
}

fn counter(p: &mut Example, parts: u64, packet_key: bool) {
    for e in counter_example(parts, false, &domain()).events {
        if e.site.kind == "finish" {
            break;
        }
        if packet_key && e.site.kind == "map_lookup" {
            p.append(
                Site {
                    pc: e.site.pc,
                    ordinal: 1,
                    kind: R,
                },
                memory(4, 4, bits(0, 32)),
            );
        }
        p.append(e.site, e.fields);
    }
}

fn check(a: &Example, b: &Example) -> ResultSet {
    let c = domain();
    let r = analyze(a, b, &c);
    replay(a, b, &c, &serde_json::to_value(&r).unwrap()).unwrap();
    r
}

#[test]
fn packet_reservations_on_both_sides_of_a_split_update() {
    let build = |left| {
        let mut p = start();
        shared::append_competing_reads(&mut p, left);
        counter(&mut p, if left { 1 } else { 4 }, true);
        shared::append_competing_reads(&mut p, !left);
        p.finish();
        p
    };
    let (a, b) = (build(true), build(false));
    for (x, y) in [(&a, &b), (&b, &a)] {
        let r = check(x, y);
        assert_eq!(r.decision, Decision::Partial);
        let proof = r.refinement.unwrap();
        assert_eq!(proof.verdict, Verdict::Conditional, "{:?}", proof.reason);
        assert_eq!(r.shared.unwrap().verdict, SharedVerdict::Conditional);
        let plan = &proof.plans[0];
        let steps = serde_json::to_value(&plan.steps).unwrap();
        let count = |name: &str| {
            steps
                .as_array()
                .unwrap()
                .iter()
                .filter(|s| !s["block"][name].is_null())
                .count()
        };
        assert_eq!((count("Packet16"), count("Counter32")), (4, 1));
        for s in 0..2 {
            let first_after = [x, y][s].events.len() - 44;
            assert!(
                plan.swaps[s]
                    .iter()
                    .all(|[i, j]| (*i < 43 && *j < 43) || (*i >= first_after && *j >= first_after))
            );
        }
    }
}

#[test]
fn keep_before_a_barrier_is_still_the_writer_after_it() {
    let build = |left| {
        let mut p = start();
        p.append(site(250, W), memory(0, 1, bits(11, 8)));
        counter(&mut p, if left { 1 } else { 4 }, false);
        shared::append_competing_reads(&mut p, left);
        p.finish();
        p
    };
    let (a, b) = (build(true), build(false));
    let r = check(&a, &b);
    let t = r.refinement.as_ref().unwrap();
    assert_eq!(t.verdict, Verdict::Conditional);
    let mut saved = serde_json::to_value(&r).unwrap();
    let reads = &mut saved["refinement"]["samples"][0]["events"][0]["6"]["sources"];
    assert_eq!(reads[0], json!({"Write":{"case":0,"byte":0}}));
    reads[0] = json!("Entry");
    assert!(replay(&a, &b, &domain(), &saved).is_err());
}

#[test]
fn an_earlier_single_cannot_supply_a_later_read() {
    let build = |left| {
        let mut p = start();
        p.append(site(201, W), memory(1, 1, bits(0, 8)));
        p.append(site(202, R), memory(1, 1, bits(0, 8)));
        counter(&mut p, if left { 1 } else { 4 }, false);
        p.append(
            site(203, R),
            memory(0, if left { 2 } else { 1 }, bits(0, 16)),
        );
        p.append(
            site(204, R),
            memory(
                if left { 2 } else { 1 },
                if left { 1 } else { 2 },
                bits(0, 16),
            ),
        );
        p.finish();
        p
    };
    let (a, b) = (build(true), build(false));
    let r = check(&a, &b);
    let trace = r.refinement.as_ref().unwrap();
    assert_eq!(trace.verdict, Verdict::Review);
    let diff = &trace.no_plan.as_ref().unwrap().against[0];
    assert_eq!(
        (diff.segment, diff.address, diff.prior_writes, diff.counts),
        (Some(1), 1, 1, [1, 1])
    );
    let missing = diff.shortage.as_ref().unwrap();
    assert_eq!((missing.needed, missing.available), (1, 0));
    let mut saved = serde_json::to_value(&r).unwrap();
    saved["refinement"]["no_plan"]["against"][0]["segment"] = json!(0);
    assert!(replay(&a, &b, &domain(), &saved).is_err());
    // V3 had no interval exclusion. It could only report a missing plan.
    saved["refinement"]
        .as_object_mut()
        .unwrap()
        .remove("no_plan");
    saved["refinement"]["reason"] = json!("no certified plan for side 0 terminal 8");
    assert!(replay(&a, &b, &domain(), &saved).is_err());
    saved["projection"] = json!("joint-observations-v3");
    replay(&a, &b, &domain(), &saved).unwrap();
}

#[test]
fn a_read_or_write_cannot_cross_a_lookup() {
    for kind in [R, W] {
        let build = |first: bool| {
            let mut p = start();
            if !first {
                counter(&mut p, 1, false);
            }
            p.append(site(210, kind), memory(0, 1, bits(1, 8)));
            if first {
                counter(&mut p, 1, false);
            }
            p.finish();
            p
        };
        let (a, b) = (build(true), build(false));
        let trace = check(&a, &b).refinement.unwrap();
        let diff = &trace.no_plan.as_ref().unwrap().against[0];
        assert_eq!(
            (diff.segment, diff.write, diff.counts),
            (Some(0), kind == W, [1, 0])
        );
    }
}

#[test]
fn a_packet_interval_does_not_restore_a_fresh_counter_binding() {
    // Each slot really does contain MAX before its own increment. The
    // first-update rule must inspect the full history even at another key.
    let mut c = domain();
    c.map.as_mut().unwrap().entries = 2;
    c.fixed_inputs.insert("map_value_1".into(), u32::MAX.into());
    let build = |parts| {
        let mut p = start();
        p.entry = counter_example(1, false, &c).entry;
        counter(&mut p, 1, false);
        p.append(site(210, R), memory(0, 1, bits(0, 8)));
        let second = p.events.len();
        counter(&mut p, parts, false);
        for e in &mut p.events[second..] {
            e.fields.insert("key".into(), bits(1, 32));
        }
        p.finish();
        p
    };
    let (a, b) = (build(1), build(4));
    let r = analyze(&a, &b, &c);
    replay(&a, &b, &c, &serde_json::to_value(&r).unwrap()).unwrap();
    let trace = r.refinement.unwrap();
    assert_eq!(trace.verdict, Verdict::Review);
    assert!(trace.no_plan.is_none());
}

#[test]
fn only_the_incompatible_peer_loses_its_segment() {
    let build = |left| {
        let mut p = start();
        for arm in 0..2 {
            p.push(
                site(arm + 1, R),
                None,
                p.entry.clone(),
                memory(4, 1, bits(0, 8)),
            );
            p.append(site(210, R), memory(1, 1, bits(0, 8)));
            counter(&mut p, if left { 1 } else { 4 }, false);
            // The earlier byte at offset 1 balances global demand, but
            // cannot help either split on a crossed pair of histories.
            let reads = if arm == 0 {
                [(0, 2), (2, 1)]
            } else {
                [(0, 1), (1, 2)]
            };
            for (i, (off, width)) in reads.into_iter().enumerate() {
                let pc = if left { 3 } else { 4 + i as u64 };
                p.append(site(pc, R), memory(off, width, bits(0, 16)));
            }
            p.finish();
        }
        p
    };
    let (a, b) = (build(true), build(false));
    let r = check(&a, &b);
    assert_eq!(r.refinement.as_ref().unwrap().verdict, Verdict::Conditional);
    let shared = r.shared.as_ref().unwrap();
    assert_eq!(shared.verdict, SharedVerdict::Conditional);
    assert!(
        shared
            .rounds
            .iter()
            .flat_map(|row| &row.excluded)
            .any(|d| d.segment == Some(1) && d.shortage.is_some())
    );
    let tree = r.relation.as_ref().unwrap();
    for cross in [true, false] {
        let chosen = tree
            .candidates
            .iter()
            .enumerate()
            .filter_map(|(i, [x, y])| (x.pc > 2 || (x.pc != y.pc) == cross).then_some(i))
            .collect();
        assert!(tree.accepts(&chosen));
        assert_eq!(r.accepts_shared(&chosen), Some(!cross));
    }
    let mut saved = serde_json::to_value(&r).unwrap();
    let diff = saved["shared"]["rounds"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .flat_map(|row| row["excluded"].as_array_mut().unwrap())
        .find(|d| d["segment"] == 1)
        .unwrap();
    diff.as_object_mut().unwrap().remove("segment");
    assert!(replay(&a, &b, &domain(), &saved).is_err());
}

#[test]
fn supplemental_plans_use_the_same_interval_search() {
    let build = |left| {
        let mut p = start();
        for (x, y) in [(3, 4), (4, 3)] {
            p.push(
                site(201, R),
                None,
                p.entry.clone(),
                memory(x, 1, bits(0, 8)),
            );
            p.append(site(202, R), memory(y, 1, bits(0, 8)));
            counter(&mut p, if left { 1 } else { 4 }, false);
            shared::append_competing_reads(&mut p, left);
            p.finish();
        }
        p
    };
    let (a, b) = (build(true), build(false));
    let r = check(&a, &b);
    let last = [a.events.len() - 1, b.events.len() - 1];
    let trace = r.refinement.unwrap();
    assert_eq!(trace.plans.len(), 3);
    assert!(!trace.plans.iter().any(|p| p.terminals == last));
    let shared = r.shared.unwrap();
    assert_eq!(shared.verdict, SharedVerdict::Conditional);
    assert!(
        shared
            .rounds
            .iter()
            .flat_map(|row| &row.plans)
            .any(|p| p.terminals == last)
    );
}
