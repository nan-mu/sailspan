use super::*;
use sailspan::whole_model::tree_verification::{
    effects::MapIsolation,
    paired::joint::{Options, analyze_with, replay_with},
};

const ISOLATED: Options = Options {
    maps: Some(MapIsolation::EXCLUSIVE),
};
const MR: &str = "map_read";
const MW: &str = "map_write";

fn domain(bytes: u32) -> InputContract {
    let mut c = InputContract::fixed_length(8);
    c.map = Some(MapContract {
        id: 7,
        kind: MapKind::Array,
        entries: 1,
        value_bytes: bytes,
    });
    c.fixed_inputs.insert("map_value_0".into(), 0);
    c
}

fn start(c: &InputContract) -> Example {
    let mut p = Example::new();
    p.exclusive = true;
    p.entry.inputs.insert(
        "map_value_0".into(),
        bits(0, c.map.as_ref().unwrap().value_bytes * 8),
    );
    p
}

fn slot() -> Fields {
    Fields::from([("map_id".into(), bits(7, 64)), ("key".into(), bits(0, 32))])
}

fn lookup(p: &mut Example) {
    let mut call = slot();
    call.insert("helper_id".into(), bits(1, 64));
    p.append(site(100, "helper_call"), call);
    let mut result = slot();
    result.insert("hit".into(), bits(1, 8));
    p.append(
        Site {
            ordinal: 2,
            ..site(100, "map_lookup")
        },
        result,
    );
}

fn transfer(p: &mut Example, kind: &'static str, off: u64, width: u64, v: u64, split: bool) {
    // The physical singles are reversed. The block must consume them in
    // address order and justify the moves using their original case IDs.
    let parts = if split { width } else { 1 };
    for i in (0..parts).rev() {
        let value = if split { (v >> (8 * i)) & 255 } else { v };
        let mut fields = memory(off + i, width / parts, bits(value, 64));
        if matches!(kind, MR | MW) {
            fields.extend(slot());
        }
        p.append(site(p.events.len() as u64 + 10, kind), fields);
    }
}

fn checked(a: &Example, b: &Example, c: &InputContract, options: Options) -> Json {
    let result = analyze_with(a, b, c, options);
    let saved = serde_json::to_value(&result).unwrap();
    assert_eq!(saved["projection"], "joint-observations-v6");
    replay_with(a, b, c, options, &saved).unwrap_or_else(|e| panic!("{e}: {:?}", result.reason));
    saved
}

fn complete(saved: &Json) -> &Json {
    assert_eq!(
        saved["shared"]["verdict"], "Conditional",
        "{}",
        saved["reason"]
    );
    refined(saved)
}

fn refined(saved: &Json) -> &Json {
    let trace = &saved["refinement"];
    assert_eq!(trace["verdict"], "Conditional", "{}", trace["reason"]);
    let plan = &trace["plans"][0];
    for s in 0..2 {
        let mut ids = plan["steps"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|g| g["cases"][s].as_array().unwrap())
            .map(|x| x.as_u64().unwrap())
            .collect::<Vec<_>>();
        ids.sort_unstable();
        assert_eq!(json!(ids), saved["terminals"][s][0]);
    }
    plan
}

#[test]
fn packet_stores_and_reads_on_both_sides_of_a_lookup_keep_their_writers() {
    let c = domain(4);
    for width in [2, 4, 8] {
        let value = 0x8877665544332211u64 >> (8 * (8 - width));
        let build = |split| {
            let mut p = start(&c);
            transfer(&mut p, W, 0, width, value, split);
            lookup(&mut p);
            transfer(&mut p, R, 0, width, value, split);
            p.finish();
            p
        };
        let (wide, thin) = (build(false), build(true));
        for (s, (a, b)) in [(&wide, &thin), (&thin, &wide)].into_iter().enumerate() {
            let saved = checked(a, b, &c, Options::default());
            let plan = complete(&saved);
            let write = &plan["steps"][0]["block"]["PacketBytes"];
            assert_eq!(*write, json!({"width":width,"wide_left":s==0,"write":true}));
            let read = &plan["steps"][3]["block"];
            if width == 2 {
                assert_eq!(read["Packet16"]["wide_left"], s == 0);
            } else {
                assert_eq!(
                    read["PacketBytes"],
                    json!({"width":width,"wide_left":s==0,"write":false})
                );
            }
            assert_eq!(
                plan["swaps"][1 - s].as_array().unwrap().len() as u64,
                width * (width - 1)
            );
            let events = &saved["refinement"]["samples"][0]["events"];
            assert_eq!(
                events[s]["3"]["sources"][(width - 1) as usize],
                json!({"Write":{"case":0,"byte":width-1}})
            );
            assert_eq!(
                events[1 - s][(width + 2).to_string()]["sources"][0],
                json!({"Write":{"case":0,"byte":0}})
            );
        }
    }
}

#[test]
fn a_transfer_cannot_straddle_a_helper_or_cross_a_conflicting_store() {
    let c = domain(4);
    for kind in [R, W] {
        let mut a = start(&c);
        transfer(&mut a, kind, 0, 4, 0, false);
        lookup(&mut a);
        a.finish();
        let mut b = start(&c);
        transfer(&mut b, kind, 0, 2, 0, true);
        lookup(&mut b);
        transfer(&mut b, kind, 2, 2, 0, true);
        b.finish();
        let r = checked(&a, &b, &c, Options::default());
        let d = &r["refinement"]["no_plan"]["against"][0];
        assert_eq!(d["segment"], 0);
        assert_eq!(d["address"], 2);
        assert_eq!(d["write"], kind == W);
    }
    // Same byte values, different writer at the last address.
    let a = program(&[(W, 0, 4, 0), (W, 3, 1, 1)]);
    let b = program(&[
        (W, 0, 1, 0),
        (W, 1, 1, 0),
        (W, 2, 1, 0),
        (W, 3, 1, 1),
        (W, 3, 1, 0),
    ]);
    let proof = run(&a, &b).refinement.unwrap();
    assert_eq!(proof.no_plan.unwrap().against[0].address, 3);
}

#[test]
fn read_suppliers_are_reserved_across_widths_and_stores_need_actual_singles() {
    let a = program(&[(R, 1, 2, 0), (R, 0, 4, 0), (R, 4, 1, 0)]);
    let b = program(&[(R, 0, 1, 0), (R, 1, 1, 0), (R, 2, 1, 0), (R, 1, 4, 0)]);
    let proof = run(&a, &b).refinement.unwrap().no_plan.unwrap();
    let d = &proof.against[0];
    let h = d.shortage.as_ref().unwrap();
    assert_eq!(
        (d.address, d.counts, h.needed, h.available),
        (1, [2, 2], 2, 1)
    );
    assert_eq!(
        h.wide.iter().map(|w| w.bytes.len()).collect::<Vec<_>>(),
        [4, 2]
    );
    assert_eq!(h.single_cases, [1]);

    let a = program(&[(W, 0, 8, 0)]);
    let b = program(&[(W, 0, 4, 0), (W, 4, 4, 0)]);
    let proof = run(&a, &b).refinement.unwrap().no_plan.unwrap();
    let d = &proof.against[0];
    assert!(d.write);
    assert_eq!(d.shortage.as_ref().unwrap().available, 0);
}

#[test]
fn crossing_on_nonadjacent_addresses_preserves_the_actual_rank_pair() {
    let build = |lo, hi| {
        program(&[
            (R, hi, 1, 0),
            (W, hi, 1, 0),
            (R, 0, 4, 0),
            (W, lo, 1, 0),
            (R, lo, 1, 0),
            (R, 1, 1, 0),
            (R, 2, 1, 0),
        ])
    };
    let (a, b) = (build(0, 3), build(3, 0));
    let proof = run(&a, &b).refinement.unwrap().no_plan.unwrap();
    let crossing = proof.against[0].crossing.as_ref().unwrap();
    assert_eq!(crossing.addresses, Some([0, 3]));
    assert_eq!(crossing.ranks, [[0, 1], [1, 0]]);
}

#[test]
fn one_read_cannot_observe_only_half_of_an_equal_valued_wide_write() {
    let a = program(&[(R, 1, 1, 0), (W, 0, 2, 0), (R, 0, 1, 0)]);
    let b = program(&[(W, 0, 1, 0), (R, 0, 2, 0), (W, 1, 1, 0)]);
    for (side, (left, right)) in [(&a, &b), (&b, &a)].into_iter().enumerate() {
        let mut saved = checked(
            left,
            right,
            &InputContract::fixed_length(8),
            Options::default(),
        );
        let cross = &mut saved["refinement"]["no_plan"]["against"][0]["crossing"];
        assert_eq!(cross["writes"], json!([side == 0, side == 1]));
        assert_eq!(cross["cases"], json!([1, 1]));
        assert_eq!(cross["ranks"][side], json!([0, 0]));
        assert_eq!(cross["ranks"][1 - side], json!([1, 0]));
        cross["writes"] = json!([true, true]);
        assert!(replay(left, right, &InputContract::fixed_length(8), &saved).is_err());
    }
}

fn updates(c: &InputContract, off: u64, width: u64, split: bool) -> Example {
    let mut p = start(c);
    // No packet permission is needed to move validated map operations.
    p.exclusive = false;
    lookup(&mut p);
    let first = 0x8070605040302010u64 >> (8 * (8 - width));
    let second = 0x1122334455667788u64 >> (8 * (8 - width));
    transfer(&mut p, MW, off, width, first, false);
    lookup(&mut p);
    transfer(&mut p, MR, off, width, first, split);
    transfer(&mut p, MW, off, width, second, split);
    lookup(&mut p);
    transfer(&mut p, MR, off, width, second, split);
    p.finish();
    p
}

#[test]
fn a_noninitial_map_update_preserves_all_slots_and_original_byte_sources() {
    for (size, off, width) in [(4, 0, 4), (8, 1, 2), (8, 3, 4), (8, 0, 8)] {
        let c = domain(size);
        let wide = updates(&c, off, width, false);
        let thin = updates(&c, off, width, true);
        for (s, (a, b)) in [(&wide, &thin), (&thin, &wide)].into_iter().enumerate() {
            let saved = checked(a, b, &c, ISOLATED);
            let plan = complete(&saved);
            for (i, write) in [(5, false), (6, true), (9, false)] {
                assert_eq!(
                    plan["steps"][i]["block"]["MapBytes"],
                    json!({"wide_left": s == 0, "width":width, "write":write})
                );
            }
            let events = &saved["refinement"]["samples"][0]["events"];
            assert_eq!(
                events[1 - s]["5"]["sources"][0],
                json!({"Write":{"case":2,"byte":width-1}})
            );
            assert_eq!(
                events[s]["9"]["sources"][(width - 1) as usize],
                json!({"Write":{"case":6,"byte":width-1}})
            );
            assert_eq!(
                events[1 - s][(7 + 2 * width).to_string()]["sources"][0],
                json!({"Write":{"case":5+width,"byte":0}})
            );
            assert!(replay(a, b, &c, &saved).is_err());
        }
    }
}

#[test]
fn stale_or_unlicensed_map_reads_cannot_certify_even_matching_words() {
    let c = domain(8);
    let (mut a, mut b) = (updates(&c, 1, 4, false), updates(&c, 1, 4, true));
    let original = analyze(&a, &b, &c);
    assert_eq!(original.refinement.unwrap().verdict, Verdict::Review);
    let weak = Options {
        maps: Some(MapIsolation {
            single_live_pointer: false,
            ..MapIsolation::EXCLUSIVE
        }),
    };
    let invalid = analyze_with(&a, &b, &c, weak);
    assert_eq!(invalid.decision, Decision::Review);
    assert!(invalid.refinement.is_none());
    // Both sides claim the entry value after a covering write.
    for p in [&mut a, &mut b] {
        for event in p.events[5..].iter_mut().take_while(|e| e.site.kind == MR) {
            event.fields.insert("value".into(), bits(0, 64));
        }
    }
    let stale = analyze_with(&a, &b, &c, ISOLATED);
    assert!(stale.reason.unwrap().contains("read byte source"));
    assert!(stale.shared.is_none() && stale.refinement.is_none());
    for off in [5, u64::MAX] {
        let outside = updates(&c, off, 4, false);
        let result = analyze_with(&outside, &outside, &c, ISOLATED);
        assert!(result.reason.unwrap().contains("bounds"));
    }
}

#[test]
fn missing_wrong_and_extra_map_bytes_are_bound_to_the_logical_slot() {
    let c = domain(8);
    let mut a = start(&c);
    lookup(&mut a);
    transfer(&mut a, MW, 1, 4, 0x04030201, false);
    a.finish();
    for parts in [vec![1, 2, 3], vec![1, 2, 3, 5], vec![1, 2, 3, 4, 4]] {
        let mut b = start(&c);
        lookup(&mut b);
        for (i, value) in parts.into_iter().enumerate() {
            transfer(&mut b, MW, 1 + i.min(3) as u64, 1, value, false);
        }
        b.finish();
        let mut saved = checked(&a, &b, &c, ISOLATED);
        let d = &mut saved["refinement"]["no_plan"]["against"][0];
        assert_eq!(d["map"], json!({"map_id":7,"key":0}));
        assert_eq!(d["address"], 4);
        assert_eq!(d["write"], true);
        d["map"]["key"] = json!(1);
        assert!(replay_with(&a, &b, &c, ISOLATED, &saved).is_err());
    }
}

#[test]
fn replay_rejects_reused_occurrences_wrong_labels_sources_and_unproved_swaps() {
    let c = domain(8);
    let (a, b) = (updates(&c, 1, 4, false), updates(&c, 1, 4, true));
    let saved = checked(&a, &b, &c, ISOLATED);
    complete(&saved);
    for (path, value) in [
        ("/refinement/plans/0/steps/5/cases/1/1", json!(8)),
        ("/refinement/plans/0/steps/5/cases/1", json!([8, 7, 6])),
        (
            "/refinement/plans/0/steps/6/block/MapBytes/write",
            json!(false),
        ),
        ("/refinement/plans/0/steps/6/block/MapBytes/width", json!(8)),
        ("/refinement/plans/0/swaps/1/0", json!([4, 5])),
        (
            "/refinement/samples/0/events/1/5/sources/0/Write/byte",
            json!(0),
        ),
        ("/map_isolation/no_concurrent_modification", json!(false)),
        ("/projection", json!("joint-observations-v5")),
    ] {
        let mut bad = saved.clone();
        *bad.pointer_mut(path).unwrap() = value;
        assert_ne!(bad, saved);
        assert!(replay_with(&a, &b, &c, ISOLATED, &bad).is_err(), "{path}");
    }
}

#[test]
fn supplemental_shared_witness_uses_both_transfer_alphabets() {
    let c = domain(4);
    let make = |split| {
        let mut p = start(&c);
        for (x, y) in [(6, 7), (7, 6)] {
            p.push(site(1, R), None, p.entry.clone(), memory(x, 1, bits(0, 8)));
            p.append(site(2, R), memory(y, 1, bits(0, 8)));
            lookup(&mut p);
            transfer(&mut p, MW, 0, 4, 0x12345678, split);
            transfer(&mut p, W, 0, 4, 0xabcdef12, split);
            p.finish();
        }
        p
    };
    let (a, b) = (make(false), make(true));
    let mut saved = checked(&a, &b, &c, ISOLATED);
    let last = json!([a.events.len() - 1, b.events.len() - 1]);
    assert_eq!(saved["shared"]["verdict"], "Conditional");
    assert!(
        saved["refinement"]["plans"]
            .as_array()
            .unwrap()
            .iter()
            .all(|p| p["terminals"] != last)
    );
    let additional = saved["shared"]["rounds"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .flat_map(|r| r["plans"].as_array_mut().unwrap())
        .find(|p| p["terminals"] == last)
        .unwrap();
    assert_eq!(additional["steps"][4]["block"]["MapBytes"]["width"], 4);
    assert_eq!(additional["steps"][5]["block"]["PacketBytes"]["width"], 4);
    additional["steps"][5]["cases"][1] = json!([]);
    assert!(replay_with(&a, &b, &c, ISOLATED, &saved).is_err());
}

#[test]
fn map_supply_stops_at_a_new_lookup_even_for_the_same_key() {
    let c = domain(4);
    let (mut a, mut b) = (start(&c), start(&c));
    lookup(&mut a);
    transfer(&mut a, MW, 0, 4, 0, false);
    lookup(&mut a);
    a.finish();
    lookup(&mut b);
    transfer(&mut b, MW, 0, 2, 0, true);
    lookup(&mut b);
    transfer(&mut b, MW, 2, 2, 0, true);
    b.finish();
    let saved = checked(&a, &b, &c, ISOLATED);
    let diff = &saved["refinement"]["no_plan"]["against"][0];
    assert_eq!(diff["map"], json!({"map_id":7,"key":0}));
    assert_eq!(diff["segment"], 1);
    assert_eq!(diff["counts"], json!([1, 0]));
}

#[test]
fn a_map_byte_difference_excludes_only_the_incompatible_peer() {
    let c = domain(4);
    let make = |split| {
        let mut p = start(&c);
        for arm in 0..2 {
            p.push(
                site(1 + arm, R),
                None,
                p.entry.clone(),
                memory(7, 1, bits(0, 8)),
            );
            lookup(&mut p);
            transfer(&mut p, MW, 0, 4, arm, split);
            p.finish();
        }
        p
    };
    let (a, b) = (make(false), make(true));
    let result = analyze_with(&a, &b, &c, ISOLATED);
    let rel = result.relation.as_ref().unwrap();
    let shared = result.shared.as_ref().unwrap();
    assert_eq!(shared.verdict, SharedVerdict::Conditional);
    assert!(
        shared
            .rounds
            .iter()
            .flat_map(|r| &r.excluded)
            .any(|d| d.map.is_some() && d.write)
    );
    for cross in [false, true] {
        let chosen = rel
            .candidates
            .iter()
            .enumerate()
            .filter_map(|(i, [x, y])| (x.kind != R || (x.pc != y.pc) == cross).then_some(i))
            .collect();
        assert!(rel.accepts(&chosen));
        assert_eq!(result.accepts_shared(&chosen), Some(!cross));
    }
    let mut saved = serde_json::to_value(result).unwrap();
    replay_with(&a, &b, &c, ISOLATED, &saved).unwrap();
    saved["shared"]["rounds"][0]["excluded"] = json!([]);
    assert!(replay_with(&a, &b, &c, ISOLATED, &saved).is_err());
}

#[test]
fn both_directions_use_the_full_domain_for_every_byte_and_swap() {
    let a = program(&[(W, 0, 4, 0)]);
    let mut b = program(&[(W, 2, 1, 0), (W, 3, 1, 0), (W, 1, 1, 0), (W, 0, 1, 0)]);
    b.events[1]
        .fields
        .insert("value".into(), b.entry.inputs["packet_0"].clone());
    for (l, r) in [(&a, &b), (&b, &a)] {
        let t = run(l, r).refinement.unwrap();
        let n = t.no_plan.unwrap();
        assert_eq!(n.against[0].address, 3);
        assert_ne!(t.samples[n.sample].input["packet_0"], 0);
    }
}

#[test]
fn the_ideal_fallback_can_supply_both_kinds_of_split() {
    let c = domain(4);
    let make = |split| {
        let mut p = start(&c);
        // The extra field is legal on a matched whole event. It prevents
        // the ranked proposal from scheduling this interval.
        let mut opaque = memory(7, 1, bits(0, 8));
        opaque.insert("extra".into(), bits(1, 8));
        p.append(site(1, R), opaque);
        transfer(&mut p, W, 0, 4, 0x11121314, split);
        lookup(&mut p);
        transfer(&mut p, MW, 0, 4, 0x88776655, split);
        p.finish();
        p
    };
    let (a, b) = (make(false), make(true));
    let saved = checked(&a, &b, &c, ISOLATED);
    let plan = complete(&saved);
    assert_eq!(plan["steps"][1]["block"]["PacketBytes"]["width"], 4);
    assert_eq!(plan["steps"][4]["block"]["MapBytes"]["width"], 4);
    assert_eq!(plan["swaps"][1].as_array().unwrap().len(), 12);
}

#[test]
fn packet_splits_require_exclusivity_and_nonwrapping_bounds() {
    let a = program(&[(W, 0, 4, 0)]);
    let mut b = program(&[(W, 0, 1, 0), (W, 1, 1, 0), (W, 2, 1, 0), (W, 3, 1, 0)]);
    b.exclusive = false;
    let t = run(&a, &b).refinement.unwrap();
    assert_eq!(t.verdict, Verdict::Review);
    assert!(t.no_plan.is_none());
    for off in [5, u64::MAX - 2] {
        let a = program(&[(R, off, 4, 0)]);
        let b = program(
            &(0..4)
                .map(|i| (R, off.wrapping_add(i), 1, 0))
                .collect::<Vec<_>>(),
        );
        let t = run(&a, &b).refinement.unwrap();
        assert_eq!(t.verdict, Verdict::Review);
        assert!(t.no_plan.is_none());
    }
}

#[test]
fn a_reused_input_still_checks_the_last_private_mask_against_each_whole_peer() {
    let c = domain(4);
    let make = |split: bool, change_last: bool| {
        let mut p = start(&c);
        let [word, low, value] = [1300, 1301, 1302].map(Sym::from_u32);
        p.entry.defs.push(Def::DeclareConst(word, Ty::BitVec(9)));
        p.entry.defs.push(Def::DefineConst(
            low,
            E::ZeroExtend(63, E::Extract(0, 0, E::Var(word).into()).into()),
        ));
        let slot_value = if change_last {
            E::Ite(
                E::Eq(E::Var(word).into(), bits64(511, 9).into()).into(),
                bits64(0, 64).into(),
                E::Var(low).into(),
            )
        } else {
            E::Var(low)
        };
        p.entry.defs.push(Def::DefineConst(value, slot_value));
        for (kind, symbol) in [(W, low), (MW, value)] {
            if kind == MW {
                lookup(&mut p);
            }
            let start = p.events.len();
            transfer(&mut p, kind, 0, 4, 0, split);
            let first = if split { start + 3 } else { start };
            p.events[first]
                .fields
                .insert("value".into(), Value::Symbolic(symbol));
        }
        p.finish();
        p
    };
    let wide = make(false, false);
    let equal = checked(&wide, &make(true, false), &c, ISOLATED);
    assert_eq!(equal["refinement"]["samples"].as_array().unwrap().len(), 1);
    assert_eq!(equal["refinement"]["plans"].as_array().unwrap().len(), 2);
    assert_eq!(equal["shared"]["verdict"], "Conditional");
    let changed = checked(&wide, &make(true, true), &c, ISOLATED);
    assert_eq!(
        changed["private_coverage"][1]["representatives"],
        json!([0, 1, 511])
    );
    let blocked = &changed["refinement"]["no_plan"];
    assert_eq!(blocked["from_left"], false);
    let against = blocked["against"].as_array().unwrap();
    assert_eq!(against.len(), 2);
    assert_eq!(against.iter().filter(|d| d.get("map").is_some()).count(), 1);
    assert!(changed.get("shared").is_none());
}

#[test]
fn opposite_splits_can_exchange_whole_groups_before_a_covering_read() {
    let c = domain(8);
    for (write, read) in [(W, R), (MW, MR)] {
        let make = |left: bool, split_read: bool| {
            let mut p = start(&c);
            if write == MW {
                lookup(&mut p);
            }
            let halves = [(0, 0x04030201), (4, 0x08070605)];
            for split in [false, true] {
                let (off, value) = halves[usize::from(left == split)];
                transfer(&mut p, write, off, 4, value, split);
            }
            transfer(&mut p, read, 0, 8, 0x0807060504030201, split_read);
            p.finish();
            p
        };
        let (a, b) = (make(true, false), make(false, false));
        let (options, first, label) = if write == MW {
            (ISOLATED, 2, "MapBytes")
        } else {
            (Options::default(), 0, "PacketBytes")
        };
        let saved = checked(&a, &b, &c, options);
        // An equal whole read has no original matching writer here.
        // Its unresolved vote remains separate from the verified plan.
        assert_eq!(saved["tree_decision"], "Review");
        assert_eq!(
            saved["relation"]["unsupported"].as_array().unwrap().len(),
            1
        );
        assert!(saved.get("shared").is_none());
        let plan = refined(&saved);
        let steps = &plan["steps"];
        assert_eq!(steps[first]["block"][label]["wide_left"], true);
        assert_eq!(steps[first + 1]["block"][label]["wide_left"], false);
        assert_eq!(steps[first + 2]["block"], "Keep");
        // The right wide operation crosses every single of the other
        // group. The two writes supply opposite halves of one wide read.
        assert_eq!(
            plan["swaps"][1]
                .as_array()
                .unwrap()
                .iter()
                .filter(|pair| pair[0] == first)
                .count(),
            4
        );
        let events = &saved["refinement"]["samples"][0]["events"];
        let read_id = (first + 5).to_string();
        assert_eq!(
            events[0][&read_id]["sources"][3],
            json!({"Write":{"case":first,"byte":3}})
        );
        assert_eq!(
            events[1][&read_id]["sources"][3],
            json!({"Write":{"case":first+1,"byte":0}})
        );
        assert_eq!(
            events[0][&read_id]["sources"][4],
            json!({"Write":{"case":first+4,"byte":0}})
        );
        assert_eq!(
            events[1][&read_id]["sources"][4],
            json!({"Write":{"case":first,"byte":0}})
        );
        let split = checked(&a, &make(false, true), &c, options);
        let plan = complete(&split);
        assert_eq!(plan["steps"][first + 2]["block"][label]["width"], 8);
        assert_eq!(plan["steps"][first + 2]["block"][label]["write"], false);
    }
}

#[test]
fn equal_bytes_at_different_live_keys_are_separate_supplies() {
    let mut c = domain(4);
    c.map.as_mut().unwrap().entries = 2;
    c.fixed_inputs.insert("map_value_1".into(), 0);
    let make = |key| {
        let mut p = start(&c);
        p.entry.inputs.insert("map_value_1".into(), bits(0, 32));
        lookup(&mut p);
        transfer(&mut p, MW, 0, 4, 42, key == 1);
        for e in &mut p.events {
            e.fields.insert("key".into(), bits(key, 32));
        }
        p.finish();
        p
    };
    let saved = checked(&make(0), &make(1), &c, ISOLATED);
    let diff = &saved["refinement"]["no_plan"]["against"][0];
    assert_eq!(diff["map"], json!({"map_id":7,"key":0}));
    assert_eq!(diff["counts"], json!([1, 0]));
    assert_eq!(diff["value"], 42);
}
