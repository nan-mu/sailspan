use super::*;

// The letters are packet offsets. All reads of one offset see its entry
// value. Columns are static roles, rows are simultaneous alternatives.
fn readings(rows: &[&[u64]]) -> Example {
    let mut p = Example::new();
    p.exclusive = true;
    for row in rows {
        let mut parent = None;
        for (i, &off) in row.iter().enumerate() {
            parent = Some(p.push(
                site(i as u64 + 1, R),
                parent,
                p.entry.clone(),
                memory(off, 1, p.entry.inputs[&format!("packet_{off}")].clone()),
            ));
        }
        p.push(site(100, "finish"), parent, p.entry.clone(), action(2));
    }
    p
}

#[test]
fn the_two_covers_can_choose_incompatible_peer_histories() {
    let (a, b, d) = ([1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [1, 1, 0, 0, 0]);
    let left = readings(&[&a, &b, &[0, 0, 1, 1, 0], &d]);
    let right = readings(&[&a, &b, &[0, 0, 1, 0, 0], &d]);
    let report = run(&left, &right);
    assert_eq!(report.decision, Decision::Conditional);
    let trace = report.refinement.as_ref().unwrap();
    assert_eq!(trace.verdict, Verdict::Conditional);
    let rel = report.relation.as_ref().unwrap();
    // No reading on the right other than the fourth row has two ones.
    // The third row on the left therefore needs that row in a whole plan.
    assert!(trace.plans.iter().any(|p| p.terminals == [17, 23]));
    assert!(!rel.alignments.iter().any(|p| p.terminals == [17, 23]));
    let shared = report.shared.as_ref().unwrap();
    assert_eq!(
        shared.verdict,
        SharedVerdict::NoSharedRelation,
        "{shared:?}"
    );
    assert!(shared.example.is_none() && shared.supported.is_empty());
    assert!(shared.rounds.iter().any(|r| !r.excluded.is_empty()));
    assert_eq!(
        report.accepts_shared(&rel.example.as_ref().unwrap().iter().copied().collect()),
        Some(false)
    );
    let contract = InputContract::fixed_length(8);
    let saved = serde_json::to_value(&report).unwrap();
    for field in [
        "/shared/rounds/0/excluded/0/counts",
        "/shared/rounds/0/obligation/alternatives",
        "/shared/rounds/0/input/packet_length",
        "/shared/verdict",
    ] {
        let mut bad = saved.clone();
        *bad.pointer_mut(field).unwrap() = Json::Null;
        assert!(replay(&left, &right, &contract, &bad).is_err(), "{field}");
    }
    let mut bad = saved.clone();
    bad["shared"]["rounds"] = json!([]);
    bad["shared"]["verdict"] = json!("Review");
    assert!(replay(&left, &right, &contract, &bad).is_err());
}

#[test]
fn a_shared_peer_can_filter_one_relation_without_losing_the_other_seven() {
    let left = readings(&[&[1, 0, 0], &[0, 1, 1]]);
    let right = readings(&[&[0, 1, 0], &[1, 0, 1]]);
    let report = run(&left, &right);
    let tree = report.relation.as_ref().unwrap();
    let shared = report.shared.as_ref().unwrap();
    assert_eq!(shared.verdict, SharedVerdict::Conditional);
    let mut counts = [0; 2];
    for mask in 0..(1 << tree.candidates.len()) {
        let chosen: BTreeSet<_> = (0..tree.candidates.len())
            .filter(|i| mask & (1 << i) != 0)
            .collect();
        let tree_ok = tree.accepts(&chosen);
        let both = report.accepts_shared(&chosen).unwrap();
        // Whole plans force the rows to pair in order, by multiplicity.
        let preserves = chosen.iter().all(|&i| {
            let [a, b] = tree.candidates[i];
            (a.pc == 1) == (b.pc == 2)
        });
        assert_eq!(both, tree_ok && preserves, "{chosen:?}");
        counts[0] += usize::from(tree_ok);
        counts[1] += usize::from(both);
    }
    assert_eq!(counts, [8, 7]);
    assert_eq!(shared.supported.len(), 6);
    assert_eq!(
        report.accepts_shared(&shared.example.as_ref().unwrap().iter().copied().collect()),
        Some(true)
    );
}

#[test]
fn a_peer_absent_from_the_first_plan_cover_must_be_searched() {
    let a = readings(&[&[1, 0], &[0, 1]]);
    let report = run(&a, &a);
    let shared = report.shared.as_ref().unwrap();
    assert_eq!(shared.verdict, SharedVerdict::Conditional, "{shared:?}");
    assert_eq!(shared.supported.len(), 5);
    // The original greedy plan cover uses three of the four pairs.
    assert_eq!(report.refinement.as_ref().unwrap().plans.len(), 3);
    assert!(
        shared
            .rounds
            .iter()
            .flat_map(|r| &r.plans)
            .any(|p| p.terminals == [5, 5])
    );
    let contract = InputContract::fixed_length(8);
    let mut saved = serde_json::to_value(report).unwrap();
    saved["shared"]["rounds"][0]["plans"][0]["steps"][0]["cases"] = json!([[0], [0]]);
    assert!(replay(&a, &a, &contract, &saved).is_err());
}

#[test]
fn legacy_evidence_does_not_claim_a_shared_witness() {
    let a = readings(&[&[0]]);
    let contract = InputContract::fixed_length(8);
    let mut saved = serde_json::to_value(run(&a, &a)).unwrap();
    assert_eq!(saved["shared"]["verdict"], "Conditional");
    saved.as_object_mut().unwrap().remove("shared");
    assert!(replay(&a, &a, &contract, &saved).is_err());
    saved["projection"] = json!("joint-observations-v1");
    let legacy = replay(&a, &a, &contract, &saved).unwrap();
    assert_eq!(legacy.accepts_shared(&BTreeSet::from([0, 1])), None);
}

#[test]
fn inspection_uses_whole_assignments_after_replay() {
    use sailspan::whole_model::tree_verification::paired::joint::replay_at;
    let a = readings(&[&[0, 1], &[1, 0]]);
    let c = InputContract::fixed_length(8);
    let report = run(&a, &a);
    let saved = serde_json::to_value(&report).unwrap();
    let mut x = report.refinement.unwrap().samples[0].input.clone();
    x.insert("packet_0".into(), 38);
    x.insert("packet_1".into(), 94);
    let mut y = x.clone();
    y.insert("packet_0".into(), 73);
    let (_, samples) = replay_at(&a, &a, &c, &saved, &[x.clone(), y, x.clone()]).unwrap();
    for (sample, n) in samples.iter().zip([38, 73, 38]) {
        for s in 0..2 {
            assert_eq!(sample.terminals[s], [2, 5]);
            assert_eq!(sample.events[s][&0].fields["value"], n);
            assert_eq!(sample.events[s][&4].fields["value"], n);
            assert_eq!(sample.events[s][&3].fields["value"], 94);
        }
    }
    x.insert("packet_length".into(), 7);
    assert!(replay_at(&a, &a, &c, &saved, &[x.clone()]).is_err());
    x.insert("packet_length".into(), 8);
    x.remove("packet_7");
    assert!(replay_at(&a, &a, &c, &saved, &[x]).is_err());
}

#[test]
fn packet_byte_refutation_needs_every_active_peer() {
    let left = readings(&[&[0, 0]]);
    let right = readings(&[&[0, 1], &[1, 1]]);
    let report = run(&left, &right);
    let trace = report.refinement.as_ref().unwrap();
    let blocked = trace.no_plan.as_ref().unwrap();
    assert!(blocked.from_left);
    assert_eq!(blocked.against.len(), 2);
    for (d, n) in blocked.against.iter().zip([1, 0]) {
        assert_eq!((d.write, d.address, d.counts), (false, 0, [2, n]));
    }
    let mut saved = serde_json::to_value(&report).unwrap();
    saved["refinement"]["no_plan"]["against"]
        .as_array_mut()
        .unwrap()
        .pop();
    assert!(replay(&left, &right, &InputContract::fixed_length(8), &saved).is_err());

    // One matching peer settles the forward direction, but not the reverse.
    let right = readings(&[&[0, 1], &[0, 0]]);
    let trace = run(&left, &right).refinement.unwrap();
    assert_eq!(trace.plans.len(), 1);
    assert!(!trace.no_plan.unwrap().from_left);
}

#[test]
fn an_incompatible_store_bypasses_exponential_reordering_search() {
    fn word(marker: u64) -> Example {
        let mut p = Example::new();
        p.exclusive = true;
        // Seven independent chains, each with eight equal-letter visits.
        // Taking the product of their prefix counts exceeds the ideal budget.
        for _ in 0..8 {
            for off in 0..7 {
                p.append(
                    site(off + 1, R),
                    memory(off, 1, p.entry.inputs[&format!("packet_{off}")].clone()),
                );
            }
        }
        p.append(site(8, W), memory(7, 1, bits(marker, 8)));
        p.finish();
        p
    }
    let report = run(&word(1), &word(2));
    assert_eq!(report.decision, Decision::Partial);
    let trace = report.refinement.unwrap();
    let diff = &trace.no_plan.as_ref().unwrap().against[0];
    assert_eq!((diff.address, diff.value, diff.counts), (7, 1, [1, 0]));
}

#[test]
fn packet_projection_is_little_endian_and_only_a_necessary_condition() {
    let wide = program(&[(R, 1, 2, 0x0201)]);
    let swapped = program(&[(R, 1, 1, 2), (R, 2, 1, 1)]);
    let trace = run(&wide, &swapped).refinement.unwrap();
    let diff = &trace.no_plan.as_ref().unwrap().against[0];
    assert_eq!(
        (diff.write, diff.address, diff.value, diff.counts),
        (false, 1, 1, [1, 0])
    );
    let mut narrow = program(&[(R, 1, 1, 1), (R, 2, 1, 2)]);
    narrow.exclusive = false;
    let trace = run(&wide, &narrow).refinement.unwrap();
    assert_eq!(trace.verdict, Verdict::Review);
    assert!(trace.no_plan.is_none());

    let read = program(&[(R, 0, 1, 3)]);
    let write = program(&[(W, 0, 1, 3)]);
    let trace = run(&read, &write).refinement.unwrap();
    assert_eq!(trace.no_plan.unwrap().against[0].counts, [1, 0]);
}

#[test]
fn equal_packet_counts_with_a_different_writer_cannot_prove_a_plan() {
    let a = program(&[(W, 0, 1, 1), (R, 0, 1, 1)]);
    let b = program(&[(R, 0, 1, 1), (W, 0, 1, 1)]);
    let result = run(&a, &b);
    let trace = result.refinement.unwrap();
    assert_eq!(trace.verdict, Verdict::Review);
    let diff = &trace.no_plan.as_ref().unwrap().against[0];
    assert_eq!((diff.prior_writes, diff.counts), (0, [0, 1]));
    // A write that touches only the high byte still changes its source.
    let wide = program(&[(R, 3, 2, 0x0201), (W, 4, 1, 2)]);
    let split = program(&[(R, 3, 1, 1), (W, 4, 1, 2), (R, 4, 1, 2)]);
    let result = run(&wide, &split);
    let no_plan = result
        .refinement
        .as_ref()
        .unwrap()
        .no_plan
        .as_ref()
        .unwrap();
    assert_eq!(no_plan.against[0].address, 4);
    assert_eq!(no_plan.against[0].counts, [1, 0]);
    let mut saved = serde_json::to_value(&result).unwrap();
    saved["refinement"]["no_plan"]["against"][0]["prior_writes"] = json!(1);
    assert!(replay(&wide, &split, &InputContract::fixed_length(8), &saved).is_err());
}

#[test]
fn one_relation_must_work_in_both_packet_regions() {
    // Only the first two roles and finish have full-domain peers. The
    // refined suffix forces a different permutation on odd and even input.
    let mut left = Example::new();
    let mut right = Example::new();
    for p in [&mut left, &mut right] {
        p.exclusive = true;
    }
    let row = |p: &mut Example, cut: Cut, swap: bool, suffix: u64, split: bool| {
        let mut previous = None;
        let heads = if swap { [2, 1] } else { [1, 2] };
        for (i, off) in heads.into_iter().enumerate() {
            previous = Some(p.push(
                site(i as u64 + 1, R),
                previous,
                cut.clone(),
                memory(off, 1, bits(0, 8)),
            ));
        }
        previous = Some(p.push(
            site(3, R),
            previous,
            cut.clone(),
            memory(suffix, if split { 1 } else { 2 }, bits(0, 16)),
        ));
        if split {
            previous = Some(p.push(
                site(4, R),
                previous,
                cut.clone(),
                memory(suffix + 1, 1, bits(0, 8)),
            ));
        }
        p.push(site(5, "finish"), previous, cut, action(2));
    };
    for swap in [false, true] {
        let cut = left.entry.clone();
        row(&mut left, cut, swap, if swap { 5 } else { 3 }, false);
        for odd in [false, true] {
            let cut = right.entry.arm(right.entry.bit(0), odd);
            row(&mut right, cut, swap, if swap ^ odd { 5 } else { 3 }, true);
        }
    }
    let mut contract = InputContract::fixed_length(8);
    for i in 1..8 {
        contract.fixed_inputs.insert(format!("packet_{i}"), 0);
    }
    let report = analyze(&left, &right, &contract);
    let mut saved = serde_json::to_value(&report).unwrap();
    replay(&left, &right, &contract, &saved).unwrap();
    let shared = report.shared.as_ref().unwrap();
    assert_eq!(shared.verdict, SharedVerdict::NoSharedRelation);
    let bits: BTreeSet<_> = shared
        .rounds
        .iter()
        .map(|r| r.sample.input["packet_0"] & 1)
        .collect();
    assert_eq!(bits, BTreeSet::from([0, 1]));
    saved["shared"]["rounds"].as_array_mut().unwrap().pop();
    assert!(replay(&left, &right, &contract, &saved).is_err());
    let mut examples = vec![];
    for n in [0, 1] {
        contract.fixed_inputs.insert("packet_0".into(), n);
        let report = analyze(&left, &right, &contract);
        let shared = report.shared.unwrap();
        assert_eq!(shared.verdict, SharedVerdict::Conditional);
        examples.push(shared.example.unwrap());
    }
    assert_ne!(examples[0], examples[1]);
}

#[test]
fn an_unlicensed_peer_does_not_erase_a_proved_selection() {
    // The wide and narrow suffixes have no full-domain raw tree peer:
    // the left revisits one site, the right uses separate sites. The two
    // leading roles are otherwise interchangeable. No licence to split.
    let mut left = Example::new();
    let mut right = Example::new();
    for (side, p) in [&mut left, &mut right].into_iter().enumerate() {
        for n in 0..2 {
            let mut parent = p.push(
                site(n + 1, R),
                None,
                p.entry.clone(),
                memory(0, 1, bits(0, 8)),
            );
            if n as usize == side {
                parent = p.push(
                    site(3, R),
                    Some(parent),
                    p.entry.clone(),
                    memory(1, 2, bits(0, 16)),
                );
            } else {
                for j in 0..2 {
                    parent = p.push(
                        site(if side == 0 { 3 } else { 4 + j }, R),
                        Some(parent),
                        p.entry.clone(),
                        memory(1 + j, 1, bits(0, 8)),
                    );
                }
            }
            p.push(site(8, "finish"), Some(parent), p.entry.clone(), action(2));
        }
    }
    let report = run(&left, &right);
    let shared = report.shared.as_ref().unwrap();
    assert_eq!(shared.verdict, SharedVerdict::Review);
    assert!(shared.example.is_some() && shared.certified.is_some());
    let mut forged = serde_json::to_value(&report).unwrap();
    forged["shared"]["certified"] = json!([]);
    assert!(replay(&left, &right, &InputContract::fixed_length(8), &forged).is_err());
    let rel = report.relation.as_ref().unwrap();
    for cross in [true, false] {
        let selection = rel
            .candidates
            .iter()
            .enumerate()
            .filter_map(|(k, [l, r])| (l.kind == "finish" || (l.pc != r.pc) == cross).then_some(k))
            .collect();
        assert!(rel.accepts(&selection));
        assert_eq!(report.accepts_shared(&selection), cross.then_some(true));
    }
}

// Independent finite oracle. Every nonempty language of two reads on two
// addresses; compare all candidate subsets in both directions. For this
// alphabet swapping the two letters is the only possible reordering.
#[test]
fn shared_family_agrees_with_direct_enumeration() {
    let words = [[0, 0], [0, 1], [1, 0], [1, 1]];
    let language = |set: usize| {
        words
            .iter()
            .enumerate()
            .filter_map(|(i, w)| (set & (1 << i) != 0).then_some(w.as_slice()))
            .collect::<Vec<_>>()
    };
    let mut checked = 0;
    for i in 1..16 {
        let left = language(i);
        let a = readings(&left);
        for j in 1..16 {
            let right = language(j);
            let b = readings(&right);
            let report = run(&a, &b);
            let tree = report.relation.as_ref().unwrap();
            let covers = |ok: &dyn Fn(&[u64], &[u64]) -> bool| {
                left.iter().all(|x| right.iter().any(|y| ok(x, y)))
                    && right.iter().all(|y| left.iter().any(|x| ok(x, y)))
            };
            let plan = |x: &[u64], y: &[u64]| x == y || (x[0] == y[1] && x[1] == y[0]);
            assert_eq!(
                report.refinement.as_ref().unwrap().verdict == Verdict::Conditional,
                covers(&plan)
            );
            let mut available = 0;
            for edge in 0..4 {
                if covers(&|x, y| x[edge / 2] == y[edge % 2]) {
                    available |= 1 << edge;
                }
            }
            let mut possible = vec![];
            let mut found = false;
            for mask in 0usize..16 {
                if mask & !available != 0 {
                    continue;
                }
                let covered = [3, 12, 5, 10]
                    .into_iter()
                    .all(|row| row & available == 0 || row & mask != 0);
                let fields = |x: &[u64], y: &[u64]| {
                    (0..4).all(|edge| mask & (1 << edge) == 0 || x[edge / 2] == y[edge % 2])
                };
                let selected: BTreeSet<_> = tree
                    .candidates
                    .iter()
                    .enumerate()
                    .filter_map(|(k, [a, b])| {
                        (a.kind == "finish" || mask & (1 << ((a.pc - 1) * 2 + b.pc - 1)) != 0)
                            .then_some(k)
                    })
                    .collect();
                assert_eq!(selected.len(), 1 + mask.count_ones() as usize);
                let original = covered && covers(&fields);
                assert_eq!(tree.accepts(&selected), original);
                found |= original;
                possible.push((
                    selected,
                    covered && covers(&|x, y| fields(x, y) && plan(x, y)),
                ));
            }
            assert_eq!(report.shared.is_some(), found && covers(&plan));
            if let Some(shared) = &report.shared {
                assert_eq!(
                    shared.verdict == SharedVerdict::Conditional,
                    possible.iter().any(|(_, ok)| *ok)
                );
                for (set, ok) in possible {
                    assert_eq!(
                        report.accepts_shared(&set),
                        Some(ok),
                        "{left:?} {right:?} {set:?}"
                    );
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 228);
}
