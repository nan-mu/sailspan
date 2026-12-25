use super::*;

fn private_action(width: u32, transform: impl FnOnce(E) -> E) -> Example {
    let mut p = Example::new();
    let [word, result] = [1250, 1251].map(Sym::from_u32);
    p.entry
        .defs
        .push(Def::DeclareConst(word, Ty::BitVec(width)));
    let value = transform(E::Var(word));
    p.entry.defs.push(Def::DefineConst(
        result,
        E::ZeroExtend(64 - width, value.into()),
    ));
    p.append(
        site(1, "finish"),
        Fields::from([("action".into(), Value::Symbolic(result))]),
    );
    p
}

#[test]
fn distinct_private_actions_match_across_chunks_in_reverse_order() {
    let left = private_action(9, |x| x);
    let right = private_action(9, |x| E::Bvnot(x.into()));
    let contract = InputContract::fixed_length(8);
    let r = analyze(&left, &right, &contract);
    assert_eq!(r.decision, Decision::Conditional, "{:?}", r.reason);
    assert_eq!(r.terminals.each_ref().map(Vec::len), [512, 512]);
    assert_eq!(r.refinement.as_ref().unwrap().samples.len(), 1);
    let shared = r.shared.as_ref().unwrap();
    assert_eq!(shared.verdict, SharedVerdict::Conditional);
    assert_eq!(shared.alignments.len(), 512);
    assert!(
        shared
            .alignments
            .iter()
            .all(|pair| pair.terminals[0] + pair.terminals[1] == 511)
    );
    replay(&left, &right, &contract, &serde_json::to_value(&r).unwrap()).unwrap();
}

#[test]
fn only_the_512th_return_lacks_a_peer() {
    let left = private_action(9, |x| x);
    let right = private_action(9, |x| {
        E::Ite(
            E::Eq(x.clone().into(), bits64(511, 9).into()).into(),
            bits64(0, 9).into(),
            x.into(),
        )
    });
    let r = run(&left, &right);
    assert_eq!(r.decision, Decision::Partial, "{:?}", r.reason);
    let rel = r.relation.unwrap();
    assert_eq!(rel.rejected.len(), 1);
    let gap = &rel.rejected[0];
    assert!(gap.from_left);
    assert_eq!(gap.terminal, 511);
    assert_eq!(gap.against.len(), 511);
    assert_eq!(
        rel.samples[gap.sample].events[0][&511].fields["action"],
        511
    );
    assert_eq!(r.refinement.unwrap().verdict, Verdict::Review);
}

#[test]
fn exhausting_the_representative_budget_never_publishes_a_partial_cover() {
    let wide = private_action(11, |x| x);
    let r = analyze(&wide, &wide, &InputContract::fixed_length(8));
    assert_eq!(r.decision, Decision::Review);
    assert!(r.reason.unwrap().contains("private expansion budget"));
    assert!(r.private_coverage.iter().all(Option::is_none));
    assert!(r.relation.is_none() && r.refinement.is_none() && r.shared.is_none());
}

#[test]
fn a_cached_plan_input_does_not_fix_the_private_permutation() {
    let low = |x: E| E::Bvand(x.into(), bits64(1, 9).into());
    let left = private_action(9, low);
    let right = private_action(9, |x| {
        let value = E::Ite(
            Cut::entry().bit(0).into(),
            x.clone().into(),
            E::Bvnot(x.into()).into(),
        );
        low(value)
    });
    let result = run(&left, &right);
    assert_eq!(
        result.decision,
        Decision::Conditional,
        "{:?}",
        result.reason
    );
    assert_eq!(
        result.shared.as_ref().unwrap().verdict,
        SharedVerdict::Conditional
    );
    let proof = result.refinement.as_ref().unwrap();
    let inputs = proof
        .samples
        .iter()
        .map(|s| s.input["packet_0"] & 1)
        .collect::<BTreeSet<_>>();
    assert_eq!(inputs, BTreeSet::from([0, 1]));
    assert_eq!(proof.plans.len(), 4);
    let mut saved = serde_json::to_value(&result).unwrap();
    saved["refinement"]["samples"].as_array_mut().unwrap().pop();
    assert!(replay(&left, &right, &InputContract::fixed_length(8), &saved).is_err());
}

#[test]
fn the_last_mask_of_the_last_chunk_can_supply_a_required_action() {
    let left = private_action(16, |x| {
        E::Ite(
            E::Eq(x.into(), bits64(65535, 16).into()).into(),
            bits64(1, 16).into(),
            bits64(0, 16).into(),
        )
    });
    let right = private_action(1, |x| x);
    let result = run(&left, &right);
    assert_eq!(
        result.decision,
        Decision::Conditional,
        "{:?}",
        result.reason
    );
    let cover = result.private_coverage[0].as_ref().unwrap();
    assert_eq!(cover.chunks.len(), 256);
    assert_eq!(cover.representatives, [0, 65535]);
    assert_eq!(result.shared.unwrap().verdict, SharedVerdict::Conditional);
}

// The write and action each still range over {0,1} after the mutation.
// Only mask 511 can produce the extra history (1,0).
fn low_bit_pair(change_last: bool) -> Example {
    let mut p = Example::new();
    let [word, write, result] = [1200, 1201, 1202].map(Sym::from_u32);
    p.entry.defs.push(Def::DeclareConst(word, Ty::BitVec(9)));
    let bit = E::Extract(0, 0, E::Var(word).into());
    p.entry
        .defs
        .push(Def::DefineConst(write, E::ZeroExtend(63, bit.into())));
    let action = if change_last {
        E::Ite(
            E::Eq(E::Var(word).into(), bits64(511, 9).into()).into(),
            bits64(0, 64).into(),
            E::Var(write).into(),
        )
    } else {
        E::Var(write)
    };
    p.entry.defs.push(Def::DefineConst(result, action));
    p.append(site(1, W), memory(0, 1, Value::Symbolic(write)));
    p.append(
        site(2, "finish"),
        Fields::from([("action".into(), Value::Symbolic(result))]),
    );
    p
}

#[test]
fn last_private_assignment_cannot_choose_a_peer_per_observation() {
    let original = low_bit_pair(false);
    let changed = low_bit_pair(true);
    let equal = run(&original, &original);
    assert_eq!(equal.decision, Decision::Conditional, "{:?}", equal.reason);
    assert_eq!(equal.shared.unwrap().verdict, SharedVerdict::Conditional);
    assert_eq!(equal.private_widths, [vec![9], vec![9]]);
    for (side, left, right) in [(1, &original, &changed), (0, &changed, &original)] {
        let result = run(left, right);
        assert_eq!(
            result.decision,
            Decision::JointConflict,
            "{:?}",
            result.reason
        );
        let cover = result.private_coverage[side].as_ref().unwrap();
        assert_eq!(cover.representatives, [0, 1, 511]);
        assert_eq!(cover.chunks[0].representatives, 2);
        assert_eq!(cover.chunks[1].representatives, 3);
        let relation = result.relation.unwrap();
        assert!(relation.rejected.is_empty());
        assert!(relation.directories.iter().all(|d| d.rates.is_none()));
        let sample = &relation.conflict.unwrap()[0].sample;
        let terminal = sample.terminals[side][2];
        assert_eq!(
            cover.representatives[terminal / result.native_cases[side]],
            511
        );
        assert_eq!(sample.events[side][&(terminal - 1)].fields["value"], 1);
        assert_eq!(sample.events[side][&terminal].fields["action"], 0);
    }
}

#[test]
fn a_rejected_finish_must_not_exclude_a_valid_private_write_pair() {
    let mut left = low_bit_pair(false);
    let mut right = low_bit_pair(false);
    left.events[1].fields = action(0);
    right.events[1].fields = action(1);
    let result = run(&left, &right);
    assert_eq!(result.decision, Decision::Partial, "{:?}", result.reason);
    let rel = result.relation.unwrap();
    assert_eq!(rel.candidates, [[site(1, W), site(1, W)]]);
    assert_eq!(rel.alignments.len(), 2);
    assert!(
        rel.directories
            .iter()
            .all(|d| d.counts.equivalent == 1 && d.counts.different == 1)
    );
}

#[test]
fn private_chunk_replay_reproves_the_partition_and_each_representative() {
    let left = low_bit_pair(false);
    let right = low_bit_pair(true);
    let contract = InputContract::fixed_length(8);
    let result = analyze(&left, &right, &contract);
    let saved = serde_json::to_value(&result).unwrap();
    assert_eq!(
        saved["private_coverage"][1],
        json!({
            "representatives": [0, 1, 511],
            "chunks": [
                {"start": 0, "end": 256, "representatives": 2, "residual": "UNSAT"},
                {"start": 256, "end": 512, "representatives": 3, "residual": "UNSAT"}
            ],
            "residual": "UNSAT"
        })
    );
    replay(&left, &right, &contract, &saved).unwrap();
    for (path, value) in [
        ("/chunks/1/end", json!(511)),
        ("/chunks/1/representatives", json!(2)),
        ("/chunks/0/residual", json!("UNKNOWN")),
        ("/residual", json!("SAT")),
        ("/representatives/2", json!(510)),
        (
            "/chunks",
            json!([saved["private_coverage"][1]["chunks"][0]]),
        ),
    ] {
        let mut forged = saved.clone();
        *forged["private_coverage"][1].pointer_mut(path).unwrap() = value;
        assert!(replay(&left, &right, &contract, &forged).is_err(), "{path}");
    }
    let mut missing = saved.clone();
    missing.as_object_mut().unwrap().remove("private_coverage");
    assert!(replay(&left, &right, &contract, &missing).is_err());
    assert!(replay(&left, &left, &contract, &saved).is_err());
}

#[test]
fn mixed_private_slots_cover_every_guard_under_the_same_shared_input() {
    let mut p = Example::new();
    let [low, high] = [1230, 1231].map(Sym::from_u32);
    p.entry.defs.push(Def::DeclareConst(low, Ty::BitVec(9)));
    p.entry.defs.push(Def::DeclareConst(high, Ty::Bool));
    let at_last = E::And(
        E::Eq(E::Var(low).into(), bits64(511, 9).into()).into(),
        E::Var(high).into(),
    );
    let guard = E::And(at_last.into(), p.entry.bit(0).into());
    for yes in [false, true] {
        p.push(
            site(1, "finish"),
            None,
            p.entry.arm(guard.clone(), yes),
            action(u64::from(yes)),
        );
    }
    let mut always_zero = Example::new();
    always_zero.append(site(1, "finish"), action(0));
    let result = run(&p, &always_zero);
    assert_eq!(result.decision, Decision::Partial, "{:?}", result.reason);
    assert_eq!(result.private_widths[0], [9, 1]);
    let coverage = result.private_coverage[0].as_ref().unwrap();
    assert_eq!(coverage.representatives, [0, 1023]);
    assert_eq!(coverage.chunks.len(), 4);
    let rel = result.relation.unwrap();
    let difference = &rel.rejected[0];
    assert!(difference.from_left);
    assert_eq!(rel.samples[difference.sample].input["packet_0"] & 1, 1);
    let mut contract = InputContract::fixed_length(8);
    contract.fixed_inputs.insert("packet_0".into(), 0);
    let pinned = analyze(&p, &always_zero, &contract);
    assert_eq!(
        pinned.decision,
        Decision::Conditional,
        "{:?}",
        pinned.reason
    );
    assert!(pinned.private_coverage[0].is_none());
}
