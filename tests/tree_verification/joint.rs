use super::*;
use sailspan::whole_model::tree_verification::paired::{
    Verdict,
    joint::{Decision, ResultSet, SharedVerdict, analyze, replay},
};
use serde_json::{Value as Json, json};
use std::collections::BTreeSet;

#[path = "joint/private.rs"]
mod private;

const R: &str = "packet_read";
const W: &str = "packet_write";

fn program(word: &[(&'static str, u64, u64, u64)]) -> Example {
    let mut p = Example::new();
    p.exclusive = true;
    for (i, &(kind, off, width, value)) in word.iter().enumerate() {
        p.append(
            site(i as u64 + 1, kind),
            memory(off, width, bits(value, 64)),
        );
    }
    p.finish();
    p
}

fn run(a: &Example, b: &Example) -> ResultSet {
    let c = InputContract::fixed_length(8);
    let r = analyze(a, b, &c);
    let saved = serde_json::to_value(&r).unwrap();
    replay(a, b, &c, &saved).unwrap_or_else(|e| panic!("replay: {e} / {:?}", r.reason));
    r
}

#[test]
fn symmetric_read_edges_are_all_optional_but_each_tree_votes_once() {
    let a = program(&[(R, 0, 1, 7), (R, 0, 1, 7)]);
    let r = run(&a, &a);
    assert_eq!(r.decision, Decision::Conditional, "{:?}", r.reason);
    let rel = r.relation.unwrap();
    assert_eq!(rel.supported.len(), 5);
    assert_eq!(rel.directories[0].counts.equivalent, 3);
    assert_eq!(rel.directories[1].roles[1].peers.len(), 2);
    let selections = (0..32)
        .filter(|mask| {
            rel.accepts(
                &(0..5)
                    .filter(|i| mask & (1 << i) != 0)
                    .collect::<BTreeSet<_>>(),
            )
        })
        .count();
    assert_eq!(selections, 7);
    let b = program(&[(R, 0, 1, 7)]);
    let result = run(&a, &b);
    assert_eq!(result.decision, Decision::Conditional);
    assert_eq!(result.refinement.unwrap().verdict, Verdict::Review);
}

#[test]
fn disjoint_writes_permute_but_dependent_writes_do_not() {
    let a = program(&[(W, 0, 1, 7), (W, 1, 1, 9)]);
    let mut b = program(&[(W, 1, 1, 9), (W, 0, 1, 7)]);
    let r = run(&a, &b);
    assert_eq!(r.decision, Decision::Conditional, "{:?}", r.reason);
    let cert = r.refinement.unwrap();
    assert_eq!(cert.verdict, Verdict::Conditional, "{:?}", cert.reason);
    assert_eq!(cert.plans[0].swaps.iter().map(Vec::len).sum::<usize>(), 1);
    b.exclusive = false;
    let r = run(&a, &b);
    assert_eq!(r.decision, Decision::Review);
    assert_eq!(r.refinement.unwrap().verdict, Verdict::Review);
    let r = run(
        &program(&[(W, 0, 1, 7), (W, 0, 1, 9)]),
        &program(&[(W, 0, 1, 9), (W, 0, 1, 7)]),
    );
    assert_eq!(r.decision, Decision::JointConflict);
    assert!(
        r.relation
            .unwrap()
            .directories
            .iter()
            .all(|d| d.rates.is_none())
    );
    assert_eq!(r.refinement.unwrap().verdict, Verdict::Review);
}

#[test]
fn forced_order_distinguishes_a_same_value_extra_read_or_write() {
    for (a, b) in [(R, W), (W, R)] {
        let l = program(&[(a, 0, 1, 7), (b, 0, 1, 7)]);
        let r = program(&[(a, 0, 1, 7), (b, 0, 1, 7), (a, 0, 1, 7)]);
        for (x, y, t) in [(&l, &r, 1), (&r, &l, 0)] {
            let report = run(x, y);
            assert_eq!(report.decision, Decision::Partial, "{:?}", report.reason);
            let rel = report.relation.unwrap();
            assert_eq!(rel.order_tests.len(), 1);
            assert_eq!(rel.directories[t].rates.as_ref().unwrap().agreement, 0.75);
            assert_eq!(
                rel.directories[1 - t].rates.as_ref().unwrap().agreement,
                1.0
            );
            assert_eq!(rel.directories[t].roles[2].vote, Different);
            assert_eq!(report.refinement.unwrap().verdict, Verdict::Review);
        }
    }
}

#[test]
fn discontiguous_bytes_may_cross_only_independent_operations() {
    let a = program(&[(R, 3, 2, 513), (W, 0, 1, 7)]);
    let b = program(&[(R, 3, 1, 1), (W, 0, 1, 7), (R, 4, 1, 2)]);
    let result = run(&a, &b);
    assert_eq!(result.decision, Decision::Partial);
    assert_eq!(
        result.refinement.as_ref().unwrap().verdict,
        Verdict::Conditional
    );
    let data = serde_json::to_value(&result).unwrap();
    for field in [
        "/refinement/plans/0/swaps",
        "/refinement/plans/0/steps",
        "/terminals",
        "/relation/supported",
    ] {
        let mut forged = data.clone();
        *forged.pointer_mut(field).unwrap() = json!([]);
        assert!(replay(&a, &b, &InputContract::fixed_length(8), &forged).is_err());
    }
    let a = program(&[(R, 3, 2, 513), (W, 4, 1, 2)]);
    let b = program(&[(R, 3, 1, 1), (W, 4, 1, 2), (R, 4, 1, 2)]);
    let r = run(&a, &b);
    assert_eq!(r.refinement.unwrap().verdict, Verdict::Review);
}

#[test]
fn missing_and_extra_visit_evidence_is_bound_to_the_sample() {
    let a = program(&[(R, 0, 1, 1)]);
    let b = program(&[(R, 0, 1, 2)]);
    let r = run(&a, &b);
    let rel = r.relation.as_ref().unwrap();
    assert_eq!(rel.rejected[0].against[0][1], 0);
    let mut data = serde_json::to_value(r).unwrap();
    data["relation"]["samples"][0]["input"]["packet_length"] = Json::from(999);
    assert!(replay(&a, &b, &InputContract::fixed_length(8), &data).is_err());
}
#[test]
fn unknown_sources_do_not_erase_a_certified_read_or_publish_rates() {
    let a = program(&[(R, 0, 1, 7)]);
    let b = program(&[(R, 0, 1, 7), (W, 0, 1, 7), (R, 0, 1, 7)]);
    let r = run(&a, &b);
    let rel = r.relation.unwrap();
    assert_eq!(r.decision, Decision::Review);
    assert_eq!(rel.unsupported.len(), 1);
    assert_eq!(rel.directories[0].roles[0].peers, vec![site(1, R)]);
    assert_eq!(rel.directories[1].roles[2].vote, Unknown);
    assert!(rel.directories.iter().all(|d| d.rates.is_none()));
}

#[test]
fn crossing_a_hidden_barrier_is_not_a_permutation() {
    let mut a = program(&[(W, 0, 1, 1), (R, 5, 1, 0), (W, 1, 1, 2)]);
    a.events[1].site.ordinal = 1;
    let row = a.trees.remove(&site(2, R)).unwrap();
    a.trees.insert(a.events[1].site, row);
    let b = program(&[(W, 1, 1, 2), (W, 0, 1, 1)]);
    let r = run(&a, &b);
    assert_eq!(r.decision, Decision::Review);
    assert_eq!(r.refinement.unwrap().verdict, Verdict::Review);
}

#[test]
fn full_domain_inversion_guard_must_include_the_aliasing_input() {
    let mut a = program(&[(R, 0, 1, 0), (W, 0, 1, 0)]);
    let mut b = program(&[(W, 0, 1, 0), (R, 0, 1, 0)]);
    for (p, read) in [(&mut a, 0), (&mut b, 1)] {
        let word = Sym::from_u32(1234);
        let bit = E::Ite(
            p.entry.bit(0).into(),
            bits64(1, 64).into(),
            bits64(0, 64).into(),
        );
        p.entry.defs.push(Def::DefineConst(word, bit));
        for e in &mut p.events {
            e.prefix = p.entry.clone();
        }
        p.events[read]
            .fields
            .insert("offset".into(), Value::Symbolic(word));
    }
    let r = run(&a, &b);
    assert_eq!(r.decision, Decision::JointConflict);
    assert_eq!(r.refinement.unwrap().verdict, Verdict::Review);
    let mut c = InputContract::fixed_length(8);
    c.fixed_inputs.insert("packet_0".into(), 1);
    let ok = analyze(&a, &b, &c);
    assert_eq!(ok.decision, Decision::Conditional);
    assert_eq!(ok.refinement.unwrap().verdict, Verdict::Conditional);
}

#[test]
fn original_occurrence_anchors_survive_repeated_visits_and_replay() {
    let mut a = program(&[(W, 0, 1, 1), (W, 1, 1, 2), (W, 0, 1, 3)]);
    let mut b = program(&[(W, 1, 1, 2), (W, 0, 1, 1), (W, 0, 1, 3)]);
    for (p, first) in [(&mut a, 1), (&mut b, 2)] {
        p.events[2].site = site(first, W);
        let last = p.trees.remove(&site(3, W)).unwrap();
        p.trees.get_mut(&site(first, W)).unwrap().extend(last);
    }
    let r = run(&a, &b);
    let align = &r.relation.as_ref().unwrap().alignments[0];
    assert_eq!(align.inversions, vec![[0, 1]]);
    assert_eq!(align.cuts, vec![[0, 0], [2, 2], [3, 3], [4, 4]]);
    let mut saved = serde_json::to_value(&r).unwrap();
    saved["relation"]["alignments"][0]["inversions"] = json!([]);
    assert!(replay(&a, &b, &InputContract::fixed_length(8), &saved).is_err());
}

#[test]
fn original_and_refined_results_do_not_share_a_vote() {
    let mut c = InputContract::fixed_length(8);
    c.map = Some(MapContract {
        id: 1,
        kind: MapKind::Array,
        entries: 1,
        value_bytes: 4,
    });
    c.fixed_inputs.insert("map_value_0".into(), u32::MAX.into());
    let (a, b) = (
        super::groups::counter_example(1, false, &c),
        super::groups::counter_example(4, false, &c),
    );
    for (x, y) in [(&a, &b), (&b, &a)] {
        let r = analyze(x, y, &c);
        assert_eq!(r.decision, Decision::Partial, "{:?}", r.reason);
        assert_eq!(r.refinement.as_ref().unwrap().verdict, Verdict::Conditional);
        replay(x, y, &c, &serde_json::to_value(r).unwrap()).unwrap();
    }
    let broken = super::groups::counter_example(4, true, &c);
    assert_eq!(
        analyze(&a, &broken, &c).refinement.unwrap().verdict,
        Verdict::Review
    );
}
#[test]
fn any_reachable_unfinished_history_blocks_both_reports() {
    let a = program(&[(R, 0, 1, 0)]);
    let mut b = program(&[(R, 0, 1, 0)]);
    b.pending = Some(b.entry.clone());
    let result = analyze(&a, &b, &InputContract::fixed_length(8));
    assert_eq!(result.decision, Decision::Review);
    assert!(result.relation.is_none() && result.refinement.is_none());
    assert!(
        replay(
            &a,
            &b,
            &InputContract::fixed_length(8),
            &serde_json::to_value(result).unwrap()
        )
        .is_err()
    );
}

#[test]
fn writer_byte_relabelling_survives_an_intervening_independent_store() {
    let a = program(&[(W, 3, 2, 513), (R, 3, 2, 513), (W, 5, 1, 99)]);
    let b = program(&[(W, 3, 2, 513), (R, 3, 1, 1), (W, 5, 1, 99), (R, 4, 1, 2)]);
    let r = run(&a, &b);
    assert_eq!(r.refinement.as_ref().unwrap().verdict, Verdict::Conditional);
    let mut data = serde_json::to_value(r).unwrap();
    let high =
        &mut data["refinement"]["samples"][0]["events"][1]["3"]["sources"][0]["Write"]["byte"];
    assert_eq!(*high, 1);
    *high = json!(0);
    assert!(replay(&a, &b, &InputContract::fixed_length(8), &data).is_err());
}

#[test]
fn a_genuine_crossing_of_aliased_writes_is_not_a_rate() {
    let left = program(&[(W, 0, 1, 1), (W, 0, 1, 2)]);
    let right = program(&[(W, 0, 1, 2), (W, 0, 1, 1)]);
    let r = run(&left, &right);
    let relation = r.relation.unwrap();
    assert!(relation.example.is_none());
    assert!(
        relation
            .rounds
            .iter()
            .flat_map(|r| &r.obligations)
            .flat_map(|o| &o.alternatives)
            .any(|a| !a.conflicts.is_empty())
    );
    let mut saved =
        serde_json::to_value(analyze(&left, &right, &InputContract::fixed_length(8))).unwrap();
    saved["relation"]["rounds"][0]["obligations"][0]["alternatives"][0]["conflicts"] = json!([]);
    assert!(replay(&left, &right, &InputContract::fixed_length(8), &saved).is_err());
}

#[test]
fn optional_relations_do_not_change_with_the_input() {
    let mut a = program(&[(R, 0, 1, 7), (R, 1, 1, 7)]);
    let mut b = program(&[(R, 0, 1, 7), (R, 1, 1, 7)]);
    for i in 0..2 {
        let v = Sym::from_u32(1450 + i as u32);
        let condition = b.entry.bit(0);
        b.entry.defs.push(Def::DefineConst(
            v,
            E::Ite(
                condition.into(),
                bits64(i, 64).into(),
                bits64(1 - i, 64).into(),
            ),
        ));
        b.events[i as usize]
            .fields
            .insert("offset".into(), Value::Symbolic(v));
    }
    for e in &mut b.events {
        e.prefix = b.entry.clone();
    }
    // A fresh per-input permutation works for the whole events, but
    // no single tree pair relates either read over the entire domain.
    let r = run(&a, &b);
    assert_eq!(r.decision, Decision::Partial);
    assert_eq!(r.relation.unwrap().directories[0].counts.different, 2);
    let proof = r.refinement.unwrap();
    assert_eq!(proof.verdict, Verdict::Conditional);
    assert_eq!(proof.plans.len(), 2);
    a.exclusive = false;
    assert_eq!(run(&a, &b).refinement.unwrap().verdict, Verdict::Review);
}

#[test]
fn private_alternatives_cannot_mix_and_match_by_field() {
    fn variant(flip: u64) -> Example {
        let mut p = Example::new();
        for i in [0, 1] {
            let read = p.push(site(1, R), None, p.entry.clone(), memory(0, 1, bits(i, 8)));
            let w = p.push(
                site(2, W),
                Some(read),
                p.entry.clone(),
                memory(3, 1, bits(i ^ flip, 8)),
            );
            p.push(site(3, "finish"), Some(w), p.entry.clone(), action(2));
        }
        p
    }
    let r = run(&variant(0), &variant(1));
    assert_eq!(r.decision, Decision::JointConflict);
    assert_eq!(r.refinement.unwrap().verdict, Verdict::Review);
    assert_eq!(
        run(&variant(0), &variant(0)).decision,
        Decision::Conditional
    );
}

#[test]
fn byte_view_alone_cannot_license_grouping_two_conflicting_reads() {
    // A visible update to either half must not be moved across that half.
    for byte in [0, 1] {
        let left = program(&[(R, 0, 2, 0), (W, byte, 1, 0)]);
        let right = program(&[(W, byte, 1, 0), (R, 0, 1, 0), (R, 1, 1, 0)]);
        assert_eq!(
            run(&left, &right).refinement.unwrap().verdict,
            Verdict::Review
        );
    }
}

#[test]
fn every_small_permutation_agrees_with_adjacent_exchange_reachability() {
    use std::collections::VecDeque;
    // Four distinct labels including two reads and a dependent write.
    let labels = [(R, 0, 1, 5), (W, 0, 1, 3), (W, 2, 1, 1), (R, 1, 1, 4)];
    let root = [0usize, 1, 2, 3];
    let mut seen = BTreeSet::from([root]);
    let mut queue = VecDeque::from([root]);
    while let Some(word) = queue.pop_front() {
        for i in 0..3 {
            let (a, b) = (labels[word[i]], labels[word[i + 1]]);
            if (a.0 == R && b.0 == R) || a.1 != b.1 {
                let mut next = word;
                next.swap(i, i + 1);
                if seen.insert(next) {
                    queue.push_back(next);
                }
            }
        }
    }
    let a = program(&labels);
    let mut total = 0;
    for i in 0..4 {
        for j in 0..4 {
            for k in 0..4 {
                for l in 0..4 {
                    let image = [i, j, k, l];
                    if image.into_iter().collect::<BTreeSet<_>>().len() != 4 {
                        continue;
                    }
                    let b = program(&image.map(|i| labels[i]));
                    let r = run(&a, &b);
                    assert_eq!(
                        r.decision == Decision::Conditional,
                        seen.contains(&image),
                        "{image:?}"
                    );
                    assert_eq!(
                        r.refinement.unwrap().verdict == Verdict::Conditional,
                        seen.contains(&image),
                        "{image:?}"
                    );
                    total += 1;
                }
            }
        }
    }
    assert_eq!(total, 24);
}
fn private_bit(invert_write: bool, invert_result: bool) -> Example {
    let mut p = Example::new();
    let private = Sym::from_u32(980);
    let a = Sym::from_u32(981);
    let b = Sym::from_u32(982);
    p.entry.defs.push(Def::DeclareConst(private, Ty::BitVec(1)));
    for (id, invert) in [(a, invert_write), (b, invert_result)] {
        let bit = if invert {
            E::Bvnot(E::Var(private).into())
        } else {
            E::Var(private)
        };
        p.entry
            .defs
            .push(Def::DefineConst(id, E::ZeroExtend(63, bit.into())));
    }
    p.append(site(1, W), memory(0, 1, Value::Symbolic(a)));
    p.append(
        site(2, "finish"),
        Fields::from([("action".into(), Value::Symbolic(b))]),
    );
    p
}

#[test]
fn one_private_choice_must_bind_both_the_store_and_the_return() {
    let left = private_bit(false, false);
    let same = private_bit(true, true);
    let different = private_bit(true, false);
    let yes = run(&left, &same);
    assert_eq!(yes.decision, Decision::Conditional, "{:?}", yes.reason);
    assert_eq!(yes.native_cases, [2, 2]);
    assert_eq!(yes.private_widths, [vec![1], vec![1]]);
    let paths = yes
        .relation
        .as_ref()
        .unwrap()
        .alignments
        .iter()
        .map(|a| a.terminals)
        .collect::<BTreeSet<_>>();
    assert_eq!(paths, BTreeSet::from([[1, 3], [3, 1]]));
    assert_eq!(yes.refinement.unwrap().verdict, Verdict::Conditional);
    let no = run(&left, &different);
    assert_eq!(no.decision, Decision::JointConflict);
    let rel = no.relation.unwrap();
    assert!(rel.example.is_none() && !rel.rounds.is_empty() && rel.rejected.is_empty());
    assert!(rel.directories.iter().all(|d| d.rates.is_none()));
    assert_eq!(no.refinement.unwrap().verdict, Verdict::Review);
    assert_eq!(
        verify(&left, &same, &InputContract::fixed_length(8)).verdict,
        Unknown
    );
}

#[test]
fn private_boolean_branches_do_not_choose_a_witness_per_tree() {
    let mut p = Example::new();
    let bit = Sym::from_u32(881);
    p.entry.defs.push(Def::DeclareConst(bit, Ty::Bool));
    for yes in [true, false] {
        let cut = p.entry.arm(E::Var(bit), yes);
        let i = p.push(
            site(1, W),
            None,
            cut.clone(),
            memory(0, 1, bits(yes as u64, 8)),
        );
        p.push(site(2, "finish"), Some(i), cut, action(yes as u64));
    }
    let r = run(&p, &private_bit(false, false));
    assert_eq!(r.decision, Decision::Conditional, "{:?}", r.reason);
    assert_eq!(r.native_cases, [4, 2]);
    assert_eq!(r.relation.unwrap().alignments.len(), 2);
}

#[test]
fn an_unenumerated_private_word_cannot_be_a_difference_or_a_proof() {
    let mut p = Example::new();
    p.entry
        .defs
        .push(Def::DeclareConst(local(), Ty::BitVec(64)));
    p.append(
        site(1, "finish"),
        Fields::from([("action".into(), Value::Symbolic(local()))]),
    );
    let r = analyze(&p, &p, &InputContract::fixed_length(8));
    assert_eq!(r.decision, Decision::Review);
    assert!(r.reason.unwrap().contains("private"));
    assert!(r.relation.is_none() && r.refinement.is_none());
}
#[test]
fn equal_symbol_ids_in_distinct_scopes_are_independent() {
    let mut p = Example::new();
    for i in 1..=2 {
        let mut cut = p.entry.clone();
        cut.branch = i;
        cut.defs.push(Def::DeclareConst(local(), Ty::BitVec(1)));
        let ext = Sym::from_u32(1100 + i as u32);
        cut.defs.push(Def::DefineConst(
            ext,
            E::ZeroExtend(63, E::Var(local()).into()),
        ));
        let val = Value::Symbolic(ext);
        if i == 1 {
            p.push(site(1, W), None, cut, memory(0, 1, val));
        } else {
            p.push(
                site(2, "finish"),
                Some(0),
                cut,
                Fields::from([("action".into(), val)]),
            );
        }
    }
    let q = private_bit(false, false);
    let result = run(&q, &p);
    assert_eq!(result.private_widths[1], [1, 1]);
    assert_eq!(result.decision, Decision::JointConflict);
    let rel = result.relation.as_ref().unwrap();
    assert!(rel.conflict.is_some());
    let mut data = serde_json::to_value(&result).unwrap();
    data["relation"]["conflict"][0]["sample"]["events"][1]["1"]["fields"]["action"] = json!(999);
    assert!(replay(&q, &p, &InputContract::fixed_length(8), &data).is_err());
}

#[test]
fn private_domain_boundary_cannot_be_silently_truncated() {
    fn low_bit(w: u32) -> Example {
        let mut p = Example::new();
        let var = Sym::from_u32(1220);
        let value = Sym::from_u32(1221);
        p.entry.defs.push(Def::DeclareConst(var, Ty::BitVec(w)));
        let bit = E::Extract(0, 0, E::Var(var).into());
        p.entry
            .defs
            .push(Def::DefineConst(value, E::ZeroExtend(63, bit.into())));
        p.append(
            site(1, "finish"),
            Fields::from([("action".into(), Value::Symbolic(value))]),
        );
        p
    }
    let small = low_bit(1);
    let c = InputContract::fixed_length(8);
    let ok = analyze(&low_bit(8), &small, &c);
    assert_eq!(ok.decision, Decision::Conditional, "{:?}", ok.reason);
    assert_eq!(ok.terminals[0].len(), 256);
    assert_eq!(ok.refinement.unwrap().verdict, Verdict::Conditional);
    assert!(ok.private_coverage.iter().all(Option::is_none));
    let large = run(&low_bit(9), &small);
    assert_eq!(large.decision, Decision::Conditional, "{:?}", large.reason);
    assert_eq!(large.shared.unwrap().verdict, SharedVerdict::Conditional);
    assert_eq!(large.terminals[0].len(), 2);
    let cover = large.private_coverage[0].as_ref().unwrap();
    assert_eq!(cover.representatives, [0, 1]);
    assert_eq!(cover.chunks.len(), 2);
    assert!(large.private_coverage[1].is_none());
    let outside = analyze(&low_bit(17), &small, &c);
    assert_eq!(outside.decision, Decision::Review);
    assert!(outside.reason.unwrap().contains("private bit budget"));
    assert!(outside.relation.is_none() && outside.refinement.is_none());
}

#[test]
fn missing_private_arm_and_unresolved_input_frontier_remain_open() {
    let mut p = Example::new();
    let bit = Sym::from_u32(3230);
    p.entry.defs.push(Def::DeclareConst(bit, Ty::Bool));
    p.push(
        site(1, "finish"),
        None,
        p.entry.arm(E::Var(bit), false),
        action(1),
    );
    let c = InputContract::fixed_length(8);
    let r = analyze(&p, &p, &c);
    assert_eq!(r.decision, Decision::Review);
    assert!(r.relation.is_none());
    let q = program(&[(R, 0, 1, 7), (R, 0, 1, 7)]);
    let old = verify(&q, &q, &c);
    assert!(old.left.counts.unknown > 0);
    assert!(old.left.percentages.is_none() && old.right.percentages.is_none());
    assert!(old.left.counts.percentage(Equivalent).is_none());
}

#[test]
fn changing_an_earlier_logical_input_cannot_be_hidden_by_cached_models() {
    // Same shared byte and same two role projections. At exactly one
    // value of bit 0, the final event contradicts the private write.
    let left = private_bit(false, false);
    let mut right = private_bit(false, false);
    let sym = Sym::from_u32(982);
    let var = E::Var(Sym::from_u32(980));
    right.entry.defs.pop();
    let bit = E::Ite(
        right.entry.bit(0).into(),
        E::Bvnot(var.clone().into()).into(),
        var.into(),
    );
    right
        .entry
        .defs
        .push(Def::DefineConst(sym, E::ZeroExtend(63, bit.into())));
    for event in &mut right.events {
        event.prefix = right.entry.clone();
    }
    let r = run(&left, &right);
    assert_eq!(r.decision, Decision::JointConflict, "{:?}", r.reason);
    let rel = r.relation.unwrap();
    let bad = &rel.conflict.unwrap()[0].sample;
    assert_eq!(bad.input["packet_0"] & 1, 1);
    for i in [0, 2] {
        let events = &bad.events[1];
        assert_ne!(
            events[&i].fields["value"],
            events[&(i + 1)].fields["action"]
        );
    }
    let mut c = InputContract::fixed_length(8);
    c.fixed_inputs.insert("packet_0".into(), 2);
    assert_eq!(analyze(&left, &right, &c).decision, Decision::Conditional);
}
#[test]
fn two_disjoint_fragments_can_require_moves_in_both_words() {
    // The two narrow parts of each read straddle unrelated work.
    let a = program(&[(R, 0, 1, 1), (W, 7, 1, 9), (R, 1, 1, 2), (R, 3, 2, 0x403)]);
    let b = program(&[(R, 3, 1, 3), (W, 7, 1, 9), (R, 4, 1, 4), (R, 0, 2, 0x201)]);
    let r = run(&a, &b);
    let proof = r.refinement.unwrap();
    assert_eq!(proof.verdict, Verdict::Conditional);
    assert!(proof.plans[0].swaps.iter().all(|v| !v.is_empty()));
    let changed = program(&[(R, 3, 1, 3), (W, 7, 1, 9), (R, 4, 1, 5), (R, 0, 2, 0x201)]);
    assert_eq!(
        run(&a, &changed).refinement.unwrap().verdict,
        Verdict::Review
    );
}

#[test]
fn absent_endpoints_stay_in_the_original_denominator() {
    let mut a = Example::new();
    let mut b = Example::new();
    for p in [&mut a, &mut b] {
        for yes in [true, false] {
            let cut = p.entry.arm(p.entry.bit(0), yes);
            p.push(
                site(if yes { 2 } else { 3 }, "finish"),
                None,
                cut,
                action(1),
            );
        }
    }
    b.events[0].fields = action(2);
    let mut c = InputContract::fixed_length(8);
    c.fixed_inputs.insert("packet_0".into(), 1);
    let result = analyze(&a, &b, &c);
    assert_eq!(result.decision, Decision::Partial, "{:?}", result.reason);
    for side in &result.relation.as_ref().unwrap().directories {
        assert_eq!(side.counts.total, 2);
        assert_eq!(side.counts.different, 1);
        assert_eq!(side.counts.equivalent, 1);
        assert_eq!(side.rates.as_ref().unwrap().agreement, 0.5);
        assert!(!side.roles[1].reachable);
    }
    let empty = analyze(
        &program(&[]),
        &{
            let mut other = Example::new();
            other.append(site(1, "finish"), action(2));
            other
        },
        &c,
    );
    let rel = empty.relation.unwrap();
    assert_eq!(rel.directories[0].rates.as_ref().unwrap().agreement, 0.0);
    assert!(rel.example.is_none());
    assert!(!rel.accepts(&BTreeSet::new()));
}

#[test]
fn repeated_write_blocks_identical_value_read_crossings() {
    let a = program(&[(R, 0, 1, 7), (W, 0, 1, 7), (R, 0, 1, 7)]);
    let r = run(&a, &a);
    let rel = r.relation.unwrap();
    assert_eq!(rel.supported.len(), 4); // two original reads, the write, finish
    assert_eq!(rel.order_tests.len(), 2);
    assert!(rel.directories[0].roles.iter().all(|t| t.peers.len() == 1));
}

#[test]
fn both_directions_must_have_a_single_peer_and_all_plans() {
    let mut left = Example::new();
    let mut right = Example::new();
    for p in [&mut left, &mut right] {
        p.exclusive = true;
        let read = p.push(site(1, R), None, p.entry.clone(), memory(0, 1, bits(7, 8)));
        p.push(site(2, "finish"), Some(read), p.entry.clone(), action(1));
    }
    let extra = right.push(
        site(1, R),
        None,
        right.entry.clone(),
        memory(0, 1, bits(3, 8)),
    );
    right.push(
        site(2, "finish"),
        Some(extra),
        right.entry.clone(),
        action(1),
    );
    let result = run(&left, &right);
    let rel = result.relation.unwrap();
    assert_eq!(rel.rejected.len(), 1);
    assert!(!rel.rejected[0].from_left);
    assert_eq!(rel.rejected[0].against, vec![[1, 0]]);
    assert_eq!(result.refinement.unwrap().verdict, Verdict::Review);
}
#[test]
fn removing_all_samples_cannot_turn_success_into_a_replayable_review() {
    let p = program(&[(R, 0, 1, 7)]);
    let c = InputContract::fixed_length(8);
    let mut data = serde_json::to_value(analyze(&p, &p, &c)).unwrap();
    let trace = &mut data["refinement"];
    trace["samples"] = json!([]);
    trace["plans"] = json!([]);
    trace["verdict"] = json!("Review");
    trace["reason"] = json!("missing plan sample");
    assert!(replay(&p, &p, &c, &data).is_err());
}
#[test]
fn long_repeated_words_take_the_first_eligible_copy_in_rank_order() {
    let build = |reverse: bool| {
        let mut p = Example::new();
        p.exclusive = true;
        for n in 0..320 {
            let off = ((n % 2) as u64) ^ u64::from(reverse);
            p.append(site(off + 1, R), memory(off, 1, bits(off + 10, 8)));
        }
        p.finish();
        p
    };
    let result = run(&build(false), &build(true));
    assert_eq!(
        result.decision,
        Decision::Conditional,
        "{:?}",
        result.reason
    );
    let cert = result.refinement.unwrap();
    assert_eq!(cert.verdict, Verdict::Conditional, "{:?}", cert.reason);
    assert_eq!(cert.plans.len(), 1);
    assert_eq!(cert.plans[0].swaps[1].len(), 160);
    assert_eq!(cert.plans[0].steps.len(), 321);
}

#[path = "joint/segments.rs"]
mod segments;
#[path = "joint/shared.rs"]
mod shared;
#[path = "joint/transfers.rs"]
mod transfers;
