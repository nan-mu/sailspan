use super::*;

fn crossed_splits(left: bool) -> Example {
    let mut p = start();
    let append = |p: &mut Example, wide: bool| {
        if wide {
            p.append(site(201, R), memory(0, 2, bits(0, 16)));
        } else {
            for i in 0..2 {
                p.append(site(202 + i, R), memory(i, 1, bits(0, 8)));
            }
        }
    };
    append(&mut p, left);
    counter(&mut p, if left { 1 } else { 4 }, false);
    append(&mut p, !left);
    p.finish();
    p
}

#[test]
fn local_recovery_never_replaces_the_full_problem() {
    let (a, b) = (crossed_splits(true), crossed_splits(false));
    let r = check(&a, &b);
    assert_eq!(r.decision, Decision::Review);
    assert!(r.shared.is_none());
    let base = r.relation.as_ref().unwrap();
    assert!(base.example.is_none() && !base.rounds.is_empty());
    assert!(
        base.directories
            .iter()
            .all(|d| d.rates.is_none() && d.counts.equivalent == 0)
    );
    let local = r.local.as_ref().unwrap();
    assert_eq!(local.cuts.len(), 3);
    let proof = local.shared.as_ref().unwrap();
    assert_eq!(proof.verdict, SharedVerdict::Conditional);
    let chosen = proof.example.as_ref().unwrap().iter().copied().collect();
    assert!(local.relation.accepts(&chosen));
    assert_eq!(r.accepts_shared(&chosen), None);
    for s in 0..2 {
        assert_eq!(local.targets[s].len(), 3);
        assert_eq!(local.deferred[s].len(), 3);
        assert!(local.deferred[s].iter().all(|k| k.kind == R));
        let d = &local.relation.directories[s];
        assert!(!d.counts.complete && d.rates.is_none());
        assert_eq!(
            (d.counts.equivalent, d.counts.unknown, d.counts.different),
            (3, 3, [2, 8][s])
        );
    }
    let mut saved = serde_json::to_value(&r).unwrap();
    for (pointer, replacement) in [
        ("/local/cuts/0/prior", json!([])),
        ("/local/cuts/0/against", json!([])),
        ("/local/targets/0", json!([])),
        ("/local/relation/samples", json!([])),
        ("/local/shared/example", json!([])),
        ("/relation/rounds", json!([])),
    ] {
        let mut bad = saved.clone();
        *bad.pointer_mut(pointer).unwrap() = replacement;
        assert!(replay(&a, &b, &domain(), &bad).is_err(), "{pointer}");
    }
    saved.as_object_mut().unwrap().remove("local");
    assert!(replay(&a, &b, &domain(), &saved).is_err());
    let mut pretend = saved.clone();
    pretend["local_failure"] = json!("joint comparison budget exceeded");
    assert!(replay(&a, &b, &domain(), &pretend).is_err());
    saved["projection"] = json!("joint-observations-v4");
    let old = replay(&a, &b, &domain(), &saved).unwrap();
    assert!(old.local.is_none() && old.shared.is_none());
}

#[test]
fn a_count_is_required_for_every_visit_of_the_read() {
    let build = |split: bool| {
        let mut p = start();
        p.append(site(201, R), memory(2, 1, bits(0, 8)));
        if split {
            counter(&mut p, 1, false);
        }
        p.append(site(201, R), memory(2, 1, bits(0, 8)));
        if !split {
            counter(&mut p, 1, false);
        }
        p.finish();
        p
    };
    let local = check(&build(true), &build(false)).local.unwrap();
    assert_eq!(local.cuts.len(), 1);
    let cut = &local.cuts[0];
    assert_eq!(cut.prior, [[0, 0], [1, 1]]);
    assert_eq!(cut.against[0].prior, [[0, 0], [0, 0]]);
    assert_eq!(cut.against[0].rank, 1);
}

#[test]
fn a_helper_cut_cannot_erase_a_joint_conflict_or_reuse_a_veto() {
    let build = |ops: &str| {
        let mut p = start();
        for (i, op) in ops.bytes().enumerate() {
            if op == b'H' {
                counter(&mut p, 1, false);
            } else {
                p.append(
                    site(201 + i as u64, if op == b'W' { W } else { R }),
                    memory(0, 1, bits(0, 8)),
                );
            }
        }
        p.finish();
        p
    };
    let conflict = check(&build("RHW"), &build("HWR"));
    assert_eq!(conflict.decision, Decision::JointConflict);
    assert!(conflict.local.is_none() && conflict.relation.unwrap().conflict.is_some());
    let veto = check(&build("WRH"), &build("WHRW"));
    assert_eq!(veto.decision, Decision::Review);
    assert!(veto.local.is_none());
    assert!(!veto.relation.unwrap().order_tests.is_empty());
}

// A bypass of the lookup leaves no event at the read site. Each arm is
// a complete alternative on the same input.
fn alternatives(rows: &[Option<(bool, u64)>]) -> Example {
    let mut p = start();
    for &row in rows {
        p.push(
            site(200, R),
            None,
            p.entry.clone(),
            memory(7, 1, bits(0, 8)),
        );
        if let Some((before, offset)) = row {
            if !before {
                counter(&mut p, 1, false);
            }
            p.append(site(201, R), memory(offset, 1, bits(0, 8)));
            if before {
                counter(&mut p, 1, false);
            }
        } else {
            counter(&mut p, 1, false);
        }
        p.finish();
    }
    p
}

#[test]
fn the_reverse_cut_needs_all_active_peers_including_absence() {
    let (pre, post) = (Some((true, 0)), Some((false, 0)));
    let x = alternatives(&[pre, None]);
    let y = alternatives(&[post, None, pre]);
    let local = check(&x, &y).local.unwrap();
    assert_eq!(local.cuts.len(), 1);
    let cut = &local.cuts[0];
    assert!(!cut.from_left);
    assert_eq!(cut.prior, [[1, 1]]);
    assert_eq!(cut.against.len(), 2);
    assert!(cut.against.iter().any(|peer| peer.prior.is_empty()));
    let all = check(&y, &y);
    assert_eq!(all.decision, Decision::Conditional);
    assert!(all.local.is_none());
}

#[test]
fn a_read_value_and_its_prefix_must_agree_on_the_same_peer() {
    let a = alternatives(&[Some((true, 0)), Some((false, 1))]);
    let b = alternatives(&[Some((true, 1)), Some((false, 0))]);
    let r = check(&a, &b);
    assert_eq!(r.decision, Decision::Review);
    let local = r.local.expect("crossed payloads");
    assert_eq!(local.cuts.len(), 1);
    assert_eq!(local.cuts[0].against.len(), 2);
}
