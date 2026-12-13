use super::{BTreeMap, Cut, Def, E, Example, InputContract, Sym, Ty, Value, action, bits64, site};
use sailspan::whole_model::tree_verification::lengths::{
    Class,
    Coverage::{self, *},
    Extension, Hull, cover, lower_bound, replay,
};

fn identity(_: &Example, r: usize) -> Class<'_, Cut, usize> {
    Ok((r, vec![]))
}

fn input(cut: &Cut, name: &str) -> E {
    let Value::Symbolic(s) = cut.inputs[name] else {
        panic!()
    };
    E::Var(s)
}

fn branches(name: &str) -> Example {
    // The first outcome is guaranteed on a short packet. On a longer
    // packet the guard depends on one byte of the packet or the context.
    let mut p = Example::new();
    let short = E::Bvult(
        input(&p.entry, "packet_length").into(),
        bits64(4, 64).into(),
    );
    let zero = E::Eq(input(&p.entry, name).into(), bits64(0, 8).into());
    let choice = E::Or(short.into(), zero.into());
    for yes in [false, true] {
        p.push(
            site(16, "finish"),
            None,
            p.entry.arm(choice.clone(), yes),
            action(2),
        );
    }
    p
}

#[test]
fn extending_the_packet_may_need_a_fresh_byte() {
    let p = branches("packet_3");
    let c = InputContract::new(8);
    let answer = cover(&p, &c, &[4], 8, identity);
    let Covered(ref extensions) = answer else {
        panic!("{answer:?}")
    };
    assert!(extensions.iter().any(|x| x.fill.get(&3) == Some(&0)));
    replay(&p, &c, &[4, 4], identity, &answer).unwrap();
    assert!(replay(&p, &c, &[4], identity, &Covered(vec![])).is_err());
    assert!(replay(&p, &c, &[5], identity, &answer).is_err());
    assert!(matches!(cover(&p, &c, &[4], 0, identity), Unknown(_)));
    assert!(matches!(cover(&p, &c, &[3, 4], 0, identity), Covered(_)));
}

#[test]
fn a_completion_cannot_overwrite_a_common_byte_or_context() {
    let c = InputContract::new(8);
    for name in ["packet_0", "ctx_8"] {
        let p = branches(name);
        let answer = cover(&p, &c, &[4, 7], 8, identity);
        let Uncovered(ref gap) = answer else {
            panic!("{answer:?}")
        };
        assert!(gap.source["packet_length"] < 4);
        if name == "packet_0" {
            assert!(gap.source["packet_length"] > 0)
        }
        assert_ne!(gap.source[name], 0);
        replay(&p, &c, &[7, 4], identity, &answer).unwrap();
        assert!(replay(&p, &c, &[3, 4, 7], identity, &answer).is_err());
        let mut forged = gap.clone();
        forged.source.insert(name.into(), 0);
        assert!(replay(&p, &c, &[7, 4], identity, &Uncovered(forged)).is_err());
        let bad = Covered(vec![Extension {
            length: 4,
            fill: BTreeMap::from([(0, 0)]),
        }]);
        assert!(replay(&p, &c, &[4, 7], identity, &bad).is_err());
        // Both outcomes return 2. Coarsening intentionally changes the question.
        assert!(matches!(
            cover(&p, &c, &[7], 0, |_, _| Ok(((), vec![]))),
            Covered(_)
        ));
    }
}

#[test]
fn both_markers_must_use_one_representative() {
    let mut p = Example::new();
    let mut values = Vec::new();
    for n in [7, 8] {
        let number = Sym::from_u32(1200 + n as u32);
        p.entry.defs.push(Def::DefineConst(
            number,
            E::Ite(
                E::Eq(
                    input(&p.entry, "packet_length").into(),
                    bits64(n, 64).into(),
                )
                .into(),
                bits64(1, 8).into(),
                bits64(0, 8).into(),
            ),
        ));
        values.push(Value::Symbolic(number));
    }
    p.finish();
    let mut c = InputContract::new(8);
    c.min_packet_length = 6;
    for value in &values {
        assert!(matches!(
            cover(&p, &c, &[7, 8], 0, |p, _| Ok(((), vec![(&p.entry, value)]))),
            Covered(_)
        ));
    }
    let both = |_: &Example, _| Ok(((), values.iter().map(|v| (&p.entry, v)).collect::<Vec<_>>()));
    let answer = cover(&p, &c, &[7, 8], 0, both);
    let Uncovered(ref gap) = answer else {
        panic!("{answer:?}")
    };
    assert_eq!(gap.source["packet_length"], 6);
    assert_eq!(gap.fields, [(8, 0), (8, 0)]);
    replay(&p, &c, &[7, 8], both, &answer).unwrap();
    for (w, n) in [(8, 1), (8, 256), (0, 0), (64, 0)] {
        let mut changed = gap.clone();
        changed.fields[0] = (w, n);
        assert!(replay(&p, &c, &[7, 8], both, &Uncovered(changed)).is_err());
    }
    assert!(matches!(cover(&p, &c, &[6, 7, 8], 0, both), Covered(_)));
}

#[test]
fn coverage_requires_complete_cuts_and_a_nonempty_domain() {
    let mut p = Example::new();
    p.finish();
    let mut c = InputContract::new(8);
    let empty = cover(&p, &c, &[], 0, identity);
    assert!(matches!(empty, Uncovered(_)));
    replay(&p, &c, &[], identity, &empty).unwrap();
    let marker = Sym::from_u32(1201);
    let private = Value::Symbolic(marker);
    let mut cut = p.entry.clone();
    cut.defs.push(Def::DeclareConst(marker, Ty::BitVec(8)));
    let answer = cover(&p, &c, &[8], 1, |_, _| Ok(((), vec![(&cut, &private)])));
    assert!(matches!(answer, Unknown(_)));
    let partial = p.entry.arm(p.entry.bit(0), true);
    let answer = cover(&p, &c, &[8], 1, |_, _| {
        Ok(((), vec![(&partial, &partial.inputs["packet_0"])]))
    });
    assert!(matches!(answer, Unknown(_)));
    assert!(matches!(cover(&p, &c, &[9], 1, identity), Unknown(_)));
    c.fixed_inputs.insert("packet_length".into(), 7);
    assert!(matches!(cover(&p, &c, &[8], 1, identity), Unknown(_)));
    let wrong = Coverage::Covered(vec![Extension {
        length: 7,
        fill: BTreeMap::from([(8, 42)]),
    }]);
    assert!(replay(&p, &c, &[7], identity, &wrong).is_err());
    c.fixed_inputs.insert("packet_1".into(), 3);
    let wrong = Covered(vec![Extension {
        length: 7,
        fill: BTreeMap::from([(1, 4)]),
    }]);
    assert!(replay(&p, &c, &[7], identity, &wrong).is_err());
    assert!(matches!(cover(&p, &c, &[7], 0, identity), Covered(_)));
    p.pending = Some(p.entry.clone());
    let answer = cover(&p, &c, &[7], 0, identity);
    assert!(matches!(answer, Unknown(_)));
    assert!(replay(&p, &c, &[7], identity, &answer).is_err());
    p.pending = None;
    c.min_packet_length = 8;
    assert!(matches!(cover(&p, &c, &[], 0, identity), Unknown(_)));
}

#[test]
fn length_support_can_have_holes_and_duplicate_witnesses() {
    let mut p = Example::new();
    let four = E::Eq(
        input(&p.entry, "packet_length").into(),
        bits64(4, 64).into(),
    );
    for yes in [false, true] {
        p.push(
            site(16, "finish"),
            None,
            p.entry.arm(four.clone(), yes),
            action(2),
        );
    }
    let c = InputContract::new(8);
    let Uncovered(middle) = cover(&p, &c, &[0, 8], 0, identity) else {
        panic!()
    };
    let Uncovered(outside) = cover(&p, &c, &[4], 0, identity) else {
        panic!()
    };
    let list = [middle.clone(), outside, middle.clone()];
    let bound = lower_bound(&p, &c, &list, identity).unwrap();
    assert_eq!(
        bound.hulls,
        [
            Hull { first: 4, last: 4 },
            Hull { first: 0, last: 8 },
            Hull { first: 4, last: 4 }
        ]
    );
    // The two actual supports are disjoint. Their hulls overlap, so
    // this particular lower bound certifies only one necessary length.
    assert_eq!(bound.disjoint.len(), 1);
    let mut bad = middle;
    bad.source.insert("packet_length".into(), 5);
    assert!(lower_bound(&p, &c, &[bad], identity).is_err());
}

#[test]
fn support_preserves_only_the_current_common_prefix() {
    let p = branches("packet_0");
    let c = InputContract::new(8);
    // At length zero an extension may freely change byte zero. Allow
    // a completion before searching for a genuine uncovered input.
    let result = cover(&p, &c, &[4, 8], 8, identity);
    let Uncovered(a) = result else {
        panic!("{result:?}")
    };
    let Uncovered(b) = cover(&p, &c, &[0, 3], 0, identity) else {
        panic!()
    };
    let bound = lower_bound(&p, &c, &[a, b], identity).unwrap();
    assert_eq!(
        bound.hulls,
        [Hull { first: 0, last: 3 }, Hull { first: 4, last: 8 }]
    );
    assert_eq!(bound.disjoint.len(), 2);
    let q = branches("packet_3");
    let mut d = InputContract::new(8);
    d.min_packet_length = 2;
    let Uncovered(w) = cover(&q, &d, &[], 0, identity) else {
        panic!()
    };
    let mut short = w;
    short.source.insert("packet_length".into(), 2);
    short.source.insert("packet_3".into(), 7);
    // At a longer length the fourth byte can be chosen independently.
    short.origin = 1;
    let b = lower_bound(&q, &d, &[short], identity).unwrap();
    assert_eq!(b.hulls, [Hull { first: 2, last: 8 }]);
}
#[test]
fn a_private_choice_cannot_select_the_missing_class() {
    let mut p = Example::new();
    p.finish();
    let cut = &mut p.events[0].prefix;
    let secret = Sym::from_u32(2002);
    let result = Sym::from_u32(2003);
    cut.defs.push(Def::DeclareConst(secret, Ty::BitVec(8)));
    cut.defs.push(Def::DefineConst(
        result,
        E::Ite(
            E::Eq(input(cut, "packet_length").into(), bits64(4, 64).into()).into(),
            E::Var(secret).into(),
            bits64(0, 8).into(),
        ),
    ));
    let result = Value::Symbolic(result);
    let classify = |_: &Example, _| Ok(((), vec![(&p.events[0].prefix, &result)]));
    let mut c = InputContract::new(8);
    // At length 4 the choice can make the marker differ from every
    // representative. This deterministic checker must decline the class.
    assert!(matches!(cover(&p, &c, &[7], 1, classify), Unknown(_)));
    // Restricting the legal domain proves irrelevance of the same choice.
    c.min_packet_length = 5;
    let valid = cover(&p, &c, &[7], 0, classify);
    assert!(matches!(valid, Covered(_)));
    replay(&p, &c, &[7], classify, &valid).unwrap();
    c.min_packet_length = 4;
    assert!(replay(&p, &c, &[7], classify, &valid).is_err());
}
