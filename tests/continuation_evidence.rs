use sailspan::whole_model::{
    Binding, Limits, Rv32Format,
    inference::{self, Forest, InstanceId},
};
#[path = "common/assembly.rs"]
mod assembly;
fn visits(f: &Forest, pc: u64) -> Vec<(InstanceId, InstanceId)> {
    f.instances
        .iter()
        .enumerate()
        .filter(|(_, n)| n.source == pc && n.steps > 0)
        .map(|(i, _)| {
            (
                i,
                f.continuation_origin(f.instance_ref(i).unwrap())
                    .unwrap()
                    .index,
            )
        })
        .collect()
}
#[test]
fn a_dead_prior_operand_does_not_split_the_same_output() {
    for (initial, loop_value) in [(1, 3), (1, 2), (2, 3)] {
        let p = assembly::xdp(&format!(
            "r0=2\nr6={initial}\ngoto arm_a\narm_a: r6=2\ngoto shared\nshared: r6={loop_value}\ngoto arm_a"
        ));
        let g = inference::analyze_xdp(
            &p,
            &Limits {
                max_steps: 19,
                ..Default::default()
            },
            None,
        )
        .unwrap();
        let f = &g.forest;
        let group = visits(f, 5 * 8);
        assert_eq!(group.len(), 4);
        assert!(
            group.iter().all(|(_, r)| *r == group[0].0),
            "initial={initial} tail={loop_value} origins {group:?}"
        );
        assert_eq!(f.pending.len(), 1);
        assert!(f.instances.iter().all(|n| !n.terminated));
        for w in group.windows(2) {
            let n = &f.instances[w[1].0];
            let a = n.predecessor.as_ref().unwrap().predecessor;
            assert_eq!(
                f.instances[a].predecessor.as_ref().unwrap().predecessor,
                w[0].0
            );
            assert_ne!(n.arrival, f.instances[w[0].0].arrival);
        }
    }
}
#[test]
fn coordinate_only_program_counters_align_but_live_responses_do_not() {
    for (body, share) in [
        ("r6=r7", true),
        ("r6=r7\nr6 ^= 255", false),
        ("r5=r7\nr6=r7", false),
    ] {
        let p = assembly::xdp(&format!(
            "r7=*(u8 *)(r1+8)
        r5=r7
        r6=0
        goto arm_a
        arm_a: r6=r7
        goto shared
        arm_b: {body}
        goto shared
        shared: r6=0
        goto arm_b"
        ));
        let g = inference::analyze_xdp(
            &p,
            &Limits {
                max_steps: 22,
                ..Default::default()
            },
            None,
        )
        .unwrap();
        let f = &g.forest;
        let pc = 8 * (7 + body.lines().count() as u64);
        let group = visits(f, pc);
        assert!(group.len() > 1);
        let a = &f.instances[f.instances[group[0].0]
            .predecessor
            .as_ref()
            .unwrap()
            .predecessor];
        let b = &f.instances[f.instances[group[1].0]
            .predecessor
            .as_ref()
            .unwrap()
            .predecessor];
        assert_ne!(a.source, b.source);
        assert_eq!(
            f.instances[group[0].0].input.global.state
                == f.instances[group[1].0].input.global.state,
            !body.contains("^=")
        );
        assert_eq!(group[1].1 == group[0].0, share);
    }
}

#[test]
fn disjoint_inputs_at_the_same_join_do_not_share_an_expansion() {
    use isla_lib::{
        primop_util::smt_value,
        smt::{
            SmtResult,
            smtlib::{Exp, bits64},
        },
        source_loc::SourceLoc,
    };
    let code = assembly::xdp(
        "r7=*(u8 *)(r1+8)
        r3=r7
        r3 &= 1
        if r3==0 goto even
        r6=r7
        goto shared
    even:
        r6=r7
        goto shared
    shared:
        r0=r6
        exit",
    );
    let result = inference::analyze_xdp(&code, &Limits::default(), None).unwrap();
    let f = &result.forest;
    let joins = visits(f, 64);
    assert_eq!(joins.len(), 2);
    let mut parity = Vec::new();
    for (instance, origin) in joins {
        assert_eq!(instance, origin);
        let x = &f.instances[instance].input.global;
        let input = smt_value(&x.original["ctx_8"], SourceLoc::unknown()).unwrap();
        let odd = Exp::Eq(Exp::Extract(0, 0, input.into()).into(), bits64(1, 1).into());
        assert_eq!(x.check(&Exp::Bool(true)).unwrap(), SmtResult::Sat);
        let positive = x.check(&odd).unwrap();
        let negative = x.check(&Exp::Not(odd.into())).unwrap();
        assert!(matches!(
            (positive, negative),
            (SmtResult::Sat, SmtResult::Unsat) | (SmtResult::Unsat, SmtResult::Sat)
        ));
        parity.push(positive);
    }
    assert_ne!(parity[0], parity[1]);
}

#[test]
fn a_program_counter_used_as_data_is_not_just_an_edge_coordinate() {
    use isla_lib::{
        primop_util::smt_value,
        smt::{
            SmtResult,
            smtlib::{Exp, bits64},
        },
        source_loc::SourceLoc,
    };
    let body = assembly::assemble(
        "jal zero,first
    first: auipc a0,0
        jal zero,shared
    other: auipc a0,0
        jal zero,shared
    shared:
        mv a0,zero
        jal zero,other",
    );
    let mut b = Binding::rv32_raw("0".into(), Rv32Format::Im);
    b.code_base = 0x8000;
    let l = Limits {
        max_steps: 12,
        ..Default::default()
    };
    let g = inference::infer(&body, None, &b, &l, &Default::default()).unwrap();
    let f = &g.forest;
    let group = visits(f, 0x8014);
    assert!(group.len() >= 2);
    for (&(id, origin), pc) in group.iter().zip([0x8004, 0x800c]) {
        assert_eq!(id, origin);
        let entry = &f.instances[id].input.global;
        let a0 = smt_value(&entry.state["x10"], SourceLoc::unknown()).unwrap();
        assert_eq!(entry.check(&Exp::Bool(true)).unwrap(), SmtResult::Sat);
        assert_eq!(
            entry
                .check(&Exp::Neq(a0.into(), bits64(pc, 32).into()))
                .unwrap(),
            SmtResult::Unsat
        );
    }
}
