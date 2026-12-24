//! Exercise both Sail models through one sequence of production calls.
//! The common input is a symbolic packet of length 0..=2.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use sailspan::whole_model;

use assembly::{assemble, xdp};
use isla_lib::{
    executor::TaskId,
    ir::Val,
    smt::{
        SmtResult,
        smtlib::{Exp, bits64},
    },
};
use sailspan::whole_model::{
    Binding, Limits, Rv32Format,
    ebpf::xdp_binding,
    inference::{self, Arm, Inference},
    tree_verification::{InputContract, ObservationIndex, Verdict, effects, verify},
};

fn run(bytes: &[u8], binding: &Binding, limits: &Limits) -> Inference {
    let graph = inference::source_graph(bytes, None, binding, limits).unwrap();
    // Require both arms of the branch without prescribing an instruction partition.
    assert!(graph.migrations.values().any(|m| {
        [Arm::Taken, Arm::Fallthrough]
            .iter()
            .all(|arm| m.edges.iter().any(|e| e.arm == *arm))
    }));
    let forward = inference::with_sources(bytes, None, binding, limits, None, |mut src| {
        src.compile_all();
        assert!(src.nodes().decode.constructors == graph.decode.constructors);
        assert_eq!(src.nodes().decode.roles, graph.decode.roles);
        assert_eq!(src.nodes().decode.outer_exits, graph.decode.outer_exits);
        let plan = src.build_graph();
        assert_eq!(plan.graph().predecessors, graph.predecessors);
        plan.infer()
    })
    .unwrap();
    // Finishing the index, querying histories and matching consume only
    // the just-produced evidence. No local compiler is available here.
    let before = TaskId::fresh().as_usize();
    let mut inference = forward.finish();
    inference.forest.program = Default::default();
    inference.validate().unwrap();
    let forest = &inference.forest;
    assert!(inference.faults.is_empty());
    let entry = forest.entry.as_ref().unwrap();
    let Val::Symbolic(length) = entry.original["packet_length"] else {
        panic!("expected free length")
    };
    let empty = Exp::Eq(Exp::Var(length).into(), bits64(0, 64).into());
    let mut returns = 0;
    for (&site, t) in &inference.trees {
        for &r in t.leaves.iter().flat_map(|l| &l.cases) {
            let current = forest.observation_case(r).unwrap();
            assert_eq!(current.occurrence.observation_key(), site);
            assert_eq!(current.history.last(), Some(&r));
            if site.kind == "finish" {
                let state = &current.occurrence.relation.global;
                let is_empty = state.check(&empty).unwrap();
                let nonempty = state.check(&Exp::Not(empty.clone().into())).unwrap();
                assert!(matches!(
                    (is_empty, nonempty),
                    (SmtResult::Sat, SmtResult::Unsat) | (SmtResult::Unsat, SmtResult::Sat)
                ));
                let n = if is_empty == SmtResult::Sat { 1 } else { 2 };
                let action = &current.occurrence.event.fields["action"];
                let term = isla_lib::primop_util::smt_value(
                    action,
                    isla_lib::source_loc::SourceLoc::unknown(),
                )
                .unwrap();
                assert_eq!(
                    state
                        .check(&Exp::Neq(term.into(), bits64(n, 64).into()))
                        .unwrap(),
                    SmtResult::Unsat
                );
                returns += 1;
            }
        }
    }
    for i in &forest.instances {
        for name in ["packet_0", "packet_1"] {
            let Val::Symbolic(sym) = entry.original[name] else {
                panic!("expected free byte")
            };
            assert!(
                !i.input.i.contains(&sym),
                "{:?} source {} includes unused {name} in its local inputs",
                binding.isa,
                i.source
            );
        }
    }
    assert_eq!(returns, if limits.max_steps == 5 { 1 } else { 2 });
    if limits.max_steps == 5 {
        let [cut] = forest.pending.as_slice() else {
            panic!("only the longer arm exhausts fuel")
        };
        assert_eq!(
            cut.condition.global.check(&empty).unwrap(),
            SmtResult::Unsat
        );
        assert_eq!(
            cut.condition.global.check(&Exp::Not(empty.into())).unwrap(),
            SmtResult::Sat
        );
    } else {
        assert!(inference.pending.is_empty());
    }
    assert_eq!(TaskId::fresh().as_usize(), before + 1);
    inference
}

#[test]
fn both_bindings_share_the_static_forward_and_read_only_interfaces() {
    let ebpf = xdp(
        "r2 = *(u32 *)(r1 + 4)\nr1 = *(u32 *)(r1 + 0)\nr0 = 1\nif r1 == r2 goto done\nr0 = 2\ndone:\nexit",
    );
    let (left, _) = xdp_binding(&ebpf).unwrap();
    let rv = assemble(
        ".option rvc\nlw a1,4(a0)\nlw a2,0(a0)\nli a0,1\nbeq a1,a2,done\n.option rvc\nli a0,2\ndone:\nret",
    );
    let mut right = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    right.code_base = 0x8000;
    for max_steps in [6, 5] {
        let limits = Limits {
            packet_capacity: 2,
            max_steps,
            ..Default::default()
        };
        let right = returns::leaf(&right, &limits, &rv, &[rv.len() as u64 - 2]);
        let [a, b] =
            [(&ebpf, &left), (&rv, &right)].map(|(bytes, binding)| run(bytes, binding, &limits));
        let c = InputContract::from_limits(&limits);
        let before = TaskId::fresh().as_usize();
        let report = effects::analyze(&a, &b, &c);
        if max_steps == 5 {
            assert_eq!(report.verdict, effects::Verdict::Review, "{report:?}");
            // Only the zero-length branch reaches finish within five steps.
            // Its contract excludes both native pending frontiers.
            let mut narrow = c.clone();
            narrow.fixed_inputs.insert("packet_length".into(), 0);
            let completed = effects::analyze(&a, &b, &narrow);
            assert_eq!(
                completed.verdict,
                effects::Verdict::Equivalent,
                "{completed:?}"
            );
        } else {
            assert_eq!(report.verdict, effects::Verdict::Equivalent, "{report:?}");
        }
        for (x, y) in [(&a, &b), (&b, &a)] {
            let report = verify(x, y, &c);
            let expected = if max_steps == 6 {
                Verdict::Equivalent
            } else {
                Verdict::Unknown
            };
            assert_eq!(report.verdict, expected, "{:?}", report.obligations);
            if max_steps == 6 {
                assert_eq!(report.left.counts.equivalent, 3);
                assert_eq!(report.right.counts.equivalent, 3);
            }
        }
        assert_eq!(TaskId::fresh().as_usize(), before + 1);
    }
}
