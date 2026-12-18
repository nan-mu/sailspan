//! Original inputs remain queryable at every prefix. They need not occur
//! among the operands of an unrelated local expression.
#[path = "common/assembly.rs"]
pub mod assembly;
use assembly::xdp;
use sailspan::whole_model::{
    Limits,
    inference::{InputOperand, analyze_xdp},
};
use std::collections::HashSet;

#[test]
fn local_symbols_do_not_reintroduce_other_fields_of_the_entry() {
    let code = xdp("r0 = 2\nexit");
    let run = analyze_xdp(
        &code,
        &Limits {
            packet_capacity: 7,
            ..Default::default()
        },
        None,
    )
    .unwrap();
    assert!(run.pending.is_empty() && run.faults.is_empty());
    assert_eq!(
        run.forest
            .query("finish")
            .expect("confirmed observation")
            .leaves
            .len(),
        1
    );
    for node in &run.forest.instances {
        let expected: HashSet<_> = node
            .input
            .operands
            .keys()
            .filter_map(|&op| node.input.operand_value(op))
            .flat_map(|val| val.symbolic_variables())
            .collect();
        assert_eq!(node.input.i, expected);
        for name in ["packet_6", "ctx_15", "packet_length"] {
            let v = &node.output.global.original[name];
            assert!(!v.symbolic_variables().is_empty());
            for id in v.symbolic_variables() {
                assert!(
                    !node.input.i.contains(&id),
                    "{name} leaked into a constant return"
                );
                assert_eq!(
                    node.input.global.symbols[&id],
                    node.output.global.symbols[&id]
                );
            }
        }
    }
}

#[test]
fn reads_reached_only_after_a_definite_write_are_not_live_on_entry() {
    let code = xdp("r4 = 2\nr0 = r4\nexit");
    let run = analyze_xdp(
        &code,
        &Limits {
            packet_capacity: 0,
            ..Default::default()
        },
        None,
    )
    .unwrap();
    assert!(run.pending.is_empty() && run.faults.is_empty());
    let source = &run.forest.program.sources[&0];
    let r4 = |op: &InputOperand| matches!(op,InputOperand::Frame(slot) if slot.index==Some(4));
    assert!(
        source
            .factors
            .iter()
            .skip(1)
            .any(|step| step.operands.inputs.iter().any(r4))
    );
    assert!(!source.operands.inputs.iter().any(r4));
    let node = run.forest.instances.iter().find(|i| i.source == 0).unwrap();
    assert!(!node.input.operands.keys().any(r4));
    assert_eq!(
        run.forest
            .query("finish")
            .expect("confirmed observation")
            .leaves
            .len(),
        1
    );
}

#[test]
fn inherited_pointer_terms_still_explain_a_read_after_the_source_gpr_is_reused() {
    use isla_lib::{
        primop_util::smt_value,
        smt::{SmtResult, smtlib::bits64},
        source_loc::SourceLoc,
    };
    use sailspan::whole_model::inference::Expression as E;
    let program = "
        r0 = 2
        r6 = *(u32 *)(r1 + 0)
        r2 = *(u32 *)(r1 + 4)
        r4 = *(u8 *)(r1 + 8)
        r4 &= 1
        r6 += r4
        r4 = 0
        r3 = r6
        r3 += 1
        if r3 > r2 goto done
        r0 = *(u8 *)(r6 + 0)
    done:
        exit";
    let spill = program
        .replace("r3 += 1", "r3 += 1\n*(u64 *)(r10 - 8) = r6\nr6 = 0")
        .replace(
            "r0 = *(u8 *)(r6 + 0)",
            "r6 = *(u64 *)(r10 - 8)\nr0 = *(u8 *)(r6 + 0)",
        );
    for source in [program, &spill] {
        let code = xdp(source);
        let run = analyze_xdp(
            &code,
            &Limits {
                packet_capacity: 2,
                ..Default::default()
            },
            Some(&std::collections::BTreeMap::from([(
                "packet_length".into(),
                2,
            )])),
        )
        .unwrap();
        assert!(run.faults.is_empty());
        if let Some(pending) = run.forest.pending.first() {
            panic!("unresolved access: {}", pending.detail);
        }
        let read = run
            .forest
            .query("packet_read")
            .expect("confirmed observation");
        assert!(!read.leaves.is_empty());
        let term = |v: &_| smt_value(v, SourceLoc::unknown()).unwrap();
        for r in read.references() {
            let event = run.forest.occurrence(r).unwrap();
            let g = &event.relation.global;
            let index = E::Extract(0, 0, term(&g.original["ctx_8"]).into());
            let byte = E::Ite(
                E::Eq(index.into(), bits64(0, 1).into()).into(),
                term(&g.original["packet_0"]).into(),
                term(&g.original["packet_1"]).into(),
            );
            let value = term(&event.event.fields["value"]);
            let mismatch = E::Neq(byte.into(), value.into());
            assert_eq!(g.check(&E::Bool(true)).unwrap(), SmtResult::Sat);
            assert_eq!(g.check(&mismatch).unwrap(), SmtResult::Unsat);
        }
    }
}
