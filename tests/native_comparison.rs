//! Assemble both sides locally. Inputs other than length stay symbolic.
//! Every query starts at a completed inference, including failed candidates.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use assembly::{assemble, xdp};
use isla_lib::executor::TaskId;
use sailspan::whole_model;
use sailspan::whole_model::{
    Binding, Limits, Rv32Format, inference,
    inference::{Inference, analyze_xdp},
    observation::{ObservationKey, ObservationTree, Reference},
    tree_verification::{InputContract, ObservationIndex, Report, Verdict::*, replay, verify},
};
use std::collections::BTreeMap;

fn infer_left(body: &str) -> Inference {
    let object = xdp(&format!(
        "
        r0 = 2
        r2 = *(u32 *)(r1 + 4)
        r1 = *(u32 *)(r1 + 0)
        r3 = r1
        r3 += 1
        if r3 > r2 goto end
        {body}
    end:
        exit"
    ));
    analyze_xdp(
        &object,
        &Limits {
            packet_capacity: 1,
            ..Limits::default()
        },
        Some(&BTreeMap::from([("packet_length".into(), 1)])),
    )
    .unwrap()
}

fn infer_right(body: &str, max_steps: usize) -> inference::Inference {
    let machine = assemble(&format!(
        "
        .option rvc
        lw a1, 0(a0)
        lw a2, 4(a0)
        addi t0, a1, 1
        li a0, 2
        bgtu t0, a2, done
        {body}
    done:
        ret"
    ));
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        max_steps,
        ..Limits::default()
    };
    let binding = returns::leaf(&binding, &limits, &machine, &[machine.len() as u64 - 2]);
    inference::infer(
        &machine,
        None,
        &binding,
        &limits,
        &BTreeMap::from([("packet_length".into(), 1)]),
    )
    .unwrap()
}

fn compare(a: &impl ObservationIndex, b: &impl ObservationIndex) -> Report {
    let marker = TaskId::fresh().as_usize();
    let report = verify(a, b, &InputContract::fixed_length(1));
    assert_eq!(
        TaskId::fresh().as_usize(),
        marker + 1,
        "verification launched an executor task"
    );
    report
}

fn reject_inconsistent_membership<R: Reference, P: ObservationIndex<Ref = R>>(
    producer: &mut P,
    directory: impl Fn(&mut P) -> &mut BTreeMap<ObservationKey, ObservationTree<R>>,
) {
    let (&site, tree) = directory(producer).first_key_value().unwrap();
    let original = tree.clone();
    let mut invalid = original.clone();
    invalid.leaves[0].history = usize::MAX;
    directory(producer).insert(site, invalid);
    assert!(producer.validate().is_err(), "borrowed a different arrival");

    let mut invalid = original.clone();
    invalid.leaves.push(invalid.leaves[0].clone());
    directory(producer).insert(site, invalid);
    assert!(producer.validate().is_err(), "counted a history twice");

    let mut invalid = original.clone();
    invalid.leaves[0].cases.clear();
    directory(producer).insert(site, invalid);
    assert!(
        producer.validate().is_err(),
        "accepted a leaf with no evidence"
    );

    let mut invalid = original.clone();
    invalid.pending.push(usize::MAX);
    directory(producer).insert(site, invalid);
    assert!(
        producer.validate().is_err(),
        "invented an unresolved prefix"
    );

    directory(producer).insert(site, original);
    producer.validate().unwrap();
}

#[test]
fn original_trees_survive_different_bindings_control_flow_and_intermediate_storage() {
    compare_guarded_returns();
    let mut left = infer_left(
        "
        r1 = *(u8 *)(r1 + 0)
        r0 = 1
        if r1 == 0 goto end
        r0 = 2",
    );
    // The RV version materializes a Boolean instead of jumping to a return.
    let mut same = infer_right(
        "
        lbu a0, 0(a1)
        addi sp, sp, -16
        sw a0, 0(sp)
        lw a0, 0(sp)
        addi sp, sp, 16
        snez a0, a0
        addi a0, a0, 1",
        32,
    );
    reject_inconsistent_membership(&mut left, |p| &mut p.trees);
    reject_inconsistent_membership(&mut same, |p| &mut p.trees);
    for report in [compare(&left, &same), compare(&same, &left)] {
        assert_eq!(report.verdict, Equivalent, "{report:?}");
        assert_eq!(report.exchanges.len(), 1);
        // The context projections reverse. Packet read and exit each
        // establish a later common boundary in either orientation.
        let [family] = report.families.as_slice() else {
            panic!("{report:?}")
        };
        assert_eq!((family.left_trees, family.right_trees), (4, 4));
        assert_eq!(family.cuts, [0, 2, 3, 4]);
        assert_eq!(family.separated_pairs, 5);
        assert!(report.left.counts.complete && report.right.counts.complete);
        assert_eq!(report.left.counts.equivalent, 4);
        assert_eq!(report.right.counts.equivalent, 4);
        assert!(report.witnesses.is_empty());
    }
    let changed = infer_right(
        "
        lbu t0, 0(a1)
        xori t0, t0, 1
        snez a0, t0
        addi a0, a0, 1",
        32,
    );
    let report = compare(&left, &changed);
    assert_eq!(report.verdict, Different, "{report:?}");
    for dir in [&report.left, &report.right] {
        assert_eq!(dir.counts.equivalent, 3);
        assert_eq!(dir.counts.different, 1);
        assert_eq!(dir.counts.unknown, 0);
        assert_eq!(dir.counts.percentage(Different), Some(25.0));
        assert_eq!(dir.trees[dir.first_difference.unwrap()].site.kind, "finish");
    }
    let [w] = report.witnesses.as_slice() else {
        panic!("missing unique exit witness")
    };
    let byte = report.inputs[w.input_index]["packet_0"];
    assert!(matches!(byte, 0 | 1));
    assert_eq!(w.left[0].fields["action"], byte + 1);
    assert_eq!(w.right[0].fields["action"], 2 - byte);
    assert_eq!(w.first_divergence, 0);
    let marker = TaskId::fresh().as_usize();
    let contract = InputContract::fixed_length(1);
    let rerun = |input: &BTreeMap<String, u64>| replay(&left, &changed, &contract, &[input]);
    for i in [0, 1] {
        let mut input = report.inputs[w.input_index].clone();
        input.insert("packet_0".into(), i);
        let checked = rerun(&input).unwrap();
        assert_eq!(checked.verdict, Different);
        let c = &checked.witnesses[0];
        assert_eq!(checked.inputs[c.input_index], input);
        assert_eq!(c.left[0].fields["action"], i + 1);
        assert_eq!(c.right[0].fields["action"], 2 - i);
    }
    for (key, val) in [
        ("packet_0", 2),
        ("packet_0", 256),
        ("packet_length", 0),
        ("unexpected", 0),
    ] {
        let mut input = report.inputs[w.input_index].clone();
        input.insert(key.into(), val);
        assert!(rerun(&input).is_err(), "{key}={val}");
    }
    let mut partial = report.inputs[w.input_index].clone();
    partial.remove("packet_0");
    assert!(rerun(&partial).is_err());
    assert!(replay(&left, &changed, &contract, &[]).is_err());
    assert_eq!(
        replay(&left, &same, &contract, &[]).unwrap().verdict,
        Equivalent
    );
    assert_eq!(
        TaskId::fresh().as_usize(),
        marker + 1,
        "replay started a machine task"
    );
    let short = infer_right("lbu t0, 0(a1)", 1);
    let incomplete = compare(&left, &short);
    assert_eq!(incomplete.verdict, Unknown);
    assert!(incomplete.right.percentages.is_none());
    assert!(incomplete.obligations.iter().any(|s| s.contains("budget")));
    let write = infer_left("r2 = 17\n*(u8 *)(r1 + 0) = r2\nr0 = 1");
    let drop = infer_right("li t0, 19\nsb t0, 0(a1)\nli a0,1", 32);
    let report = compare(&write, &drop);
    assert_eq!(report.verdict, Different, "{report:?}");
    let [w] = report.witnesses.as_slice() else {
        panic!("missing write witness")
    };
    assert_eq!(w.left[0].site.kind, "packet_write");
    assert_eq!(
        (w.left[0].fields["value"], w.right[0].fields["value"]),
        (17, 19)
    );
    assert_eq!(report.left.counts.equivalent, 3);
}

// The same two guarded returns use opposite direct branches.
// No input assignment, register or source PC is shared
// between the producers except the logical packet and context contract.
fn compare_guarded_returns() {
    let left = infer_left(
        "
        r2 = *(u8 *)(r1 + 0)
        r2 &= 8
        if r2 != 0 goto end
        r0 = 1
        exit",
    );
    let code = assemble(
        "
        .option rvc
        c.lw a1,0(a0)
        c.lw a2,4(a0)
        lbu a3,0(a1)
        c.andi a3,8
        c.beqz a3,one
        c.li a0,2
        c.jr ra
    one:
        c.li a0,1
        c.jr ra
    ",
    );
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    for (max_paths, expected) in [(1, Unknown), (2, Equivalent)] {
        let limits = Limits {
            packet_capacity: 1,
            max_paths,
            ..Limits::default()
        };
        let binding = returns::leaf(&binding, &limits, &code, &[14, 18]);
        let right = inference::infer(
            &code,
            None,
            &binding,
            &limits,
            &BTreeMap::from([("packet_length".into(), 1)]),
        )
        .unwrap();
        let result = compare(&left, &right);
        assert_eq!(result.verdict, expected, "{result:?}");
        if expected == Equivalent {
            assert_eq!(result.left.counts.equivalent, 5);
            assert_eq!(result.right.counts.equivalent, 5);
        } else {
            assert!(result.obligations.iter().any(|s| s.contains("budget")));
            assert!(result.right.percentages.is_none());
        }
    }
}
