//! Assemble RV32IMC programs locally and inspect their native migrations.
#[path = "rv32/common.rs"]
mod common;
use common::*;
use isla_lib::smt::smtlib::{Exp, bits64};
use sailspan::rv32::{self, Binding, Exit, Isa, Limits, Object, Outcome};
use std::collections::BTreeMap;

#[test]
fn mixed_width_instructions_and_native_gpr_events() {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.parameter_registers.insert("value".into(), 11);
    let limits = Limits {
        packet_capacity: 1,
        parameters: BTreeMap::from([("value".into(), 32)]),
        ..Limits::default()
    };
    let mixed = assemble(
        "
        .option rvc
        c.li a0, 3
        mul a0, a0, a1
        .option norvc
        beq a0, zero, done
        .option rvc
        c.addi a0, 1
    done:
        c.jr ra
    ",
    );
    let result = rv32::infer(&mixed, None, &binding, &limits, &BTreeMap::new()).unwrap();
    let forest = &result.forest;
    assert_eq!(forest.ends.len(), 2);
    assert!(forest.pending.is_empty());
    let mut lengths = Vec::new();
    for &end in &forest.ends {
        let history = forest.result_history(end).unwrap();
        let instructions = history
            .iter()
            .map(|&id| {
                let pc = forest.arrivals[forest.migrations[id].from].pc;
                let insn = &result.graph.instructions[&pc];
                (insn.file_offset, insn.width)
            })
            .collect::<Vec<_>>();
        assert_eq!(&instructions[..3], &[(0, 2), (2, 4), (6, 4)]);
        assert_eq!(instructions.last(), Some(&(12, 2)));
        let mul = &forest.migrations[history[1]];
        // Dependencies and the guard matter, independently of the
        // decoder's operand visitation order or the number of solver forks.
        let dependencies = registers(forest, &mul.output)
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            dependencies,
            std::collections::BTreeSet::from([(10, false), (11, false), (10, true)])
        );
        let branch = &forest.migrations[history[2]];
        let taken = branch.step.as_ref().unwrap().redirected;
        let terminal = &forest.migrations[end];
        assert!(matches!(terminal.exit, Exit::Stop(Outcome::Return)));
        let event = forest.occurrence(terminal.observations[0]).unwrap();
        let x = term(&event.prefix.inputs()["arg_value"]);
        let condition = eq(eq(x.clone(), bits64(0, 32)), Exp::Bool(taken));
        prove(&branch.output, condition.clone());
        prove(&event.prefix, condition);
        let expected = if taken {
            bits64(0, 32)
        } else {
            assert_eq!(instructions[3], (10, 2));
            let product = Exp::Bvmul(Box::new(x), Box::new(bits64(3, 32)));
            Exp::Bvadd(Box::new(product), Box::new(bits64(1, 32)))
        };
        prove(
            &event.prefix,
            eq(
                term(&event.event.fields["action"]),
                Exp::ZeroExtend(32, Box::new(expected)),
            ),
        );
        lengths.push(history.len());
    }
    lengths.sort_unstable();
    assert_eq!(lengths, [4, 5]);
}

#[test]
fn failed_read_has_no_committed_data_or_write() {
    let code = assemble(
        "
        .option rvc
        c.lw a1, 0(a0)
        lbu a2, 0(a1)
        c.addi a2, 1
        sb a2, 0(a1)
        lbu a0, 0(a1)
        ret
    ",
    );
    let binding = Binding::new(Isa::Rv32, "0".into());
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let (_, forest) = rv32::analyze(&code, None, &binding, &limits, &BTreeMap::new()).unwrap();
    assert_eq!(forest.ends.len(), 2);
    assert!(forest.pending.is_empty());
    let mut returns = 0;
    for &end in &forest.ends {
        let terminal = &forest.migrations[end];
        let events = forest
            .history(*terminal.observations.last().unwrap())
            .unwrap();
        let accesses = forest
            .result_history(end)
            .unwrap()
            .into_iter()
            .filter_map(|id| forest.migrations[id].step.as_ref()?.access.as_deref())
            .collect::<Vec<_>>();
        assert_eq!(accesses[0].object, Object::Context);
        assert_eq!(term(&accesses[0].address), bits64(0x2000, 64));
        assert_eq!(accesses[0].bytes, 4);
        assert_eq!(accesses[1].object, Object::Packet);
        assert_eq!(term(&accesses[1].address), bits64(0x1000, 64));
        let len = term(&forest.entry.inputs()["packet_length"]);
        match &terminal.exit {
            Exit::Stop(Outcome::Return) => {
                returns += 1;
                assert_eq!(
                    events
                        .iter()
                        .map(|&id| forest.occurrence(id).unwrap().event.kind)
                        .collect::<Vec<_>>(),
                    [
                        "context_read",
                        "packet_read",
                        "packet_write",
                        "packet_read",
                        "finish"
                    ]
                );
                assert!(accesses.iter().all(|a| a.completed));
                assert!(accesses[2].write);
                let byte = term(&forest.entry.inputs()["packet_0"]);
                let inc = Exp::Bvadd(Box::new(byte), Box::new(bits64(1, 8)));
                let expected = Exp::ZeroExtend(56, Box::new(inc));
                prove(&terminal.output, eq(len, bits64(1, 64)));
                for (i, field) in [(2, "value"), (3, "value"), (4, "action")] {
                    let e = forest.occurrence(events[i]).unwrap();
                    prove(
                        &e.prefix,
                        eq(term(&e.event.fields[field]), expected.clone()),
                    );
                }
            }
            Exit::Stop(Outcome::Fault) => {
                assert_eq!(events.len(), 2);
                assert_eq!(accesses.len(), 2);
                assert!(!accesses[1].completed);
                let fault = forest.occurrence(events[1]).unwrap();
                assert_eq!(fault.event.kind, "runtime_packet_bounds");
                assert!(!fault.event.fields.contains_key("value"));
                assert!(forest.byte_sources(events[1], 0).is_none());
                prove(&fault.prefix, eq(len, bits64(0, 64)));
            }
            other => panic!("{other:?}"),
        }
    }
    assert_eq!(returns, 1);
}

#[test]
fn overlapping_fetch_and_unfinished_histories() {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    let mut limits = Limits {
        packet_capacity: 0,
        ..Limits::default()
    };
    let pins = BTreeMap::new();
    // Jump into the upper halfword of the jump itself.
    let jump = assemble("jal zero, 2\n.option rvc\nret");
    let (_, forest) = rv32::analyze(&jump, None, &binding, &limits, &pins).unwrap();
    let [end] = forest.ends[..] else {
        panic!("missing return")
    };
    assert_eq!(retired_pcs(&forest, end), [0x8000, 0x8002, 0x8004]);
    let mut truncated = assemble(".option rvc\nc.nop\n.option norvc\nnop");
    truncated.truncate(4);
    // c.unimp stops in Sail before ordinary retirement. The precise
    // diagnostic depends on the pinned model's treatment of illegal code.
    for (code, max_steps, offset, prior, cause) in [
        (truncated, 8, 2, vec![0x8000], "truncated"),
        (assemble(".option rvc\nc.unimp"), 8, 0, vec![], "Sail"),
        (
            assemble(".option rvc\nc.j 0"),
            3,
            0,
            vec![0x8000; 3],
            "step budget",
        ),
        (
            assemble(".option rvc\nc.j 4"),
            8,
            4,
            vec![0x8000],
            "outside",
        ),
        (assemble("ret"), 0, 0, vec![], "step budget"),
    ] {
        limits.max_steps = max_steps;
        let (_, forest) = rv32::analyze(&code, None, &binding, &limits, &pins).unwrap();
        assert!(forest.ends.is_empty());
        let [stop] = forest.pending[..] else {
            panic!("one stopped prefix expected")
        };
        let pending = &forest.migrations[stop];
        let Exit::Stop(Outcome::Unresolved { pc, reason }) = &pending.exit else {
            panic!()
        };
        assert!(reason.contains(cause), "{reason}");
        assert!(pending.step.is_none());
        assert!(pending.observations.is_empty());
        assert_eq!(*pc, binding.code_base + offset);
        assert_eq!(retired_pcs(&forest, stop), prior);
        prove(&pending.output, Exp::Bool(true));
    }
}
