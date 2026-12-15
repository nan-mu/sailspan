//! Assemble RV32IMC programs locally and inspect their native migrations.
#[path = "rv32/common.rs"]
mod common;
use common::*;
use isla_lib::smt::smtlib::{Exp, bits64};
use sailspan::whole_model::{
    Binding, Limits, Rv32Format,
    access::{Direction, ObjectId, PointerOrigin},
    inference::{self, Arm},
};
use std::collections::BTreeMap;

#[test]
fn mixed_width_instructions_and_native_gpr_events() {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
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
    let binding = returns::leaf(&binding, &limits, &mixed, &[12]);
    let result = inference::infer(&mixed, None, &binding, &limits, &BTreeMap::new()).unwrap();
    let forest = &result.forest;

    assert_eq!(ends(forest).len(), 2);
    assert!(forest.pending.is_empty());
    let mut lengths = Vec::new();
    for end in ends(forest) {
        let pcs = retired_pcs(forest, end);
        let instructions = pcs
            .iter()
            .map(|&p| {
                let i = step(&forest.program, p).instruction;
                assert!(result.graph.decode.constructors.contains_key(&p));
                (i.file_offset, i.extra)
            })
            .collect::<Vec<_>>();
        assert_eq!(&instructions[..3], &[(0, 2), (2, 4), (6, 4)]);
        assert_eq!(instructions.last(), Some(&(12, 2)));
        let path = ancestry(forest, end);
        for n in &path {
            for choice in &n.factors {
                let case = &step(&forest.program, choice.pc)
                    .relation
                    .as_ref()
                    .unwrap()
                    .cases[&choice.case];
                let exit = &case.exits[choice.exit];
                let next = pcs.iter().position(|&p| p == choice.pc).unwrap() + 1;
                assert_eq!(exit.target, pcs.get(next).copied());
                if choice.pc == 0x8002 {
                    // Identify the physical register operands on the Sail trace.
                    use isla_lib::smt::Event;
                    let dependencies = case
                        .events(exit)
                        .filter_map(|e| {
                            let (id, write) = match e {
                                Event::ReadReg(id, ..) => (*id, false),
                                Event::WriteReg(id, ..) => (*id, true),
                                _ => return None,
                            };
                            let slot = exit
                                .reads
                                .keys()
                                .chain(exit.writes.keys())
                                .find(|s| s.register == id)?;
                            Some((
                                case.entity(*slot)?.strip_prefix('x')?.parse::<u8>().ok()?,
                                write,
                            ))
                        })
                        .collect::<std::collections::BTreeSet<_>>();
                    assert_eq!(dependencies, [(10, false), (11, false), (10, true)].into());
                }
            }
        }
        assert!(
            path.iter()
                .any(|n| n.factors.iter().any(|c| c.pc == 0x8002))
        );
        let event = forest.instances[end].observations.last().unwrap();
        assert_eq!(event.event.kind, "finish");
        let history = forest.migration_history(event.reference).unwrap();
        let branch = history.iter().find(|m| m.edge.source == 0x8006).unwrap();
        assert!(branch.factor.is_some());
        assert_eq!(branch.edge.target, Some(pcs[3]));
        let taken = branch.edge.arm == Arm::Taken;
        let x = term(&event.relation.global.original["arg_value"]);
        let condition = eq(eq(x.clone(), bits64(0, 32)), Exp::Bool(taken));
        prove(&branch.output.global, condition.clone());
        prove(&event.relation.global, condition);
        let expected = if taken {
            bits64(0, 32)
        } else {
            assert_eq!(instructions[3], (10, 2));
            let product = Exp::Bvmul(Box::new(x), Box::new(bits64(3, 32)));
            Exp::Bvadd(Box::new(product), Box::new(bits64(1, 32)))
        };
        prove(
            &event.relation.global,
            eq(
                term(&event.event.fields["action"]),
                Exp::ZeroExtend(32, Box::new(expected)),
            ),
        );
        lengths.push(pcs.len());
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
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };

    let binding = returns::leaf(&binding, &limits, &code, &[16]);
    let forest = inference::infer(&code, None, &binding, &limits, &BTreeMap::new())
        .unwrap()
        .forest;
    assert_eq!(ends(&forest).len(), 2);
    assert!(forest.pending.is_empty());
    let mut returns = 0;
    for end in ends(&forest) {
        let terminal = &forest.instances[end];
        let path = ancestry(&forest, end);
        let accesses = path.iter().flat_map(|n| &n.accesses).collect::<Vec<_>>();
        assert_eq!(accesses[0].object, ObjectId::Context);
        let address = |i: usize| {
            let PointerOrigin::Native { address, .. } = accesses[i].origin.as_ref() else {
                panic!()
            };
            term(address)
        };
        prove(&terminal.output.global, eq(address(0), bits64(0x2000, 64)));
        assert_eq!(accesses[0].width, 4);
        let len = term(&forest.entry.as_ref().unwrap().original["packet_length"]);
        if let Some(fault) = &terminal.fault {
            assert_eq!(fault.kind, "runtime_packet_bounds");
            assert!(!fault.fields.contains_key("value"));
            assert_eq!(accesses.len(), 1);
            assert_eq!(
                path.iter()
                    .flat_map(|n| &n.observations)
                    .map(|o| o.event.kind)
                    .collect::<Vec<_>>(),
                ["context_read"]
            );
            assert!(
                forest
                    .access_history(forest.instance_ref(end).unwrap(), 1)
                    .is_none()
            );
            prove(&terminal.output.global, eq(len, bits64(0, 64)));
            continue;
        }
        returns += 1;
        let events = forest
            .history(terminal.observations.last().unwrap().reference)
            .unwrap();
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
        assert_eq!(accesses.len(), 4);
        assert_eq!(accesses[1].object, ObjectId::Packet);
        prove(&terminal.output.global, eq(address(1), bits64(0x1000, 64)));
        assert!(accesses.iter().all(|a| a.data.is_some()));
        assert_eq!(accesses[2].direction, Direction::Write);
        let byte = term(&forest.entry.as_ref().unwrap().original["packet_0"]);
        let inc = Exp::Bvadd(Box::new(byte), Box::new(bits64(1, 8)));
        let expected = Exp::ZeroExtend(56, Box::new(inc));
        prove(&terminal.output.global, eq(len, bits64(1, 64)));
        for (i, field) in [(2, "value"), (3, "value"), (4, "action")] {
            let e = forest.occurrence(events[i]).unwrap();
            prove(
                &e.relation.global,
                eq(term(&e.event.fields[field]), expected.clone()),
            );
        }
    }
    assert_eq!(returns, 1);
}

#[test]
fn overlapping_fetch_and_unfinished_histories() {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    let mut limits = Limits {
        packet_capacity: 0,
        ..Limits::default()
    };
    let pins = BTreeMap::new();
    // Jump into the upper halfword of the jump itself.
    let jump = assemble("jal zero, 2\n.option rvc\nret");
    let linked = returns::leaf(&binding, &limits, &jump, &[4]);
    assert!(
        matches!(inference::infer(&jump, None, &linked, &limits, &pins),
        Err(e) if e.contains("not an instruction start"))
    );
    let mut truncated = assemble(".option rvc\nc.nop\n.option norvc\nnop");
    truncated.truncate(4);
    for (code, reason) in [
        (truncated, "truncated"),
        (assemble(".option rvc\nc.unimp"), "UNIMP"),
        (assemble(".option rvc\nc.j 4"), "not an instruction start"),
        (assemble(".option rvc\nc.nop"), "sequential target"),
    ] {
        let result = inference::infer(&code, None, &binding, &limits, &pins);
        assert!(matches!(result, Err(ref diagnostic) if diagnostic.contains(reason)));
    }
    for (code, max_steps, offset, prior, cause) in [
        (
            assemble(".option rvc\nc.j 0"),
            3,
            0,
            vec![0x8000; 3],
            "step budget",
        ),
        (
            assemble(".option rvc\nc.jr ra"),
            0,
            0,
            vec![],
            "step budget",
        ),
    ] {
        limits.max_steps = max_steps;
        let binding = if max_steps == 0 {
            returns::leaf(&binding, &limits, &code, &[0])
        } else {
            binding.clone()
        };

        let forest = inference::infer(&code, None, &binding, &limits, &pins)
            .unwrap()
            .forest;
        assert!(ends(&forest).is_empty());
        let [pending] = forest.pending.as_slice() else {
            panic!(
                "{cause}: {:?} / {} instances",
                forest.pending.iter().map(|p| &p.detail).collect::<Vec<_>>(),
                forest.instances.len()
            )
        };
        assert!(pending.detail.contains(cause), "{}", pending.detail);
        assert!(
            forest
                .input_trees()
                .values()
                .all(|tree| tree.leaves.is_empty())
        );
        prove(
            &pending.condition.global,
            eq(
                term(&pending.condition.global.state["xdp_pc"]),
                bits64(binding.code_base + offset, 64),
            ),
        );
        let pcs = if let Some(id) = pending.instance {
            retired_pcs(&forest, id)
        } else {
            let mut pcs = directions(pending.migrations.as_deref())
                .iter()
                .map(|m| m.edge.source)
                .collect::<Vec<_>>();
            if let Some(e) = pending.edge {
                pcs.push(e.source);
            }
            pcs
        };
        assert_eq!(pcs, prior);
    }
}

#[test]
fn a_loop_rebinds_each_visit_and_preserves_an_untouched_input() {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.parameter_registers.insert("value".into(), 11);
    let limits = Limits {
        packet_capacity: 1,
        parameters: BTreeMap::from([("value".into(), 32)]),
        ..Limits::default()
    };
    let machine = assemble(
        "
        .option norvc
        li t0, 3
        andi a0, sp, 0
    loop:
        addi a0, a0, 1
        bltu a0, t0, loop
        add a0, a0, a1
        .option rvc
        c.jr ra
    ",
    );

    let binding = returns::leaf(&binding, &limits, &machine, &[20]);
    let program = inference::infer(&machine, None, &binding, &limits, &BTreeMap::new()).unwrap();
    let f = &program.forest;
    assert!(f.pending.is_empty());
    let [end] = ends(f)[..] else { panic!() };
    assert_eq!(
        retired_pcs(f, end),
        [
            0x8000, 0x8004, 0x8008, 0x800c, 0x8008, 0x800c, 0x8008, 0x800c, 0x8010, 0x8014
        ]
    );
    let mut visits = 0;
    let mut directions = Vec::new();
    for m in f
        .migration_history(*finished_history(f).last().unwrap())
        .unwrap()
    {
        if m.edge.source == 0x800c {
            visits += 1;
            let c = m.factor.unwrap();
            let arm = &m.relation.as_ref().unwrap().cases[&c.case].exits[c.exit];
            assert_eq!(arm.target, m.edge.target);
            assert_eq!(arm.taken, Some(m.edge.arm == Arm::Taken));
            let before = &m.input.global;
            prove(before, eq(term(&before.state["x10"]), bits64(visits, 32)));
            directions.push(m.edge.arm == Arm::Taken);
        }
    }
    assert_eq!(
        f.instances
            .iter()
            .flat_map(|n| &n.factors)
            .filter(|c| c.pc == 0x8008)
            .count(),
        3
    );
    assert_eq!(visits, 3);
    assert_eq!(directions, [true, true, false]);
    let result = f.occurrence(*finished_history(f).last().unwrap()).unwrap();
    let x = term(&f.entry.as_ref().unwrap().original["arg_value"]);
    let sum = Exp::Bvadd(x.into(), bits64(3, 32).into());
    prove(
        &result.relation.global,
        eq(
            term(&result.event.fields["action"]),
            Exp::ZeroExtend(32, sum.into()),
        ),
    );
}

#[test]
fn a_direct_arrival_uses_the_full_formal_partition_despite_one_live_direction() {
    use sailspan::whole_model::local_relation::check_partition;
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let code = assemble(
        "
        .option norvc
        addi t1, a0, 2
        andi t0, sp, 0
        jal zero, 8
        li t2, 6
        beq t0, zero, take
        sltiu a0, zero, 16
        .option rvc
        c.jr ra
        c.nop
    take:
        .option norvc
        li a0, 2
        .option rvc
        c.jr ra
    ",
    );
    let binding = returns::leaf(&binding, &limits, &code, &[24, 32]);
    let (nodes, plan) = inference::with_sources(&code, None, &binding, &limits, None, |mut s| {
        s.compile_all();
        Ok(s.into_parts())
    })
    .unwrap();
    let program = inference::infer(&code, None, &binding, &limits, &BTreeMap::new()).unwrap();
    let forest = &program.forest;
    assert!(forest.pending.is_empty());
    let [end] = ends(forest)[..] else {
        panic!("incorrect guard on arrived state")
    };
    assert_eq!(
        retired_pcs(forest, end),
        [0x8000, 0x8004, 0x8008, 0x8010, 0x801c, 0x8020]
    );
    let terminal = forest
        .occurrence(*finished_history(forest).last().unwrap())
        .unwrap();
    prove(
        &terminal.relation.global,
        eq(term(&terminal.event.fields["action"]), bits64(2, 64)),
    );

    for graph in [&nodes.into_graph(), &program.graph] {
        assert!(graph.source_at(0x800c).is_some());
        assert!(graph.source_at(0x8014).is_some());
    }
    for program in [&plan, &forest.program] {
        let relation = step(program, 0x8010).relation.as_ref().unwrap();
        let arms = &relation.cases.values().next().unwrap().exits;
        check_partition(arms).unwrap();
        assert_eq!(
            arms.iter()
                .map(|arm| arm.target.unwrap())
                .collect::<std::collections::BTreeSet<_>>(),
            [0x8014, 0x801c].into()
        );
    }
    for p in [0x800c, 0x8014] {
        assert!(step(&plan, p).relation.is_some());
    }
}

#[test]
fn an_unattempted_instruction_still_has_its_static_observation_obligation() {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    let code = assemble(".option norvc\nli a0,2\naddi a0,a0,1\n.option rvc\nc.jr ra");
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 1,
        ..Limits::default()
    };
    let binding = returns::leaf(&binding, &limits, &code, &[8]);
    let result = inference::infer(&code, None, &binding, &limits, &BTreeMap::new()).unwrap();
    assert_eq!(result.forest.pending.len(), 1);
    assert!(ends(&result.forest).is_empty());
    let tree = result
        .trees
        .iter()
        .find(|(site, _)| site.kind == "finish" && site.pc == 0x8008)
        .unwrap()
        .1;
    assert!(tree.leaves.is_empty());
    assert!(!tree.pending.is_empty());
    assert!(result.graph.source_at(0x8004).is_some());
    let next = step(&result.forest.program, 0x8004);
    assert!(next.relation.is_some() && next.unresolved.is_none());
    let prior = retired_pcs(&result.forest, result.forest.pending[0].instance.unwrap());
    assert_eq!(prior, [0x8000]);
}
