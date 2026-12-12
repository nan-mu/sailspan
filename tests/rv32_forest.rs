//! Real Sail histories, queried after the program and executor are gone.
#[path = "rv32/common.rs"]
mod common;
use common::*;
use isla_lib::{
    ir::Val,
    smt::{
        self, Event, SmtResult, Solver, Sym,
        smtlib::{Def, Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::rv32::{self, Binding, ByteSource, Exit, Isa, Limits, NativeScope, Outcome};
use std::{collections::BTreeMap, sync::Arc};

fn both(scope: &NativeScope, condition: Exp<Sym>) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, scope.checkpoint().clone());
    let loc = SourceLoc::unknown();
    assert_eq!(solver.check_sat_with(&condition, loc), SmtResult::Sat);
    assert_eq!(
        solver.check_sat_with(&Exp::Not(Box::new(condition)), loc),
        SmtResult::Sat
    );
}

fn parity(scope: &NativeScope, odd: bool) -> Exp<Sym> {
    let byte = term(&scope.inputs()["packet_0"]);
    eq(Exp::Extract(0, 0, Box::new(byte)), bits64(odd.into(), 1))
}

fn inc(byte: Exp<Sym>, delta: u64) -> Exp<Sym> {
    Exp::Bvadd(Box::new(byte), Box::new(bits64(delta, 8)))
}

fn program() -> Vec<u8> {
    assemble(
        "
        lw t0, 0(a0)
        lbu t1, 0(t0)
        andi t2, t1, 1
        beqz t2, unchanged
        addi t1, t1, 1
        sb t1, 0(t0)
    unchanged:
        lbu a0, 0(t0)
        .option rvc
        ret
    ",
    )
}

#[test]
fn branch_prefixes_and_rejoining_reads() {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("ctx_8".into(), 17)]);
    let machine = program();
    let graph = rv32::source_graph(&machine, None, &binding, &limits).unwrap();
    let result = rv32::infer(&machine, None, &binding, &limits, &pins).unwrap();
    assert_eq!(
        graph.instructions.keys().collect::<Vec<_>>(),
        result.graph.instructions.keys().collect::<Vec<_>>()
    );
    let forest = &result.forest;

    let inputs = forest.entry.inputs();
    let byte = term(&inputs["packet_0"]);
    let one = eq(term(&inputs["packet_length"]), bits64(1, 64));
    assert_eq!(result.graph.entry, binding.code_base);
    assert_eq!(result.graph.instructions[&0x801c].width, 2);
    assert_eq!(forest.ends.len(), 3);
    assert!(forest.pending.is_empty());
    assert_eq!(result.trees.len(), 6);
    let ctx = forest.query(0, 0, "context_read");
    let first = forest.query(4, 0, "packet_read");
    let write = forest.query(20, 0, "packet_write");
    let last = forest.query(24, 0, "packet_read");
    let finish = forest.query(28, 0, "finish");
    let fault = forest.query(4, 0, "runtime_packet_bounds");
    assert_eq!(ctx.leaves.len(), 1);
    assert_eq!(first.leaves.len(), 1);
    assert_eq!(fault.leaves.len(), 1);
    assert_eq!(write.leaves.len(), 1);
    assert_eq!(last.leaves.len(), 2);
    assert_eq!(finish.leaves.len(), 2);
    let early = ctx.leaves[0].cases[0];
    let read = first.leaves[0].cases[0];
    let store = write.leaves[0].cases[0];

    both(&forest.occurrences[early].prefix, one.clone());
    let event = &forest.occurrences[read];
    assert_eq!(forest.history(read).unwrap(), [early, read]);
    // The load has its data before the destination write. The instruction's
    // native trace acquires that write only in the completed migration.
    assert!(!registers(forest, &event.prefix).contains(&(6, true)));
    let step = &forest.migrations[forest.arrivals[event.arrival]
        .results
        .iter()
        .copied()
        .find(|&m| forest.migrations[m].observations.contains(&read))
        .unwrap()];
    assert!(registers(forest, &step.output).contains(&(6, true)));
    assert!(Arc::ptr_eq(
        step.step.as_ref().unwrap().access.as_ref().unwrap(),
        event.access.as_ref().unwrap()
    ));
    assert_eq!(forest.byte_sources(read, 0).unwrap(), [ByteSource::Entry]);
    assert!(forest.byte_sources(read, 1).is_none());
    prove(&event.prefix, one.clone());
    both(&event.prefix, parity(&event.prefix, true));
    prove(
        &event.prefix,
        eq(
            term(&event.event.fields["value"]),
            Exp::ZeroExtend(56, Box::new(byte.clone())),
        ),
    );
    let written = &forest.occurrences[store];
    prove(&written.prefix, parity(&written.prefix, true));
    prove(
        &written.prefix,
        eq(
            term(&written.event.fields["value"]),
            Exp::ZeroExtend(56, Box::new(inc(byte.clone(), 1))),
        ),
    );
    for leaf in &last.leaves {
        let [id] = leaf.cases[..] else {
            panic!("single case expected")
        };
        let last = &forest.occurrences[id];
        let history = forest.history(id).unwrap();
        let migrations = forest.migration_history(id).unwrap();
        let branch = &forest.migrations[migrations[3]];
        let redirected = branch.step.as_ref().unwrap().redirected;
        let Exit::Next(arrival) = branch.exit else {
            panic!()
        };
        assert!(std::ptr::eq(forest.input(arrival).unwrap(), &branch.output));

        assert_eq!(
            branch
                .output
                .local_events()
                .filter(|e| matches!(e, Event::Fork(..)))
                .count(),
            1
        );
        let expected = if redirected {
            assert_eq!(history, [early, read, id]);
            assert_eq!(forest.byte_sources(id, 0).unwrap(), [ByteSource::Entry]);
            byte.clone()
        } else {
            assert_eq!(history, [early, read, store, id]);
            assert_eq!(
                forest.byte_sources(id, 0).unwrap(),
                [ByteSource::Write {
                    migration: migrations[5],
                    byte: 0,
                    matches: Exp::Bool(true)
                }]
            );
            inc(byte.clone(), 1)
        };
        prove(&last.prefix, parity(&last.prefix, !redirected));
        prove(
            &last.prefix,
            eq(
                term(&last.event.fields["value"]),
                Exp::ZeroExtend(56, Box::new(expected)),
            ),
        );
        assert_eq!(term(&last.prefix.inputs()["ctx_8"]), bits64(17, 8));
        // Checkpoint tails and the input map are shared, including across a fork.
        for (original, inherited) in forest.entry.events().zip(last.prefix.events()) {
            assert!(std::ptr::eq(original, inherited));
        }
        assert!(std::ptr::eq(inputs, last.prefix.inputs()));
    }
    let fault = &forest.occurrences[fault.leaves[0].cases[0]];
    prove(&fault.prefix, Exp::Not(Box::new(one)));
    assert_eq!(result.trees, forest.trees());
    for tree in &result.trees {
        assert_eq!(
            tree,
            &forest.query(tree.file_offset, tree.ordinal, tree.kind)
        );
    }
}

#[test]
fn incomplete_arms_keep_their_inputs_and_prior_observations() {
    let binding = Binding::new(Isa::Rv32, "0".into());
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 6,
        ..Limits::default()
    };
    let inference = rv32::infer(&program(), None, &binding, &limits, &pins).unwrap();
    let forest = inference.forest;
    assert_eq!(forest.pending.len(), 1);
    assert_eq!(forest.ends.len(), 1);
    let path = forest.result_history(forest.pending[0]).unwrap();
    assert_eq!(path.len(), 7);
    let stopped = &forest.migrations[forest.pending[0]];
    let Exit::Stop(Outcome::Unresolved { pc, .. }) = &stopped.exit else {
        panic!()
    };
    assert_eq!(*pc, 24);
    assert!(stopped.step.is_none());
    assert!(stopped.output.local_events().next().is_none());

    prove(&stopped.output, parity(&stopped.output, true));
    let tree = forest.query(20, 0, "packet_write");
    assert_eq!(tree.pending, forest.pending);
    assert_eq!(tree.leaves.len(), 1);
    let absent = forest.query(20, 0, "map_write");
    assert_eq!(absent.pending, forest.pending);
    assert!(absent.leaves.is_empty());
    let result = forest.query(28, 0, "finish");
    assert_eq!(result.leaves.len(), 1);

    let prefix = &forest.occurrences[result.leaves[0].cases[0]].prefix;
    prove(prefix, parity(prefix, false));
}

#[test]
fn lookup_request_is_shared_before_key_validation_and_hit_testing() {
    let machine = assemble(
        "
        addi sp, sp, -16
        sw ra, 12(sp)
        lw a2, 0(a0)
        li a1, 1024
        li a0, 1
        jal ra, 236
        lw ra, 12(sp)
        addi sp, sp, 16
        ret
    ",
    );
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.map = Some(rv32::MapBinding {
        handle: 1024,
        values_base: 0x6000,
        symbol: None,
    });
    let limits = Limits {
        packet_capacity: 4,
        map: Some(rv32::MapContract {
            id: 1,
            kind: rv32::MapKind::Hash,
            entries: 1,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let result = rv32::infer(&machine, None, &binding, &limits, &BTreeMap::new()).unwrap();
    let forest = &result.forest;
    let requests = forest.query(20, 0, "helper_call");
    let reads = forest.query(20, 1, "packet_read");
    let lookups = forest.query(20, 2, "map_lookup");
    assert_eq!(forest.pending.len(), 1);
    assert_eq!(forest.ends.len(), 2);
    assert_eq!(requests.leaves.len(), 1);
    assert_eq!(requests.leaves[0].cases.len(), 1);
    assert_eq!(reads.leaves.len(), 1);
    assert_eq!(reads.leaves[0].cases.len(), 1);
    assert_eq!(lookups.leaves.len(), 1);
    assert_eq!(lookups.leaves[0].cases.len(), 2);
    let call = requests.leaves[0].cases[0];
    let read = reads.leaves[0].cases[0];
    let request = &forest.occurrences[call];

    assert_eq!(term(&request.event.fields["helper_id"]), bits64(1, 64));
    assert_eq!(request.helper_keys.len(), 1);
    assert!(!request.event.fields.contains_key("key"));
    let key = &request.helper_keys[0];
    assert_eq!(key.read, Some(read));
    assert_eq!(forest.key_sources(call, 0, 2).unwrap(), [ByteSource::Entry]);
    let input = request.prefix.inputs();
    let valid = eq(term(&input["packet_length"]), bits64(4, 64));
    let key_term = term(&key.fields["key"]);
    let packet_key = (0..4)
        .rev()
        .map(|i| term(&input[&format!("packet_{i}")]))
        .reduce(|a, b| Exp::Concat(Box::new(a), Box::new(b)))
        .unwrap();
    prove(&key.prefix, eq(key_term.clone(), packet_key));
    assert_eq!(term(&key.fields["map_id"]), bits64(1, 64));
    let found = Exp::And(
        Box::new(eq(term(&input["map_present_0"]), bits64(1, 1))),
        Box::new(eq(term(&input["map_key_0"]), key_term.clone())),
    );
    both(&request.prefix, valid.clone());
    prove(&key.prefix, valid.clone());
    let public = &forest.occurrences[read];
    assert_eq!(term(&public.event.fields["width"]), bits64(4, 8));
    for scope in [&key.prefix, &public.prefix] {
        both(scope, found.clone());
        for sym in key_term.variables() {
            assert_eq!(scope.symbol_scope(sym), key.prefix.symbol_scope(sym));
        }
    }
    assert!(Arc::ptr_eq(&key.access, public.access.as_ref().unwrap()));
    // The public read and key borrow one cutoff, including its projected
    // value definition. No projection can bind a successor's native symbol.
    let Val::Symbolic(alias) = public.event.fields["value"] else {
        panic!("expected a symbolic key")
    };
    let scope = public.prefix.symbol_scope(alias).unwrap();
    assert_eq!(key.prefix.symbol_scope(alias), Some(scope));
    assert!(std::ptr::eq(
        public.prefix.checkpoint().trace().as_ref().unwrap(),
        key.prefix.checkpoint().trace().as_ref().unwrap(),
    ));
    for &id in &forest.arrivals[request.arrival].results {
        assert_ne!(
            forest.migrations[id].output.symbol_scope(alias),
            Some(scope)
        );
    }
    prove(
        &public.prefix,
        eq(
            term(&public.event.fields["value"]),
            Exp::ZeroExtend(32, Box::new(key_term)),
        ),
    );
    let pending = &forest.migrations[forest.pending[0]];
    assert_eq!(pending.observations, [call]);
    assert!(pending.step.is_none());
    prove(&pending.output, Exp::Not(Box::new(valid)));
    let mut hits = vec![];
    for &id in &lookups.leaves[0].cases {
        let lookup = &forest.occurrences[id];
        let hit = term(&lookup.event.fields["hit"]);
        hits.push(hit.clone());
        prove(
            &lookup.prefix,
            eq(
                hit,
                Exp::Ite(
                    Box::new(found.clone()),
                    Box::new(bits64(1, 8)),
                    Box::new(bits64(0, 8)),
                ),
            ),
        );
        assert_eq!(
            forest.history(id).unwrap(),
            [forest.history(call).unwrap()[0], call, read, id]
        );
    }
    assert!(hits.contains(&bits64(0, 8)) && hits.contains(&bits64(1, 8)));
    let finish = forest.query(32, 0, "finish");
    assert_eq!(finish.leaves.len(), 1);
    assert_eq!(finish.leaves[0].cases.len(), 2);
    for &id in &finish.leaves[0].cases {
        let event = &forest.occurrences[id];
        prove(
            &event.prefix,
            eq(
                term(&event.event.fields["action"]),
                Exp::Ite(
                    Box::new(found.clone()),
                    Box::new(bits64(0x6000, 64)),
                    Box::new(bits64(0, 64)),
                ),
            ),
        );
    }

    // Exhaust the frontier inside this call. The failing request and both
    // successful results survive without executing the following instruction.
    let limited = Limits {
        max_paths: 1,
        ..limits
    };
    let (_, stopped) = rv32::analyze(&machine, None, &binding, &limited, &BTreeMap::new()).unwrap();
    assert!(stopped.ends.is_empty());
    assert_eq!(stopped.pending.len(), 3);
    assert!(stopped.query(32, 0, "finish").leaves.is_empty());
    let calls = stopped.query(20, 0, "helper_call");
    let [call] = calls.leaves[0].cases[..] else {
        panic!("one request")
    };
    let lookups = stopped.query(20, 2, "map_lookup");
    assert_eq!(lookups.pending, stopped.pending);
    assert_eq!(lookups.leaves[0].cases.len(), 2);
    for &id in &stopped.pending {
        let attempt = &stopped.migrations[id];
        assert_eq!(attempt.observations[0], call);
        assert_eq!(
            attempt.observations.len(),
            if attempt.step.is_some() { 3 } else { 1 }
        );
    }
}

#[test]
fn loop_iterations_have_separate_cutoffs_and_writers() {
    let machine = assemble(
        "
        lw t0, 0(a0)
        li t1, 2
    repeat:
        lbu a0, 0(t0)
        addi a0, a0, 1
        sb a0, 0(t0)
        addi t1, t1, -1
        bnez t1, repeat
        ret
    ",
    );
    let binding = Binding::new(Isa::Rv32, "0".into());
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let (_, forest) = rv32::analyze(&machine, None, &binding, &limits, &pins).unwrap();
    let reads = forest.query(8, 0, "packet_read");
    let stores = forest.query(16, 0, "packet_write");
    assert_eq!(reads.leaves.len(), 2);
    assert_eq!(stores.leaves.len(), 2);
    let first = reads.leaves[0].cases[0];
    let second = reads.leaves[1].cases[0];
    let store = stores.leaves[0].cases[0];
    assert_ne!(reads.leaves[0].history, reads.leaves[1].history);
    let history = forest.history(second).unwrap();
    assert_eq!(&history[1..], [first, store, second]);
    assert_eq!(forest.history(first).unwrap(), &history[..2]);
    let [ByteSource::Write { migration, .. }] = forest.byte_sources(second, 0).unwrap()[..] else {
        panic!()
    };
    assert_eq!(forest.migrations[migration].observations, [store]);

    let byte = term(&forest.entry.inputs()["packet_0"]);
    for (i, leaf) in stores.leaves.iter().enumerate() {
        let event = &forest.occurrences[leaf.cases[0]];
        prove(
            &event.prefix,
            eq(
                term(&event.event.fields["value"]),
                Exp::ZeroExtend(56, Box::new(inc(byte.clone(), i as u64 + 1))),
            ),
        );
    }
}

#[test]
fn exhausted_fork_keeps_both_actual_directions() {
    let binding = Binding::new(Isa::Rv32, "0".into());
    let limits = Limits {
        packet_capacity: 1,
        max_paths: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let forest = rv32::infer(&program(), None, &binding, &limits, &pins)
        .unwrap()
        .forest;
    assert_eq!(forest.machine_steps, 4);
    assert_eq!(forest.pending.len(), 2);
    assert!(forest.ends.is_empty());
    let mut targets = Vec::new();
    for &id in &forest.pending {
        let pending = &forest.migrations[id];
        let Exit::Stop(Outcome::Unresolved { pc, .. }) = &pending.exit else {
            panic!()
        };
        assert!(pending.step.is_some());
        targets.push(*pc);

        assert_eq!(pending.step.as_ref().unwrap().redirected, *pc == 24);
        prove(&pending.output, parity(&pending.output, *pc == 16));
    }
    targets.sort();
    assert_eq!(targets, [16, 24]);
    let earlier = forest.query(4, 0, "packet_read");
    assert_eq!(earlier.leaves.len(), 1);
    assert_eq!(earlier.pending, forest.pending);
}

#[test]
fn equal_target_pcs_do_not_erase_the_taken_direction() {
    let machine = assemble(
        "
        beqz a1, join
    join:
        ret
    ",
    );
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.parameter_registers.insert("flag".into(), 11);
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("flag".into(), 8)]),
        ..Limits::default()
    };
    let (_, forest) = rv32::analyze(&machine, None, &binding, &limits, &BTreeMap::new()).unwrap();
    let returns = forest.query(4, 0, "finish");
    assert_eq!(returns.leaves.len(), 2);
    for leaf in &returns.leaves {
        let id = leaf.cases[0];
        let occurrence = &forest.occurrences[id];
        let branch = forest.migration_history(id).unwrap()[0];
        let redirected = forest.migrations[branch].step.as_ref().unwrap().redirected;
        let Exit::Next(arrival) = forest.migrations[branch].exit else {
            panic!()
        };
        assert_eq!(arrival, occurrence.arrival);
        assert_eq!(forest.arrivals[arrival].pc, 4);

        let flag = term(&occurrence.prefix.inputs()["arg_flag"]);
        prove(
            &occurrence.prefix,
            eq(eq(flag, bits64(0, 8)), Exp::Bool(redirected)),
        );
    }
}

#[test]
fn stack_keys_are_private_and_each_map_load_occurs_once() {
    let machine = assemble(
        "
        addi sp, sp, -16
        sw ra, 0(sp)
        sw a1, 12(sp)
        addi a2, sp, 12
        li a1, 1024
        li a0, 1
        jal ra, 232
        lbu a1, 0(a0)
        addi a1, a1, 1
        sb a1, 0(a0)
        lbu a0, 0(a0)
        lw ra, 0(sp)
        addi sp, sp, 16
        ret
    ",
    );
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.parameter_registers.insert("key".into(), 11);
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.map = Some(rv32::MapBinding {
        handle: 1024,
        values_base: 0x6000,
        symbol: None,
    });
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("key".into(), 32)]),
        map: Some(rv32::MapContract {
            id: 1,
            kind: rv32::MapKind::Hash,
            entries: 1,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let pins = BTreeMap::from([
        ("arg_key".into(), 37),
        ("map_present_0".into(), 1),
        ("map_key_0".into(), 37),
    ]);
    let (_, forest) = rv32::analyze(&machine, None, &binding, &limits, &pins).unwrap();
    assert!(forest.pending.is_empty());
    assert_eq!(forest.ends.len(), 1);
    let kinds = forest
        .occurrences
        .iter()
        .map(|o| o.event.kind)
        .collect::<Vec<_>>();
    assert_eq!(
        kinds,
        [
            "helper_call",
            "map_lookup",
            "map_read",
            "map_write",
            "map_read",
            "finish"
        ]
    );
    let request = &forest.occurrences[0];
    assert!(request.helper_keys[0].read.is_none());
    assert_eq!(request.helper_keys[0].access.object, rv32::Object::Stack);
    let sources = forest.key_sources(0, 0, 3).unwrap();
    let [
        ByteSource::Write {
            migration, byte: 3, ..
        },
    ] = sources[..]
    else {
        panic!()
    };

    assert_eq!(
        forest.arrivals[forest.migrations[migration].from].pc,
        binding.code_base + 8
    );
    // A private key never shifts map_lookup to the public read slot.
    assert_eq!(forest.query(24, 2, "map_lookup").leaves.len(), 1);
    assert!(forest.query(24, 1, "map_lookup").leaves.is_empty());
    assert!(forest.query(24, 1, "packet_read").leaves.is_empty());
    let value = term(&forest.entry.inputs()["map_value_0"]);
    for (id, delta) in [(2, 0), (4, 1)] {
        let occurrence = &forest.occurrences[id];
        let byte = Exp::Extract(7, 0, Box::new(value.clone()));
        prove(
            &occurrence.prefix,
            eq(
                term(&occurrence.event.fields["value"]),
                Exp::ZeroExtend(56, Box::new(inc(byte, delta))),
            ),
        );
    }
    let [ByteSource::Write { migration, .. }] = forest.byte_sources(4, 0).unwrap()[..] else {
        panic!()
    };
    assert_eq!(forest.migrations[migration].observations, [3]);
}

#[test]
fn symbolic_alias_guard_explains_the_selected_byte() {
    let machine = assemble(
        "
        lw t0, 0(a0)
        lbu t1, 0(t0)
        andi t1, t1, 1
        add t1, t0, t1
        li t2, 7
        sb t2, 0(t1)
        lbu t3, 0(t1)
        lbu a0, 0(t0)
        ret
    ",
    );
    let binding = Binding::new(Isa::Rv32, "0".into());
    let limits = Limits {
        packet_capacity: 2,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 2)]);
    let (_, forest) = rv32::analyze(&machine, None, &binding, &limits, &pins).unwrap();
    assert!(
        forest.pending.is_empty(),
        "{:?}",
        forest
            .pending
            .iter()
            .map(|&id| &forest.migrations[id].exit)
            .collect::<Vec<_>>()
    );
    let indexed = forest.query(24, 0, "packet_read");
    assert_eq!(indexed.leaves.len(), 1);
    for &id in &indexed.leaves[0].cases {
        let event = &forest.occurrences[id];
        let byte = term(&event.prefix.inputs()["packet_0"]);
        let index = Exp::Bvand(Box::new(byte), Box::new(bits64(1, 8)));
        prove(
            &event.prefix,
            eq(
                term(&event.event.fields["offset"]),
                Exp::ZeroExtend(56, Box::new(index)),
            ),
        );
    }
    let reads = forest.query(28, 0, "packet_read");
    assert_eq!(reads.leaves.len(), 1);
    let byte = term(&forest.entry.inputs()["packet_0"]);
    let same = parity(&forest.entry, false);
    for &id in &reads.leaves[0].cases {
        let event = &forest.occurrences[id];
        let sources = forest.byte_sources(id, 0).unwrap();
        let [ByteSource::Write { matches, .. }, ByteSource::Entry] = sources.as_slice() else {
            panic!("{sources:?}")
        };
        prove(&event.prefix, eq(matches.clone(), same.clone()));
        let expected = Exp::Ite(
            Box::new(same.clone()),
            Box::new(bits64(7, 8)),
            Box::new(byte.clone()),
        );
        prove(
            &event.prefix,
            eq(
                term(&event.event.fields["value"]),
                Exp::ZeroExtend(56, Box::new(expected)),
            ),
        );
    }
}

#[test]
fn branch_private_declarations_are_distinct_and_input_bindings_are_shared() {
    let machine = assemble(
        "
            beqz a1, join
        join:
            addi a0, a1, 1
            ret
        ",
    );
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.parameter_registers.insert("flag".into(), 11);
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("flag".into(), 8)]),
        ..Limits::default()
    };
    let pins = BTreeMap::from([("ctx_8".into(), 17)]);
    let (_, forest) = rv32::analyze(&machine, None, &binding, &limits, &pins).unwrap();
    drop(machine);
    let returns = forest.query(8, 0, "finish");
    assert_eq!(returns.leaves.len(), 2);
    let entry = &forest.entry;
    assert!(
        entry
            .definitions()
            .any(|d| matches!(d, Def::DeclareConst(..)))
    );
    let Val::Symbolic(input) = entry.inputs()["arg_flag"] else {
        panic!()
    };
    assert_eq!(term(&entry.inputs()["ctx_8"]), bits64(17, 8));
    let mut actions = Vec::new();
    for leaf in &returns.leaves {
        let id = leaf.cases[0];
        let event = &forest.occurrences[id];
        let scope = &event.prefix;

        assert!(std::ptr::eq(entry.inputs(), scope.inputs()));
        assert_eq!(scope.symbol_scope(input), entry.symbol_scope(input));
        let Val::Symbolic(action) = event.event.fields["action"] else {
            panic!()
        };
        let namespace = scope.symbol_scope(action).unwrap();
        actions.push((action, namespace));
        let branch = &forest.migrations[forest.migration_history(id).unwrap()[0]];
        let taken = branch.step.as_ref().unwrap().redirected;
        let is_zero = Exp::Eq(Box::new(Exp::Var(input)), Box::new(bits64(0, 8)));
        let value = Exp::Bvadd(
            Box::new(Exp::ZeroExtend(56, Box::new(Exp::Var(input)))),
            Box::new(bits64(1, 64)),
        );
        prove(
            &event.prefix,
            Exp::And(
                Box::new(Exp::Eq(Box::new(is_zero), Box::new(Exp::Bool(taken)))),
                Box::new(Exp::Eq(Box::new(Exp::Var(action)), Box::new(value))),
            ),
        );
        let end = forest.arrivals[event.arrival].results[0];
        assert_eq!(
            forest.migrations[end].output.symbol_scope(action),
            Some(namespace)
        );
    }
    assert_eq!(actions[0].0, actions[1].0);
    assert_ne!(actions[0].1, actions[1].1);
}

#[test]
fn one_lookup_site_keeps_its_slot_across_public_and_private_keys() {
    // Select packet.data or sp+12 with arithmetic. There is no control
    // branch before the call that could split the arrival history.
    let machine = assemble(
        "
        addi sp, sp, -16
        sw ra, 0(sp)
        sw zero, 12(sp)
        lw t0, 0(a0)
        addi t1, sp, 12
        xor t1, t1, t0
        neg a2, a1
        and a2, a2, t1
        xor a2, a2, t0
        li a1, 1024
        li a0, 1
        jal ra, 212
        lw ra, 0(sp)
        addi sp, sp, 16
        ret
    ",
    );
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.parameter_registers.insert("private".into(), 11);
    binding.map = Some(rv32::MapBinding {
        handle: 1024,
        values_base: 0x6000,
        symbol: None,
    });
    let limits = Limits {
        packet_capacity: 4,
        parameters: BTreeMap::from([("private".into(), 1)]),
        map: Some(rv32::MapContract {
            id: 1,
            kind: rv32::MapKind::Hash,
            entries: 1,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 4), ("map_present_0".into(), 0)]);
    let result = rv32::infer(&machine, None, &binding, &limits, &pins).unwrap();
    let forest = &result.forest;
    assert!(
        forest.pending.is_empty(),
        "{:?}",
        forest
            .pending
            .iter()
            .map(|&i| &forest.migrations[i].exit)
            .collect::<Vec<_>>()
    );
    let requests = forest.query(44, 0, "helper_call");
    let reads = forest.query(44, 1, "packet_read");
    let lookups = forest.query(44, 2, "map_lookup");
    assert_eq!(requests.leaves.len(), 1);
    let [call] = requests.leaves[0].cases[..] else {
        panic!("one shared call")
    };
    let request = &forest.occurrences[call];
    let private = eq(term(&request.prefix.inputs()["arg_private"]), bits64(1, 1));
    both(&request.prefix, private.clone());
    assert_eq!(request.helper_keys.len(), 2);
    assert_eq!(reads.leaves.len(), 1);
    assert!(forest.query(44, 1, "map_lookup").leaves.is_empty());
    assert_eq!(lookups.leaves.len(), 1);
    assert_eq!(lookups.leaves[0].cases.len(), 2);
    let mut lengths = vec![];
    for &id in &lookups.leaves[0].cases {
        let lookup = &forest.occurrences[id];
        let history = forest.history(id).unwrap();
        lengths.push(history.len());
        prove(
            &lookup.prefix,
            eq(private.clone(), Exp::Bool(lookup.previous == Some(call))),
        );
        prove(
            &lookup.prefix,
            eq(term(&lookup.event.fields["hit"]), bits64(0, 8)),
        );
    }
    lengths.sort_unstable();
    assert_eq!(lengths, [3, 4]);
}
