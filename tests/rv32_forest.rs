//! Real Sail histories, queried after the program and executor are gone.
#[path = "rv32/common.rs"]
mod common;
#[path = "common/entries.rs"]
mod entries;
use common::*;
use entries::Extra;
use isla_lib::{
    ir::Val,
    smt::{
        self, SmtResult, Solver, Sym,
        smtlib::{Def, Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    self, Binding, Limits, Rv32Format,
    access::{BoundAccess, LogicalObject},
    control::Arm,
    inference::{self, ByteSource, Forest, GlobalRelation, ObservationRef, ObservationTree},
    tree_verification::{NativeScope, ObservationIndex},
};
use std::collections::{BTreeMap, BTreeSet};

fn check_prefixes(result: &inference::Inference) {
    let forest = &result.forest;
    let old = forest.instruction_trees();
    let trees = result.instruction_prefix_trees().unwrap();
    assert!(trees.keys().eq(old.keys()));
    for (&pc, tree) in &trees {
        assert_eq!(tree.pc, pc);
        assert_eq!(tree.root.entry, result.graph.entry);
        assert!(std::ptr::eq(
            tree.root.relation,
            forest.entry.as_deref().unwrap()
        ));
        assert!(std::ptr::eq(tree.forest_pending, forest.pending.as_slice()));
        let mut seen = BTreeSet::new();
        let mut stack = vec![(
            &tree.root.node,
            Vec::<(inference::Edge, &inference::PrefixBranch<'_>)>::new(),
        )];
        let mut leaves = 0;
        while let Some((node, path)) = stack.pop() {
            assert!(!node.terminals.is_empty() || !node.branches.is_empty());
            for (&key, leaf) in &node.terminals {
                leaves += 1;
                assert_eq!(key, leaf.key);
                assert_eq!(key.pc, pc);
                assert!(!leaf.cases().is_empty());
                for &r in leaf.cases() {
                    assert!(seen.insert(r));
                    assert_eq!(old[&pc].matching_cases(r), Some(leaf.cases()));
                    let case = leaf.resolve(r).unwrap();
                    assert_eq!(case.occurrence.observation_key(), key);
                    assert!(std::ptr::eq(case.occurrence, forest.occurrence(r).unwrap()));
                    assert_eq!(path.len(), case.migrations.len());
                    for ((edge, branch), step) in path.iter().zip(case.migrations) {
                        assert_eq!(*edge, step.edge);
                        assert!(branch.migrations.iter().any(|&m| std::ptr::eq(m, step)));
                    }
                }
            }
            for (&edge, branch) in &node.branches {
                let mut next = path.clone();
                next.push((edge, branch));
                stack.push((&branch.child, next));
            }
        }
        assert_eq!(leaves, old[&pc].leaves.len());
        assert_eq!(seen, old[&pc].references().collect());
    }
}

fn load<'a>(
    ctx: &'a smt::Context,
    scope: &GlobalRelation,
) -> Solver<'a, isla_lib::bitvector::b129::B129> {
    let mut solver = Solver::new(ctx);
    for d in scope.definitions() {
        solver.add(d.clone());
    }
    solver
}

fn bytes(f: &Forest, r: ObservationRef, i: u8) -> Vec<ByteSource<'_>> {
    let reads = f.read_history(r).unwrap();
    let [read] = reads.as_slice() else {
        panic!("expected one read")
    };
    read.byte_sources(i).unwrap()
}

// The first matching write supplies this byte. A symbolic offset may
// leave syntactic alternatives, even when only one is feasible.
fn writer(f: &Forest, r: ObservationRef, i: u8) -> (usize, &BoundAccess, u8) {
    let reads = f.read_history(r).unwrap();
    let [read] = reads.as_slice() else {
        panic!("expected one read")
    };
    for source in read.byte_sources(i).unwrap() {
        if let ByteSource::Write {
            instance,
            access,
            byte,
            matches,
        } = source
        {
            match read.prefix.check(&matches).unwrap() {
                SmtResult::Unsat => continue,
                SmtResult::Sat => {
                    prove(read.prefix, matches);
                    return (instance, access, byte);
                }
                SmtResult::Unknown => panic!("unresolved prior writer"),
            }
        }
    }
    panic!("no feasible preceding write")
}

fn graph_for(code: &[u8], binding: &Binding, limits: &Limits) -> inference::SourceGraph {
    inference::with_sources(code, None, binding, limits, None, |s| {
        Ok(s.into_parts().0.into_graph())
    })
    .unwrap()
}

fn both(scope: &GlobalRelation, condition: Exp<Sym>) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = load(&ctx, scope);
    let loc = SourceLoc::unknown();
    assert_eq!(solver.check_sat_with(&condition, loc), SmtResult::Sat);
    assert_eq!(
        solver.check_sat_with(&Exp::Not(Box::new(condition)), loc),
        SmtResult::Sat
    );
}

fn parity(scope: &GlobalRelation, odd: bool) -> Exp<Sym> {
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
        c.jr ra
    ",
    )
}

#[test]
fn branch_prefixes_and_rejoining_reads() {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("ctx_8".into(), 17)]);
    let machine = program();
    let binding = returns::leaf(&binding, &limits, &machine, &[28]);
    let graph = graph_for(&machine, &binding, &limits);
    let result = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    check_prefixes(&result);
    assert!(graph.decode.constructors == result.graph.decode.constructors);
    assert_eq!(graph.decode.roles, result.graph.decode.roles);
    let forest = &result.forest;
    let inputs = forest.entry.as_ref().unwrap().inputs();
    let byte = term(&inputs["packet_0"]);
    let one = eq(term(&inputs["packet_length"]), bits64(1, 64));
    assert_eq!(result.graph.entry, binding.code_base);
    assert_eq!(step(&forest.program, 0x801c).instruction.extra, 2);
    assert_eq!(ends(forest).len(), 3);
    assert!(forest.pending.is_empty());
    assert_eq!(result.trees.len(), 5);
    assert_eq!(result.faults.len(), 1);
    let ctx = at(forest, binding.code_base, 0, "context_read");
    let first = at(forest, binding.code_base + 4, 0, "packet_read");
    let write = at(forest, binding.code_base + 20, 0, "packet_write");
    let last = at(forest, binding.code_base + 24, 0, "packet_read");
    let finish = at(forest, binding.code_base + 28, 0, "finish");
    let fault = &forest.instances[result.faults[0]];
    assert_eq!(ctx.leaves.len(), 1);
    let entry_tree = result
        .instruction_prefix_tree(binding.code_base)
        .unwrap()
        .unwrap();
    let entry_ref = ctx.leaves[0].cases[0];
    let root = &entry_tree.root.node;
    assert!(root.branches.is_empty());
    assert_eq!(root.terminals.len(), 1);
    let entry_leaf = &root.terminals[&forest.occurrence(entry_ref).unwrap().observation_key()];
    assert!(entry_leaf.resolve(entry_ref).unwrap().migrations.is_empty());
    assert_eq!(first.leaves.len(), 1);
    assert_eq!(fault.fault.as_ref().unwrap().kind, "runtime_packet_bounds");
    assert_eq!(write.leaves.len(), 1);
    assert_eq!(last.leaves.len(), 2);
    assert_eq!(finish.leaves.len(), 2);
    let early = ctx.leaves[0].cases[0];
    let read = first.leaves[0].cases[0];
    let store = write.leaves[0].cases[0];

    both(
        &forest.occurrence(early).unwrap().relation.global,
        one.clone(),
    );
    let event = forest.occurrence(read).unwrap();
    assert_eq!(forest.history(read).unwrap(), [early, read]);
    // The load has its data before the destination write. The instruction's
    // native trace acquires that write only in the completed migration.

    let read_scope = &event.relation.global;
    let after = &forest.instances[read.instance];
    assert_eq!(
        read_scope.state.get("x6"),
        forest.entry.as_ref().unwrap().state.get("x6")
    );
    prove(
        &after.output.global,
        eq(
            term(&after.output.global.state["x6"]),
            Exp::ZeroExtend(24, byte.clone().into()),
        ),
    );
    let access = after
        .accesses
        .iter()
        .find(|a| a.instruction == event.pc)
        .unwrap();
    assert_eq!(access.memory_key(), event.key);
    assert!(matches!(&bytes(forest, read, 0)[..], [ByteSource::Entry]));
    assert!(
        forest.read_history(read).unwrap()[0]
            .byte_sources(1)
            .is_err()
    );
    prove(&event.relation.global, one.clone());
    both(&event.relation.global, parity(&event.relation.global, true));
    prove(
        &event.relation.global,
        eq(
            term(&event.event.fields["value"]),
            Exp::ZeroExtend(56, Box::new(byte.clone())),
        ),
    );
    let written = forest.occurrence(store).unwrap();
    prove(
        &written.relation.global,
        parity(&written.relation.global, true),
    );
    prove(
        &written.relation.global,
        eq(
            term(&written.event.fields["value"]),
            Exp::ZeroExtend(56, Box::new(inc(byte.clone(), 1))),
        ),
    );
    for leaf in &last.leaves {
        let [id] = leaf.cases[..] else {
            panic!("single case expected")
        };
        let last = forest.occurrence(id).unwrap();
        let history = forest.history(id).unwrap();
        let migrations = forest.migration_history(id).unwrap();

        let branch = migrations.iter().find(|m| m.edge.source == 0x800c).unwrap();
        let redirected = branch.edge.arm == Arm::Taken;
        let target = branch.edge.target.unwrap();
        let successor = ancestry(forest, id.instance)
            .into_iter()
            .find(|n| n.source == target)
            .unwrap();
        for state in [&successor.input.global, &branch.output.global] {
            prove(state, parity(state, !redirected));
            prove(state, one.clone());
        }
        let expected = if redirected {
            assert_eq!(history, [early, read, id]);
            assert!(matches!(&bytes(forest, id, 0)[..], [ByteSource::Entry]));
            byte.clone()
        } else {
            assert_eq!(history, [early, read, store, id]);

            let (instance, access, index) = writer(forest, id, 0);
            assert_eq!(index, 0);
            assert_eq!(instance, store.instance);
            assert_eq!(access.instruction, written.pc);
            inc(byte.clone(), 1)
        };
        prove(
            &last.relation.global,
            parity(&last.relation.global, !redirected),
        );
        prove(
            &last.relation.global,
            eq(
                term(&last.event.fields["value"]),
                Exp::ZeroExtend(56, Box::new(expected)),
            ),
        );
        assert_eq!(term(&last.relation.global.inputs()["ctx_8"]), bits64(17, 8));
        assert_eq!(inputs, last.relation.global.inputs());
        for input in inputs.values() {
            if let Val::Symbolic(sym) = input {
                assert_eq!(
                    last.relation.global.symbol_scope(*sym),
                    forest.entry.as_ref().unwrap().symbol_scope(*sym)
                );
            }
        }
    }

    prove(&fault.output.global, Exp::Not(Box::new(one)));
    assert_eq!(result.trees, forest.input_trees());
    for (site, tree) in &result.trees {
        assert_eq!(tree, &forest.query_site(*site).unwrap());
    }
}

#[test]
fn incomplete_arms_keep_their_inputs_and_prior_observations() {
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 6,
        ..Limits::default()
    };
    let machine = program();
    let binding = returns::leaf(&binding, &limits, &machine, &[28]);
    let inference = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    check_prefixes(&inference);
    let forest = inference.forest;
    assert_eq!(forest.pending.len(), 1);
    assert_eq!(ends(&forest).len(), 1);

    let stopped = &forest.pending[0];
    assert_eq!(stopped.location, 24);
    assert_eq!(
        retired_pcs(&forest, stopped.instance.unwrap()),
        [0, 4, 8, 12, 16, 20]
    );
    let condition = &stopped.condition.global;
    prove(condition, parity(condition, true));
    let tree = at(&forest, binding.code_base + 20, 0, "packet_write");
    assert_eq!(tree.pending, [0]);
    assert_eq!(tree.leaves.len(), 1);
    let absent = inference::ObservationKey {
        pc: binding.code_base + 20,
        ordinal: 0,
        kind: "map_write",
    };
    assert!(forest.query_site(absent).is_none());
    assert!(forest.pending_for(absent).is_empty());
    let result = at(&forest, binding.code_base + 28, 0, "finish");
    assert_eq!(result.leaves.len(), 1);

    let prefix = &forest
        .occurrence(result.leaves[0].cases[0])
        .unwrap()
        .relation
        .global;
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
        sltiu a0, zero, 16
        jal ra, 236
        lw ra, 12(sp)
        addi sp, sp, 16
        .option rvc
        c.jr ra
    ",
    );
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.map = Some(whole_model::MapBinding {
        handle: 1024,
        values_base: 0x6000,
        symbol: None,
    });
    let limits = Limits {
        packet_capacity: 4,
        map: Some(whole_model::MapContract {
            id: 1,
            kind: whole_model::MapKind::Hash,
            entries: 1,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let binding = returns::bind(
        &binding,
        &limits,
        &machine,
        &[32],
        "save ra at sp+12, dispatch reads the packet, restore ra at sp+12",
    );
    let mut result = inference::infer(&machine, None, &binding, &limits, &BTreeMap::new()).unwrap();
    check_prefixes(&result);
    let forest = &result.forest;
    let requests = at(forest, binding.code_base + 20, 0, "helper_call");
    let reads = at(forest, binding.code_base + 20, 1, "packet_read");
    let lookups = at(forest, binding.code_base + 20, 2, "map_lookup");
    assert_eq!(forest.pending.len(), 1);
    assert_eq!(ends(forest).len(), 2);
    assert_eq!(requests.leaves.len(), 1);
    assert_eq!(requests.leaves[0].cases.len(), 1);
    assert_eq!(reads.leaves.len(), 1);
    assert_eq!(reads.leaves[0].cases.len(), 1);
    assert_eq!(lookups.leaves.len(), 1);
    assert_eq!(lookups.leaves[0].cases.len(), 2);
    let by_pc = forest.instruction_trees();
    let pc = binding.code_base + 20;
    let single = result.instruction_prefix_tree(pc).unwrap().unwrap();
    let mut node = &single.root.node;
    for step in forest
        .migration_history(requests.leaves[0].cases[0])
        .unwrap()
    {
        node = &node.branches[&step.edge].child;
    }
    assert_eq!(node.terminals.len(), 3);
    let lookup_key = forest
        .occurrence(lookups.leaves[0].cases[0])
        .unwrap()
        .observation_key();
    assert_eq!(node.terminals[&lookup_key].cases().len(), 2);
    let request_leaf = &node.terminals[&forest
        .occurrence(requests.leaves[0].cases[0])
        .unwrap()
        .observation_key()];
    let pooled = &by_pc[&pc];
    assert_eq!(Some(pooled), forest.query_where(|_, o| o.pc == pc).as_ref());
    assert_eq!(pooled.leaves.len(), 3);
    assert_eq!(pooled.references().count(), 4);
    assert_eq!(pooled.pending, requests.pending);
    for site in [&requests, &reads, &lookups] {
        for leaf in &site.leaves {
            for &r in &leaf.cases {
                assert_eq!(pooled.matching_cases(r), Some(leaf.cases.as_slice()));
            }
        }
    }
    for r in lookups.references() {
        let prefix: Vec<_> = forest
            .history(r)
            .unwrap()
            .into_iter()
            .map(|reference| forest.occurrence(reference).unwrap())
            .filter(|o| o.pc == pc)
            .map(|o| (o.ordinal, o.event.kind))
            .collect();
        assert_eq!(
            prefix,
            [(0, "helper_call"), (1, "packet_read"), (2, "map_lookup")]
        );
    }
    let call = requests.leaves[0].cases[0];
    let read = reads.leaves[0].cases[0];
    let request = forest.occurrence(call).unwrap();

    assert_eq!(term(&request.event.fields["helper_id"]), bits64(1, 64));
    assert_eq!(forest.helper_key_projections(call).unwrap().len(), 1);
    assert!(!request.event.fields.contains_key("key"));

    let key = &forest.helper_key_projections(call).unwrap()[0];
    assert_eq!(result.previous(read).unwrap(), Some(call));
    assert!(matches!(&bytes(forest, call, 2)[..], [ByteSource::Entry]));
    let input = request.relation.global.inputs();
    let valid = eq(term(&input["packet_length"]), bits64(4, 64));
    let key_term = term(&key.read.value);
    let packet_key = (0..4)
        .rev()
        .map(|i| term(&input[&format!("packet_{i}")]))
        .reduce(|a, b| Exp::Concat(Box::new(a), Box::new(b)))
        .unwrap();
    prove(&key.relation.global, eq(key_term.clone(), packet_key));
    assert_eq!(term(&key.map_id), bits64(1, 64));
    let found = Exp::And(
        Box::new(eq(term(&input["map_present_0"]), bits64(1, 1))),
        Box::new(eq(term(&input["map_key_0"]), key_term.clone())),
    );
    both(&request.relation.global, valid.clone());
    prove(&key.relation.global, valid.clone());
    let public = forest.occurrence(read).unwrap();
    assert_eq!(term(&public.event.fields["width"]), bits64(4, 8));
    for scope in [&key.relation.global, &public.relation.global] {
        both(scope, found.clone());
        for sym in key_term.variables() {
            assert_eq!(
                scope.symbol_scope(sym),
                key.relation.global.symbol_scope(sym)
            );
        }
    }
    assert_eq!(Some(&key.read.key), public.key.as_ref());
    // Both conditions predate the hit/miss decision. Auxiliary read values
    // may be inlined, or may have fresh names private to their projection.
    prove(&public.relation.global, valid.clone());
    prove(
        &public.relation.global,
        eq(term(&public.event.fields["value"]), key_term),
    );

    let pending = &forest.pending[0];
    let stopped = &forest.instances[pending.instance.unwrap()];
    assert_eq!(stopped.observations.last().unwrap().reference, call);
    assert!(
        stopped
            .observations
            .iter()
            .all(|o| o.pc != request.pc || o.reference == call)
    );
    prove(&pending.condition.global, Exp::Not(Box::new(valid)));
    let mut hits = vec![];
    for &id in &lookups.leaves[0].cases {
        let lookup = forest.occurrence(id).unwrap();
        let hit = term(&lookup.event.fields["hit"]);
        hits.push(hit.clone());
        prove(
            &lookup.relation.global,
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
    let finish = at(forest, binding.code_base + 32, 0, "finish");
    assert_eq!(finish.leaves.len(), 1);
    assert_eq!(finish.leaves[0].cases.len(), 2);
    for &id in &finish.leaves[0].cases {
        let event = forest.occurrence(id).unwrap();
        prove(
            &event.relation.global,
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

    // The two return frames differ but share their control word. Even
    // rebuilding every tree cannot certify an invented distinction.

    result.validate().unwrap();
    let ends = finish.leaves[0]
        .cases
        .iter()
        .map(|r| r.instance)
        .collect::<Vec<_>>();
    assert_eq!(ends.len(), 2);
    assert_ne!(ends[0], ends[1]);
    let first = forest.instances[ends[0]].arrival;
    assert_eq!(first, forest.instances[ends[1]].arrival);
    // Give a real path two distinct control identities, while keeping
    // every result reachable and regenerating the entire tree directory.
    let original_request = requests.leaves[0].cases[0];
    let request_key = request_leaf.key;
    let request_path: Vec<_> = request_leaf
        .resolve(original_request)
        .unwrap()
        .migrations
        .into_iter()
        .map(|m| m.edge)
        .collect();
    let mut duplicate = inference::Arrival {
        source: forest.arrivals[first].source,
        predecessor: forest.arrivals[first].predecessor,
        successors: Default::default(),
        cases: Vec::new(),
    };
    let new = result.forest.arrivals.len();
    let split = result.forest.arrivals[first].cases.pop().unwrap();
    for &id in &split.results {
        let n = &mut result.forest.instances[id];
        n.arrival = new;
        n.arrival_case = 0;
    }
    if let Some(parent) = duplicate.predecessor {
        result.forest.arrivals[parent].successors.insert(new);
    } else {
        result.forest.first_arrivals.insert(new);
    }
    duplicate.cases.push(split);
    result.forest.arrivals.push(duplicate);
    result.trees = result.forest.input_trees();
    assert!(result.validate().is_err(), "one control word got two names");
    assert!(result.instruction_prefix_trees().is_err());
    // Exhaust the frontier inside this call. The failing request and both
    // successful results survive without executing the following instruction.
    let limited = Limits {
        max_paths: 1,
        ..limits
    };
    let binding = returns::bind(
        &binding,
        &limited,
        &machine,
        &[32],
        "only packet is read by helper; save/restore ra at sp+12",
    );
    let limited_result =
        inference::infer(&machine, None, &binding, &limited, &BTreeMap::new()).unwrap();
    check_prefixes(&limited_result);
    let limited_tree = limited_result.instruction_prefix_tree(pc).unwrap().unwrap();
    let mut node = &limited_tree.root.node;
    for edge in request_path {
        node = &node.branches[&edge].child;
    }
    let local = &node.terminals[&request_key];
    assert!(local.resolve(local.cases()[0]).is_some());
    assert!(local.resolve(original_request).is_none());
    let stopped = limited_result.forest;
    assert!(common::ends(&stopped).is_empty());
    assert_eq!(stopped.pending.len(), 3);
    assert!(
        stopped
            .query_site(inference::ObservationKey {
                pc: binding.code_base + 32,
                ordinal: 0,
                kind: "finish"
            })
            .is_none()
    );
    let calls = at(&stopped, binding.code_base + 20, 0, "helper_call");
    let [call] = calls.leaves[0].cases[..] else {
        panic!("one request")
    };
    let lookups = at(&stopped, binding.code_base + 20, 2, "map_lookup");

    assert_eq!(lookups.pending, [0, 1, 2]);
    assert_eq!(lookups.leaves[0].cases.len(), 2);
    let mut lengths = Vec::new();
    for p in &stopped.pending {
        let attempt = &stopped.instances[p.instance.unwrap()];
        let events = attempt
            .observations
            .iter()
            .filter(|o| o.pc == 0x8014)
            .collect::<Vec<_>>();
        assert_eq!(events[0].reference, call);
        lengths.push(events.len());
    }
    lengths.sort();
    assert_eq!(lengths, [1, 3, 3]);
}

fn loop_machine() -> Vec<u8> {
    assemble(
        "
        lw t0, 0(a0)
        li a3, 2
    repeat:
        lbu a0, 0(t0)
        addi a0, a0, 1
        sb a0, 0(t0)
        .option rvc
        c.addi a3, -1
        c.bnez a3, repeat
        .option rvc
        c.jr ra
    ",
    )
}

#[test]
fn loop_iterations_have_separate_cutoffs_and_writers() {
    let machine = loop_machine();
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let binding = returns::leaf(&binding, &limits, &machine, &[24]);
    let result = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    let mut contract = whole_model::tree_verification::InputContract::fixed_length(1);
    contract.fixed_inputs = pins;
    let (cases, paths) =
        whole_model::tree_verification::all_leaf_paths(&result, &contract, 42).unwrap();
    assert_eq!((cases.len(), paths.len()), (6, 1));
    check_prefixes(&result);
    let visits = result
        .instruction_prefix_tree(binding.code_base + 8)
        .unwrap()
        .unwrap();
    let mut visit = &visits.root.node;
    while visit.terminals.is_empty() {
        assert_eq!(visit.branches.len(), 1);
        visit = &visit.branches.values().next().unwrap().child;
    }
    assert_eq!(visit.terminals.len(), 1);
    assert!(!visit.branches.is_empty());
    let forest = result.forest;
    let reads = at(&forest, binding.code_base + 8, 0, "packet_read");
    let stores = at(&forest, binding.code_base + 16, 0, "packet_write");
    assert_eq!(reads.leaves.len(), 2);
    assert_eq!(stores.leaves.len(), 2);
    let ordered = |t: &ObservationTree| {
        let mut refs: Vec<_> = t.leaves.iter().map(|leaf| leaf.cases[0]).collect();
        refs.sort_by_key(|&id| forest.history(id).unwrap().len());
        refs
    };
    let reads_by_visit = ordered(&reads);
    let first = reads_by_visit[0];
    let second = reads_by_visit[1];
    let writes_by_visit = ordered(&stores);
    let store = writes_by_visit[0];
    assert_ne!(reads.leaves[0].history, reads.leaves[1].history);
    let history = forest.history(second).unwrap();
    assert_eq!(&history[1..], [first, store, second]);
    assert_eq!(forest.history(first).unwrap(), &history[..2]);

    let (instance, access, index) = writer(&forest, second, 0);
    assert_eq!(index, 0);
    assert_eq!(instance, store.instance);
    assert_eq!(access.instruction, forest.occurrence(store).unwrap().pc);
    let byte = term(&forest.entry.as_ref().unwrap().inputs()["packet_0"]);
    for (i, &id) in writes_by_visit.iter().enumerate() {
        let event = forest.occurrence(id).unwrap();
        prove(
            &event.relation.global,
            eq(
                term(&event.event.fields["value"]),
                Exp::ZeroExtend(56, Box::new(inc(byte.clone(), i as u64 + 1))),
            ),
        );
    }
}

#[test]
fn exhausted_fork_keeps_both_actual_directions() {
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 1,
        max_paths: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let machine = program();
    let binding = returns::leaf(&binding, &limits, &machine, &[28]);
    let result = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    check_prefixes(&result);
    let forest = result.forest;
    assert_eq!(forest.pending.len(), 2);
    assert!(ends(&forest).is_empty());
    let mut targets = Vec::new();

    for pending in &forest.pending {
        let edge = pending.edge.unwrap();
        let pc = edge.target.unwrap();
        assert_eq!(edge.source, 12);
        targets.push(pc);
        assert_eq!(retired_pcs(&forest, pending.instance.unwrap()), [0, 4, 8]);
        assert_eq!(edge.arm == Arm::Taken, pc == 24);
        let condition = &pending.condition.global;
        prove(
            condition,
            eq(term(&condition.state["xdp_pc"]), bits64(pc, 64)),
        );
        prove(condition, parity(condition, pc == 16));
    }
    targets.sort();
    assert_eq!(targets, [16, 24]);
    let earlier = at(&forest, binding.code_base + 4, 0, "packet_read");
    assert_eq!(earlier.leaves.len(), 1);
    assert_eq!(earlier.pending, [0, 1]);
}

#[test]
fn equal_target_pcs_do_not_erase_the_taken_direction() {
    let machine = assemble(
        "
        beqz a1, join
    join:
        .option rvc
        c.jr ra
    ",
    );
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.parameter_registers.insert("flag".into(), 11);
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("flag".into(), 8)]),
        ..Limits::default()
    };
    let binding = returns::leaf(&binding, &limits, &machine, &[4]);
    let result = inference::infer(&machine, None, &binding, &limits, &BTreeMap::new()).unwrap();
    check_prefixes(&result);
    let inference::Inference { graph, forest, .. } = result;
    let arms = graph.predecessors[&4]
        .iter()
        .filter(|e| e.source == 0)
        .map(|e| e.arm)
        .collect::<Vec<_>>();
    assert_eq!(arms.len(), 2);
    assert!(arms.contains(&Arm::Taken) && arms.contains(&Arm::Fallthrough));
    assert!(graph.sources.keys().all(|pc| *pc != 0));
    let returns = at(&forest, binding.code_base + 4, 0, "finish");
    assert_eq!(returns.leaves.len(), 2);
    for leaf in &returns.leaves {
        let id = leaf.cases[0];
        let occurrence = forest.occurrence(id).unwrap();
        let branch = forest.migration_history(id).unwrap()[0];

        let redirected = branch.edge.arm == Arm::Taken;
        assert_eq!(branch.edge.target, Some(4));
        assert_eq!(forest.instances[id.instance].source, 4);
        let flag = term(&occurrence.relation.global.inputs()["arg_flag"]);
        prove(
            &occurrence.relation.global,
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
        sltiu a0, zero, 16
        jal ra, 232
        lbu a1, 0(a0)
        addi a1, a1, 1
        sb a1, 0(a0)
        lbu a0, 0(a0)
        lw ra, 0(sp)
        addi sp, sp, 16
        .option rvc
        c.jr ra
    ",
    );
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.parameter_registers.insert("key".into(), 11);
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.map = Some(whole_model::MapBinding {
        handle: 1024,
        values_base: 0x6000,
        symbol: None,
    });
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("key".into(), 32)]),
        map: Some(whole_model::MapContract {
            id: 1,
            kind: whole_model::MapKind::Hash,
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
    let binding = returns::bind(
        &binding,
        &limits,
        &machine,
        &[52],
        "save ra at sp+0, key at sp+12 or a separate object, restore ra at sp+0",
    );
    let forest = inference::infer(&machine, None, &binding, &limits, &pins)
        .unwrap()
        .forest;
    assert!(forest.pending.is_empty());
    assert_eq!(ends(&forest).len(), 1);
    let history = finished_history(&forest);
    let kinds: Vec<_> = history
        .iter()
        .map(|&r| forest.occurrence(r).unwrap().event.kind)
        .collect();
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

    let by_pc = forest.instruction_trees();
    let pc = binding.code_base + 24;
    let call = &by_pc[&pc];
    assert_eq!(call.leaves.len(), 2);
    assert_eq!(call.references().collect::<Vec<_>>(), history[..2]);
    assert_eq!(forest.occurrence(history[1]).unwrap().ordinal, 2);
    for (offset, reference) in [(28, history[2]), (36, history[3]), (40, history[4])] {
        assert_eq!(
            by_pc[&(binding.code_base + offset)]
                .references()
                .collect::<Vec<_>>(),
            [reference]
        );
    }

    let [key] = forest.helper_key_projections(history[0]).unwrap() else {
        panic!()
    };
    assert_eq!(key.read.key.object, LogicalObject::Stack);
    let (_, access, index) = writer(&forest, history[0], 3);
    assert_eq!(index, 3);
    assert_eq!(access.instruction, binding.code_base + 8);
    // A private key never shifts map_lookup to the public read slot.
    assert_eq!(
        at(&forest, binding.code_base + 24, 2, "map_lookup")
            .leaves
            .len(),
        1
    );
    assert!(
        forest
            .query_site(inference::ObservationKey {
                pc: binding.code_base + 24,
                ordinal: 1,
                kind: "map_lookup"
            })
            .is_none()
    );
    assert!(
        forest
            .query_site(inference::ObservationKey {
                pc: binding.code_base + 24,
                ordinal: 1,
                kind: "packet_read"
            })
            .is_none()
    );
    let value = term(&forest.entry.as_ref().unwrap().inputs()["map_value_0"]);
    for (id, delta) in [(2, 0), (4, 1)] {
        let occurrence = forest.occurrence(history[id]).unwrap();
        let byte = Exp::Extract(7, 0, Box::new(value.clone()));
        prove(
            &occurrence.relation.global,
            eq(
                term(&occurrence.event.fields["value"]),
                Exp::ZeroExtend(56, Box::new(inc(byte, delta))),
            ),
        );
    }

    let (instance, access, index) = writer(&forest, history[4], 0);
    assert_eq!(index, 0);
    assert_eq!(instance, history[3].instance);
    assert_eq!(
        access.instruction,
        forest.occurrence(history[3]).unwrap().pc
    );
}

#[test]
fn symbolic_alias_guard_explains_the_selected_byte() {
    let machine = assemble(
        "
        lw t0, 0(a0)
        lbu t1, 0(t0)
        andi t1, t1, 1
        add a2, t0, t1
        li a3, 7
        sb a3, 0(a2)
        lbu t3, 0(a2)
        lbu a0, 0(t0)
        .option rvc
        c.jr ra
    ",
    );
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 2,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 2)]);
    let binding = returns::leaf(&binding, &limits, &machine, &[32]);
    let forest = inference::infer(&machine, None, &binding, &limits, &pins)
        .unwrap()
        .forest;
    assert!(
        forest.pending.is_empty(),
        "{:?}",
        forest.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
    );
    let indexed = at(&forest, binding.code_base + 24, 0, "packet_read");
    assert_eq!(indexed.leaves.len(), 1);
    for &id in &indexed.leaves[0].cases {
        let event = forest.occurrence(id).unwrap();
        let byte = term(&event.relation.global.inputs()["packet_0"]);
        let index = Exp::Bvand(Box::new(byte), Box::new(bits64(1, 8)));
        prove(
            &event.relation.global,
            eq(
                term(&event.event.fields["offset"]),
                Exp::ZeroExtend(56, Box::new(index)),
            ),
        );
    }
    let reads = at(&forest, binding.code_base + 28, 0, "packet_read");
    assert_eq!(reads.leaves.len(), 1);
    let byte = term(&forest.entry.as_ref().unwrap().inputs()["packet_0"]);
    let same = parity(forest.entry.as_ref().unwrap(), false);
    for &id in &reads.leaves[0].cases {
        let event = forest.occurrence(id).unwrap();
        let sources = bytes(&forest, id, 0);
        let [ByteSource::Write { matches, .. }, ByteSource::Entry] = sources.as_slice() else {
            panic!("expected a conditional write and the original byte")
        };
        prove(&event.relation.global, eq(matches.clone(), same.clone()));
        let expected = Exp::Ite(
            Box::new(same.clone()),
            Box::new(bits64(7, 8)),
            Box::new(byte.clone()),
        );
        prove(
            &event.relation.global,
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
            .option rvc
            c.jr ra
        ",
    );
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.parameter_registers.insert("flag".into(), 11);
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("flag".into(), 8)]),
        ..Limits::default()
    };
    let pins = BTreeMap::from([("ctx_8".into(), 17)]);
    let binding = returns::leaf(&binding, &limits, &machine, &[8]);
    let forest = inference::infer(&machine, None, &binding, &limits, &pins)
        .unwrap()
        .forest;
    drop(machine);
    let returns = at(&forest, binding.code_base + 8, 0, "finish");
    assert_eq!(returns.leaves.len(), 2);
    let entry = forest.entry.as_ref().unwrap();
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
        let event = forest.occurrence(id).unwrap();
        let scope = &event.relation.global;

        assert_eq!(entry.inputs(), scope.inputs());
        assert_eq!(scope.symbol_scope(input), entry.symbol_scope(input));
        let Val::Symbolic(action) = event.event.fields["action"] else {
            panic!()
        };
        let namespace = scope.symbol_scope(action).unwrap();
        actions.push((action, namespace));
        let branch = forest.migration_history(id).unwrap()[0];
        let taken = branch.edge.arm == Arm::Taken;
        let is_zero = Exp::Eq(Box::new(Exp::Var(input)), Box::new(bits64(0, 8)));
        let value = Exp::Bvadd(
            Box::new(Exp::ZeroExtend(56, Box::new(Exp::Var(input)))),
            Box::new(bits64(1, 64)),
        );
        prove(
            &event.relation.global,
            Exp::And(
                Box::new(Exp::Eq(Box::new(is_zero), Box::new(Exp::Bool(taken)))),
                Box::new(Exp::Eq(Box::new(Exp::Var(action)), Box::new(value))),
            ),
        );
        let end = id.instance;
        assert_eq!(
            forest.instances[end].output.global.symbol_scope(action),
            Some(namespace)
        );
    }
    // Distinct declarations are disjoint even if a solver reuses an ID.
    assert_ne!(actions[0], actions[1]);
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
        addi a3, sp, 12
        xor a3, a3, t0
        neg a2, a1
        and a2, a2, a3
        xor a2, a2, t0
        li a1, 1024
        sltiu a0, zero, 16
        jal ra, 212
        lw ra, 0(sp)
        addi sp, sp, 16
        .option rvc
        c.jr ra
    ",
    );
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.parameter_registers.insert("private".into(), 11);
    binding.map = Some(whole_model::MapBinding {
        handle: 1024,
        values_base: 0x6000,
        symbol: None,
    });
    let limits = Limits {
        packet_capacity: 4,
        parameters: BTreeMap::from([("private".into(), 1)]),
        map: Some(whole_model::MapContract {
            id: 1,
            kind: whole_model::MapKind::Hash,
            entries: 1,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 4), ("map_present_0".into(), 0)]);
    let binding = returns::bind(
        &binding,
        &limits,
        &machine,
        &[56],
        "save ra at sp+0, key at sp+12 or a separate object, restore ra at sp+0",
    );
    let result = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    let forest = &result.forest;
    assert!(
        forest.pending.is_empty(),
        "{:?}",
        forest.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
    );
    let requests = at(forest, binding.code_base + 44, 0, "helper_call");
    let reads = at(forest, binding.code_base + 44, 1, "packet_read");
    let lookups = at(forest, binding.code_base + 44, 2, "map_lookup");
    assert_eq!(requests.leaves.len(), 1);
    let [call] = requests.leaves[0].cases[..] else {
        panic!("one shared call")
    };
    let request = forest.occurrence(call).unwrap();
    let private = eq(
        term(&request.relation.global.inputs()["arg_private"]),
        bits64(1, 1),
    );
    both(&request.relation.global, private.clone());
    assert_eq!(forest.helper_key_projections(call).unwrap().len(), 2);
    assert_eq!(reads.leaves.len(), 1);
    assert!(
        forest
            .query_site(inference::ObservationKey {
                pc: binding.code_base + 44,
                ordinal: 1,
                kind: "map_lookup"
            })
            .is_none()
    );
    assert_eq!(lookups.leaves.len(), 1);
    assert_eq!(lookups.leaves[0].cases.len(), 2);
    let mut lengths = vec![];
    for &id in &lookups.leaves[0].cases {
        let lookup = forest.occurrence(id).unwrap();
        let history = forest.history(id).unwrap();
        lengths.push(history.len());
        prove(
            &lookup.relation.global,
            eq(
                private.clone(),
                Exp::Bool(result.previous(id).unwrap() == Some(call)),
            ),
        );
        prove(
            &lookup.relation.global,
            eq(term(&lookup.event.fields["hit"]), bits64(0, 8)),
        );
    }
    lengths.sort_unstable();
    assert_eq!(lengths, [3, 4]);
}

#[test]
fn only_real_instruction_boundaries_admit_the_two_guarded_paths() {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.parameter_registers.insert("choice".into(), 11);
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("choice".into(), 8)]),
        ..Limits::default()
    };
    let interior = assemble("andi s2,sp,0\nbeq a1,zero,6\naddi a0,s2,1104\n.option rvc\nc.jr ra");
    let denied = returns::leaf(&binding, &limits, &interior, &[12]);
    // The second half of the ADDI would decode as c.li a0,2 in isolation.
    let err = inference::source_graph(&interior, None, &denied, &limits).unwrap_err();
    assert!(
        err.contains("taken target 0x800a is not an instruction start"),
        "{err}"
    );
    // Here the same operation has an actual, separate start. The guards
    // and distinct results must both survive their join at the return.
    let machine = assemble(
        "andi s2,sp,0\nbeq a1,zero,10\naddi a0,s2,1104\n.option rvc\nc.j 4\nc.li a0,2\nc.jr ra",
    );
    let binding = returns::leaf(&binding, &limits, &machine, &[16]);
    check_two_arms(&machine, &binding, &limits, 0x800e, 0x8010, 0x800c);
    let mut explicit = denied;
    explicit
        .bind_rv32_entries(&interior, None, &limits, &Extra(&interior, None, 10))
        .unwrap();
    // The original outer proof is invalidated, even though its location
    // and the primary entry did not change.
    let why = inference::source_graph(&interior, None, &explicit, &limits).unwrap_err();
    assert!(
        why.contains("without a certified outer exit") && !why.contains("taken target"),
        "{why}"
    );
    let explicit = returns::leaf(&explicit, &limits, &interior, &[12]);
    check_two_arms(&interior, &explicit, &limits, 0x800a, 0x800c, 0x8008);
    let mut stale = explicit.clone();
    stale.code_base += 16;
    let why = inference::source_graph(&interior, None, &stale, &limits).unwrap_err();
    assert!(why.contains("additional entry subject changed"), "{why}");
    let untrusted: Binding =
        serde_json::from_str(&serde_json::to_string(&explicit).unwrap()).unwrap();
    let why = inference::source_graph(&interior, None, &untrusted, &limits).unwrap_err();
    assert!(
        why.contains("taken target") && why.contains("without a certified outer exit"),
        "{why}"
    );
}

#[test]
fn supplementary_streams_have_the_same_obligations_as_regular_instructions() {
    for (upper, reason) in [
        ("lui t0, 0x82820", "indirect control transfer"),
        ("addi s6,zero,0", "UNIMP"),
    ] {
        let code = assemble(&format!("{upper}\n.option rvc\nc.j 0"));
        let mut b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
        let limits = Limits::default();
        let normal = graph_for(&code, &b, &limits);
        assert_eq!(normal.decode.constructors.len(), 2);
        b.bind_rv32_entries(&code, None, &limits, &Extra(&code, None, 2))
            .unwrap();
        let why = inference::source_graph(&code, None, &b, &limits).unwrap_err();
        assert!(why.contains("offset 2 ") && why.contains(reason), "{why}");
    }
    let code = assemble("addi zero,sp,0\n.option rvc\nc.nop\nc.j 0");
    let mut b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits::default();
    b.bind_rv32_entries(&code, None, &limits, &Extra(&code, None, 2))
        .unwrap();
    let g = graph_for(&code, &b, &limits);
    assert_eq!(
        g.decode.constructors.keys().copied().collect::<Vec<_>>(),
        [0, 2, 4, 6]
    );
    assert_eq!(
        g.decode
            .additional_entries
            .keys()
            .copied()
            .collect::<Vec<_>>(),
        [2]
    );
    assert_eq!(
        g.predecessors[&4]
            .iter()
            .map(|e| e.source)
            .collect::<BTreeSet<_>>(),
        [0, 2].into()
    );
}

fn check_two_arms(
    machine: &[u8],
    binding: &Binding,
    limits: &Limits,
    taken: u64,
    join: u64,
    alternate: u64,
) {
    let graph = graph_for(machine, binding, limits);
    for (pc, bytes, arm) in [(0x8008, 4, Arm::Fallthrough), (taken, 2, Arm::Taken)] {
        assert_eq!(graph.sources[&pc].ir[0].extra, bytes);
        assert_eq!(
            graph.sources[&pc]
                .ir
                .iter()
                .map(|i| i.pc)
                .collect::<Vec<_>>(),
            [pc]
        );
        assert!(
            graph.predecessors[&pc]
                .iter()
                .any(|e| e.source == 0x8004 && e.arm == arm)
        );
        let ancestors = &graph.tasks[&pc].ancestors;
        assert!(ancestors.contains(&0x8000) && ancestors.contains(&0x8004));
    }
    let joins = graph.predecessors[&join]
        .iter()
        .map(|e| e.source)
        .collect::<BTreeSet<_>>();
    assert_eq!(joins, BTreeSet::from([alternate, taken]));
    let f = inference::infer(machine, None, binding, limits, &BTreeMap::new())
        .unwrap()
        .forest;
    assert!(f.pending.is_empty());
    let returns = at(&f, join, 0, "finish");
    assert_eq!(returns.leaves.len(), 2);
    let mut reached = BTreeSet::new();
    for r in returns.references() {
        let event = f.occurrence(r).unwrap();
        let path = f.migration_history(r).unwrap();
        let start = path
            .iter()
            .find(|m| m.edge.source == 0x8004)
            .unwrap()
            .edge
            .target
            .unwrap();
        assert!(reached.insert(start));
        let zero = eq(
            term(&event.relation.global.inputs()["arg_choice"]),
            bits64(0, 8),
        );
        prove(&event.relation.global, eq(zero, Exp::Bool(start == taken)));
        prove(
            &event.relation.global,
            eq(
                term(&event.event.fields["action"]),
                bits64(if start == taken { 2 } else { 1104 }, 64),
            ),
        );
    }
    assert_eq!(reached, BTreeSet::from([0x8008, taken]));
}

#[test]
fn compressed_back_edge_and_jump_chain_have_no_empty_source() {
    let code = assemble(
        "
        .option rvc
        c.j body
    test:
        c.bnez a1, body
        c.j done
    body:
        c.addi a1,-1
        c.j test
    done:
        c.li a0,2
        c.jr ra
    ",
    );
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 0,
        ..Limits::default()
    };
    let binding = returns::leaf(&binding, &limits, &code, &[12]);
    let graph = graph_for(&code, &binding, &limits);
    for (pc, to, arm) in [
        (0, 6, Arm::Jump),
        (2, 6, Arm::Taken),
        (2, 4, Arm::Fallthrough),
        (4, 10, Arm::Jump),
        (8, 2, Arm::Jump),
    ] {
        assert!(
            graph.migrations[&pc]
                .edges
                .iter()
                .any(|e| e.target == Some(to) && e.arm == arm)
        );
        assert!(!graph.sources.contains_key(&pc));
    }
    assert_eq!(
        graph.tasks[&10].ancestors,
        BTreeSet::from([0, 2, 4, 6, 8, 10])
    );
    assert_eq!(
        graph.sources[&6]
            .ir
            .iter()
            .map(|i| i.pc)
            .collect::<Vec<_>>(),
        [6]
    );
    assert!(
        graph.decode.roles[&12]
            .iter()
            .any(|site| site.kind == "finish")
    );
}

#[test]
fn sampled_finish_cases_retain_branch_guards_and_fixed_inputs() {
    use whole_model::tree_verification::{InputContract, replay_paths, sample_paths};
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let machine = program();
    let binding = returns::leaf(&binding, &limits, &machine, &[28]);
    let mut contract = InputContract::fixed_length(1);
    contract.fixed_inputs = BTreeMap::from([("packet_length".into(), 1), ("ctx_8".into(), 17)]);
    let result =
        inference::infer(&machine, None, &binding, &limits, &contract.fixed_inputs).unwrap();
    let (cases, all) =
        whole_model::tree_verification::all_leaf_paths(&result, &contract, 42).unwrap();
    assert_eq!(all.len(), 2);
    assert_eq!(
        cases.len(),
        result
            .trees
            .values()
            .map(|tree| tree.references().count())
            .sum::<usize>()
    );
    let paths = sample_paths(&result, &contract, 42).unwrap();
    assert_eq!(paths, sample_paths(&result, &contract, 42).unwrap());
    assert_ne!(paths, sample_paths(&result, &contract, 43).unwrap());
    let assignment: BTreeMap<String, u64> =
        serde_json::from_value(paths[0]["inputs"].clone()).unwrap();
    let replay = replay_paths(&result, &contract, &assignment).unwrap();
    assert_eq!(replay, paths[..1]);
    for key in ["effective_seed", "refs"] {
        assert!(paths.iter().all(|p| p.get(key).is_none()));
        assert!(all.iter().all(|p| p.get(key).is_some()));
    }
    assert_ne!(all[0]["effective_seed"], all[1]["effective_seed"]);
    let mut missing = assignment.clone();
    missing.remove("packet_0");
    assert!(replay_paths(&result, &contract, &missing).is_err());
    for (name, value) in [
        ("extra", 0),
        ("packet_0", 256),
        ("ctx_8", 18),
        ("packet_length", 0),
    ] {
        let mut invalid = assignment.clone();
        invalid.insert(name.into(), value);
        assert!(replay_paths(&result, &contract, &invalid).is_err());
    }
    let mut parities = BTreeSet::new();
    for path in &paths {
        let input = &path["inputs"];
        assert_eq!(input["packet_length"], 1);
        assert_eq!(input["ctx_8"], 17);
        let byte = input["packet_0"].as_u64().unwrap();
        parities.insert(byte % 2);
        let pcs = path["segments"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|s| s.as_array().unwrap())
            .map(|f| f[0].as_u64().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(pcs.iter().filter(|&&pc| pc == 0x800c).count(), 1);
        assert_eq!(pcs.contains(&0x8014), byte % 2 == 1);
        let events = path["events"].as_array().unwrap();
        assert_eq!(
            events.last().unwrap()["fields"]["action"],
            (byte + byte % 2) & 255
        );
    }
    assert_eq!(parities, BTreeSet::from([0, 1]));
}

#[path = "common/qemu_leaves.rs"]
mod qemu_leaves;

#[test]
#[ignore = "requires an isolated QEMU/GDB guest, see tools/qemu/README.md"]
fn qemu_all_rv32_leaves() {
    for (name, machine, base, ret) in [
        ("branch", program(), 0x8000, 28),
        ("loop", loop_machine(), 0, 24),
    ] {
        let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
        binding.code_base = base;
        let limits = Limits {
            packet_capacity: 1,
            ..Default::default()
        };
        let binding = returns::leaf(&binding, &limits, &machine, &[ret]);
        let mut domain = whole_model::tree_verification::InputContract::fixed_length(1);
        domain.fixed_inputs.insert("packet_length".into(), 1);
        if name == "branch" {
            domain.fixed_inputs.insert("ctx_8".into(), 17);
        }
        let index =
            inference::infer(&machine, None, &binding, &limits, &domain.fixed_inputs).unwrap();
        qemu_leaves::run(name, "rv32", &machine, &binding, &index, &domain);
    }
}
