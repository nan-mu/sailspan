//! Assemble small programs locally and ask Z3 about their native prefix scopes.
use object::{Object, ObjectSection};
use sailspan::rv32::{self, Binding, ByteSource, Exit, Isa, Limits, Outcome, Snapshot};
use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Stdio},
};

fn assemble(source: &str) -> Vec<u8> {
    let mut assembler = Command::new("llvm-mc")
        .args(["-triple=riscv32", "-mattr=+m,+c", "-filetype=obj"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("install LLVM with the RISC-V target");
    writeln!(
        assembler.stdin.take().unwrap(),
        ".option norelax\n.option norvc\n{source}"
    )
    .unwrap();
    let output = assembler.wait_with_output().unwrap();
    assert!(output.status.success());
    let elf = object::File::parse(output.stdout.as_slice()).unwrap();
    let code = elf.section_by_name(".text").unwrap();
    assert!(code.relocations().next().is_none());
    code.data().unwrap().to_vec()
}

fn check(snapshot: &Snapshot, claim: &str, expected: &str) {
    let relation = &snapshot.relation;
    let mut z3 = Command::new("z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    // Make Z3 type-check every exported state term in this exact scope.
    let mut input = z3.stdin.take().unwrap();
    writeln!(
        input,
        "{}\n(assert {})",
        relation.smtlib, relation.predicate
    )
    .unwrap();
    for term in relation
        .inputs
        .values()
        .chain(relation.registers.values())
        .chain(snapshot.stack.values())
        .chain(snapshot.state.context.values())
        .chain(snapshot.state.changed_bytes.values())
        .chain(snapshot.state.map.values())
        .chain([&snapshot.dirty_stack_top, &snapshot.state.length])
    {
        writeln!(input, "(assert (= {term} {term}))").unwrap();
    }
    writeln!(input, "(check-sat)\n(assert {claim})\n(check-sat)").unwrap();
    drop(input);
    let output = z3.wait_with_output().unwrap();
    assert_eq!(
        String::from_utf8(output.stdout).unwrap().trim(),
        format!("sat\n{expected}"),
        "{claim}"
    );
    assert!(output.status.success());
}

fn entails(snapshot: &Snapshot, claim: &str) {
    check(snapshot, &format!("(not {claim})"), "unsat");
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
    let inputs = &forest.entry.relation.inputs;
    let byte = &inputs["packet_0"];
    let length = &inputs["packet_length"];
    let odd = format!("(= ((_ extract 0 0) {byte}) #b1)");
    let one = format!("(= {length} (_ bv1 64))");
    let inc = format!("(bvadd {byte} #x01)");
    assert_eq!(result.graph.entry, binding.code_base);
    assert_eq!(result.graph.instructions[&0x801c].width, 2);
    assert_eq!(forest.ends.len(), 3);
    assert!(forest.pending.is_empty());
    assert_eq!(result.trees.len(), 6);
    let ctx = forest.query(0, "context_read");
    let first = forest.query(4, "packet_read");
    let write = forest.query(20, "packet_write");
    let last = forest.query(24, "packet_read");
    let finish = forest.query(28, "finish");
    let fault = forest.query(4, "runtime_packet_bounds");
    assert_eq!(ctx.leaves.len(), 1);
    assert_eq!(first.leaves.len(), 1);
    assert_eq!(fault.leaves.len(), 1);
    assert_eq!(write.leaves.len(), 1);
    assert_eq!(last.leaves.len(), 2);
    assert_eq!(finish.leaves.len(), 2);
    let early = ctx.leaves[0].cases[0];
    let read = first.leaves[0].cases[0];
    let store = write.leaves[0].cases[0];
    let initial = &forest.occurrences[early].prefix;
    check(initial, &one, "sat");
    check(initial, &format!("(not {one})"), "sat");
    let event = &forest.occurrences[read];
    assert_eq!(forest.history(read).unwrap(), [early, read]);
    // The load has read its data, but has yet to write t1.
    assert_eq!(event.prefix.relation.registers["x6"], "#x00000000");
    assert_eq!(forest.byte_sources(read, 0).unwrap(), [ByteSource::Entry]);
    assert!(forest.byte_sources(read, 1).is_none());
    let first_value = &event.event.fields["value"];
    entails(
        &event.prefix,
        &format!("(and {one} (= {first_value} ((_ zero_extend 56) {byte})))"),
    );
    for condition in [odd.clone(), format!("(not {odd})")] {
        check(&event.prefix, &condition, "sat");
    }
    assert!(event.prefix.state.changed_bytes.is_empty());
    let written = &forest.occurrences[store].prefix;
    entails(
        written,
        &format!("(and {odd} (= {} {inc}))", written.state.changed_bytes[&0]),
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
        let guards = &branch.step.as_ref().unwrap().guards;
        assert_eq!(guards.len(), 1);
        let (condition, expected) = if redirected {
            assert_eq!(history, [early, read, id]);
            assert_eq!(forest.byte_sources(id, 0).unwrap(), [ByteSource::Entry]);
            (format!("(not {odd})"), byte)
        } else {
            assert_eq!(history, [early, read, store, id]);
            assert_eq!(
                forest.byte_sources(id, 0).unwrap(),
                [ByteSource::Write {
                    migration: migrations[5],
                    byte: 0,
                    matches: "true".into()
                }]
            );
            (odd.clone(), &inc)
        };
        let value = &last.event.fields["value"];
        entails(
            &last.prefix,
            &format!(
                "(and {one} {condition} {} (= {value} ((_ zero_extend 56) {expected})) (= {} #x11))",
                guards[0], inputs["ctx_8"]
            ),
        );
    }
    let fault = &forest.occurrences[fault.leaves[0].cases[0]];
    entails(&fault.prefix, &format!("(not {one})"));
    assert_eq!(result.trees, forest.trees());
    for tree in &result.trees {
        assert_eq!(tree, &forest.query(tree.file_offset, &tree.kind));
    }
    assert!(serde_json::to_vec(&result).is_ok());

    // Independent concrete Sail traces for two witnesses, after all queries.
    for (value, count) in [(127, 8), (128, 6)] {
        let mut concrete = pins.clone();
        concrete.insert("packet_length".into(), 1);
        concrete.insert("packet_0".into(), value);
        let trace = rv32::run(&machine, None, &binding, &limits, &concrete).unwrap();
        let [path] = trace.paths.as_slice() else {
            panic!()
        };
        assert_eq!(path.steps.len(), count);
        let Outcome::Return { action } = &path.outcome else {
            panic!()
        };
        let case = finish
            .leaves
            .iter()
            .map(|leaf| leaf.cases[0])
            .find(|&id| forest.migration_history(id).unwrap().len() + 1 == count)
            .unwrap();
        let event = &forest.occurrences[case];
        check(
            &event.prefix,
            &format!(
                "(and (= {byte} (_ bv{value} 8)) (= {} {action}))",
                event.event.fields["action"]
            ),
            "sat",
        );
        let history = forest.history(case).unwrap();
        assert!(
            history
                .iter()
                .map(|&id| &forest.occurrences[id].event)
                .map(|o| (o.pc, &o.kind))
                .eq(path
                    .steps
                    .iter()
                    .flat_map(|s| &s.observations)
                    .map(|o| (o.pc, &o.kind)))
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
    let Exit::Stop(Outcome::Unresolved { pc, reason }) = &stopped.exit else {
        panic!()
    };
    assert_eq!(*pc, 24);
    assert!(reason.contains("instruction budget"));
    let byte = &stopped.output.relation.inputs["packet_0"];
    let odd = format!("(= ((_ extract 0 0) {byte}) #b1)");
    entails(&stopped.output, &odd);
    let tree = forest.query(20, "packet_write");
    assert_eq!(tree.pending, forest.pending);
    assert_eq!(tree.leaves.len(), 1);
    let absent = forest.query(20, "map_write");
    assert_eq!(absent.pending, forest.pending);
    assert!(absent.leaves.is_empty());
    let result = forest.query(28, "finish");
    assert_eq!(result.leaves.len(), 1);
    entails(
        &forest.occurrences[result.leaves[0].cases[0]].prefix,
        &format!("(not {odd})"),
    );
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
    let requests = forest.query(20, "helper_call");
    let reads = forest.query(20, "packet_read");
    let lookups = forest.query(20, "map_lookup");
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
    assert_eq!(request.helper.as_ref().unwrap().id, 1);
    assert_eq!(request.helper_keys.len(), 1);
    assert!(!request.event.fields.contains_key("key"));
    let key = &request.helper_keys[0];
    assert_eq!(key.read, Some(read));
    native::validate_key(key, &forest.occurrences[read]);
    assert_eq!(forest.key_sources(call, 0, 2).unwrap(), [ByteSource::Entry]);
    let input = &request.prefix.relation.inputs;
    let valid = format!("(= {} (_ bv4 64))", input["packet_length"]);
    let found = format!(
        "(and (= {} #b1) (= {} {}))",
        input["map_present_0"], input["map_key_0"], key.key
    );
    check(&request.prefix, &format!("(not {valid})"), "sat");
    check(&request.prefix, &valid, "sat");
    entails(&key.prefix, &valid);
    for scope in [&key.prefix, &forest.occurrences[read].prefix] {
        check(scope, &found, "sat");
        check(scope, &format!("(not {found})"), "sat");
    }
    let pending = &forest.migrations[forest.pending[0]];
    assert_eq!(pending.observations, [call]);
    entails(&pending.output, &format!("(not {valid})"));
    native::validate_rejection(&pending.output);
    for &id in &lookups.leaves[0].cases {
        let lookup = &forest.occurrences[id];
        let hit = &lookup.event.fields["hit"];
        entails(
            &lookup.prefix,
            &format!("(= {hit} (ite {found} #x01 #x00))"),
        );
        assert_eq!(
            forest.history(id).unwrap(),
            [forest.history(call).unwrap()[0], call, read, id]
        );
    }
    let finish = forest.query(32, "finish");
    assert_eq!(finish.leaves.len(), 1);
    assert_eq!(finish.leaves[0].cases.len(), 2);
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
    let reads = forest.query(8, "packet_read");
    let stores = forest.query(16, "packet_write");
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
    let byte = &forest.entry.relation.inputs["packet_0"];
    for (i, leaf) in stores.leaves.iter().enumerate() {
        let event = &forest.occurrences[leaf.cases[0]];
        entails(
            &event.prefix,
            &format!(
                "(= {} (bvadd {byte} (_ bv{} 8)))",
                event.prefix.state.changed_bytes[&0],
                i + 1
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
        let Exit::Stop(Outcome::Unresolved { pc, reason }) = &pending.exit else {
            panic!()
        };
        assert!(reason.contains("path budget"));
        targets.push(*pc);
        let byte = &pending.output.relation.inputs["packet_0"];
        assert_eq!(pending.step.as_ref().unwrap().redirected, *pc == 24);
        let parity = u8::from(*pc == 16);
        entails(
            &pending.output,
            &format!("(= ((_ extract 0 0) {byte}) #b{parity})"),
        );
    }
    targets.sort();
    assert_eq!(targets, [16, 24]);
    let earlier = forest.query(4, "packet_read");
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
    let returns = forest.query(4, "finish");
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
        let flag = &occurrence.prefix.relation.inputs["arg_flag"];
        entails(
            &occurrence.prefix,
            &format!("(= (= {flag} #x00) {redirected})"),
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
        .map(|o| o.event.kind.as_str())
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
        forest.migrations[migration].step.as_ref().unwrap().pc,
        binding.code_base + 8
    );
    let value = &forest.entry.relation.inputs["map_value_0"];
    for (id, delta) in [(2, 0), (4, 1)] {
        let occurrence = &forest.occurrences[id];
        let read = &occurrence.event.fields["value"];
        let data = &occurrence.access.as_ref().unwrap().value;
        entails(
            &occurrence.prefix,
            &format!(
                "(and (= {data} {read}) (= {read} ((_ zero_extend 56) (bvadd ((_ extract 7 0) {value}) (_ bv{delta} 8)))))"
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
    let indexed = forest.query(24, "packet_read");
    assert_eq!(indexed.leaves.len(), 1);
    for &id in &indexed.leaves[0].cases {
        native::validate_offset(&forest.occurrences[id]);
    }
    let reads = forest.query(28, "packet_read");
    assert_eq!(reads.leaves.len(), 1);
    let byte = &forest.entry.relation.inputs["packet_0"];
    let same = format!("(= ((_ extract 0 0) {byte}) #b0)");
    for &id in &reads.leaves[0].cases {
        let event = &forest.occurrences[id];
        let sources = forest.byte_sources(id, 0).unwrap();
        let [ByteSource::Write { matches, .. }, ByteSource::Entry] = sources.as_slice() else {
            panic!("{sources:?}")
        };
        let value = &event.event.fields["value"];
        entails(
            &event.prefix,
            &format!(
                "(and (= {matches} {same}) (= {value} ((_ zero_extend 56) (ite {same} #x07 {byte}))))"
            ),
        );
    }
}

// Consume the in-process handles after inference. There is no program,
// instruction decoder or executor in this query.
mod native {
    use super::*;
    use isla_lib::{
        bitvector::b129::B129,
        ir::Val,
        primop_util::smt_value,
        smt::{
            self, SmtResult, Solver, Sym,
            smtlib::{Def, Exp, bits64},
        },
        source_loc::SourceLoc,
    };

    fn term(value: &Val<B129>) -> Exp<Sym> {
        smt_value(value, SourceLoc::unknown()).unwrap()
    }

    pub(super) fn prove(prefix: &Snapshot, claim: Exp<Sym>) {
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let native = prefix.native();
        for def in native.definitions() {
            match def {
                Def::DeclareConst(id, _) | Def::DeclareFun(id, ..) | Def::DefineConst(id, _) => {
                    assert!(native.symbol_scope(*id).is_some());
                }
                _ => (),
            }
            solver.add(def.clone());
        }
        let loc = SourceLoc::unknown();
        assert_eq!(solver.check_sat(loc), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&Exp::Not(Box::new(claim)), loc),
            SmtResult::Unsat
        );
    }

    pub(super) fn validate_live_key(key: &rv32::HelperKey, read: &rv32::Occurrence) {
        // The store replaces byte three of the entry, byte two of the key.
        let old = term(&key.prefix.native().inputs()["map_value_0"]);
        let expected = Exp::Concat(
            Box::new(Exp::Extract(39, 32, Box::new(old.clone()))),
            Box::new(Exp::Concat(
                Box::new(bits64(17, 8)),
                Box::new(Exp::Extract(23, 8, Box::new(old))),
            )),
        );
        prove(
            &key.prefix,
            Exp::Eq(
                Box::new(term(&key.native_fields()["key"])),
                Box::new(expected.clone()),
            ),
        );
        prove(
            &read.prefix,
            Exp::Eq(
                Box::new(term(&read.native_fields()["value"])),
                Box::new(Exp::ZeroExtend(32, Box::new(expected))),
            ),
        );
    }

    pub(super) fn validate_offset(read: &rv32::Occurrence) {
        let byte = term(&read.prefix.native().inputs()["packet_0"]);
        let index = Exp::Bvand(Box::new(byte), Box::new(bits64(1, 8)));
        let offset = term(&read.native_fields()["offset"]);
        prove(
            &read.prefix,
            Exp::Eq(
                Box::new(offset),
                Box::new(Exp::ZeroExtend(56, Box::new(index))),
            ),
        );
    }

    pub(super) fn validate_rejection(prefix: &Snapshot) {
        let length = term(&prefix.native().inputs()["packet_length"]);
        prove(
            prefix,
            Exp::Bvult(Box::new(length), Box::new(bits64(4, 64))),
        );
    }

    pub(super) fn validate_key(key: &rv32::HelperKey, read: &rv32::Occurrence) {
        let key_term = term(&key.native_fields()["key"]);
        let scope = read.prefix.native();
        for sym in key_term.variables() {
            assert_eq!(
                scope.symbol_scope(sym),
                key.prefix.native().symbol_scope(sym)
            );
        }
        let [Def::DefineConst(alias, _)] = &scope.definitions()[scope.prefix_definitions().len()..]
        else {
            panic!("expected one local definition for the extended key");
        };
        assert_eq!(scope.symbol_scope(*alias), Some(scope.id()));
        assert_eq!(read.native_fields()["value"], Val::Symbolic(*alias));
        prove(
            &read.prefix,
            Exp::Eq(
                Box::new(term(&read.native_fields()["value"])),
                Box::new(Exp::ZeroExtend(32, Box::new(key_term))),
            ),
        );
        prove(
            &key.prefix,
            Exp::Eq(
                Box::new(term(&key.native_fields()["map_id"])),
                Box::new(bits64(1, 64)),
            ),
        );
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
        let returns = forest.query(8, "finish");
        assert_eq!(returns.leaves.len(), 2);
        let entry = forest.entry.native();
        let Val::Symbolic(input) = entry.inputs()["arg_flag"] else {
            panic!()
        };
        assert_eq!(term(&entry.inputs()["ctx_8"]), bits64(17, 8));
        let mut actions = Vec::new();
        for leaf in &returns.leaves {
            let id = leaf.cases[0];
            let event = &forest.occurrences[id];
            let scope = event.prefix.native();
            assert_ne!(scope.id(), entry.id());
            assert!(std::ptr::eq(entry.inputs(), scope.inputs()));
            assert_eq!(scope.symbol_scope(input), entry.symbol_scope(input));
            let Val::Symbolic(action) = event.native_fields()["action"] else {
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
                forest.migrations[end].output.native().symbol_scope(action),
                Some(namespace)
            );
        }
        assert_eq!(actions[0].0, actions[1].0);
        assert_ne!(actions[0].1, actions[1].1);
    }
}

fn repeated_lookup(offset: u8) -> rv32::Forest {
    // Re-enter the same dispatch site, first with a stack key, then with
    // four bytes of the live value. A later byte load is a separate read.
    let machine = assemble(&format!(
        "
        addi sp, sp, -16
        sw ra, 0(sp)
        li t0, 42
        sw t0, 12(sp)
        addi a2, sp, 12
        li s1, 2
    again:
        li a1, 1024
        li a0, 1
        jal ra, 224
        addi s1, s1, -1
        beqz s1, done
        li t0, 17
        sb t0, 3(a0)
        addi a2, a0, {offset}
        j again
    done:
        beqz a0, exit
        lbu a0, 0(a0)
    exit:
        lw ra, 0(sp)
        addi sp, sp, 16
        ret
        "
    ));
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.map = Some(rv32::MapBinding {
        handle: 1024,
        values_base: 0x6000,
        symbol: None,
    });
    let limits = Limits {
        packet_capacity: 0,
        map: Some(rv32::MapContract {
            id: 41,
            kind: rv32::MapKind::Hash,
            entries: 2,
            value_bytes: 8,
        }),
        ..Limits::default()
    };
    let pins = BTreeMap::from([
        ("map_key_0".into(), 42),
        ("map_present_0".into(), 1),
        ("map_key_1".into(), 0xdd11_ff00),
        ("map_present_1".into(), 1),
        ("map_value_1".into(), 73),
    ]);
    rv32::infer(&machine, None, &binding, &limits, &pins)
        .unwrap()
        .forest
}

#[test]
fn live_key_belongs_to_the_reentered_call_before_hit_testing() {
    let forest = repeated_lookup(1);
    assert!(forest.pending.is_empty());
    assert_eq!(forest.ends.len(), 2);
    let calls = forest.query(32, "helper_call");
    assert_eq!(calls.leaves.len(), 2);
    assert!(calls.leaves.iter().all(|leaf| leaf.cases.len() == 1));
    let reads = forest.query(32, "map_read");
    let [leaf] = reads.leaves.as_slice() else {
        panic!("expected one key read")
    };
    let &[read] = leaf.cases.as_slice() else {
        panic!("hit and miss must share the read")
    };
    let source = &forest.occurrences[read];
    let history = forest.history(read).unwrap();
    let &[first, first_lookup, write, second, _] = history.as_slice() else {
        panic!("unexpected history before key read");
    };
    let original = &forest.occurrences[first];
    let request = &forest.occurrences[second];
    assert_ne!(first, second);
    assert_eq!(original.event.pc, request.event.pc);
    assert_eq!(
        forest.occurrences[first_lookup].event.fields["key"],
        "#x0000002a"
    );
    let [private] = original.helper_keys.as_slice() else {
        panic!("missing private key")
    };
    assert_eq!(private.access.object, rv32::Object::Stack);
    assert_eq!(private.key, "#x0000002a");
    assert!(private.read.is_none());
    let [key] = request.helper_keys.as_slice() else {
        panic!("missing live key on second request")
    };
    assert_eq!(key.read, Some(read));
    assert!(source.helper_keys.is_empty());
    assert_eq!(source.arrival, request.arrival);
    assert_eq!(
        key.access.address,
        request.helper.as_ref().unwrap().arguments[1]
    );
    for access in [&key.access, source.access.as_ref().unwrap()] {
        assert_eq!(access.object, rv32::Object::MapValue);
        assert!(access.completed && !access.write);
        assert_eq!(access.bytes, 4);
        assert_eq!(access.offset, "#x0000000000000001");
        assert_eq!(access.value, source.event.fields["value"]);
    }
    assert_eq!(source.event.fields["key"], "#x0000002a");
    assert_eq!(source.event.fields["map_id"], key.map_id);
    assert_eq!(source.event.fields["width"], "#x04");
    native::validate_live_key(key, source);
    for byte in 0..4 {
        let sources = forest.key_sources(second, 0, byte).unwrap();
        assert_eq!(Some(&sources), forest.byte_sources(read, byte).as_ref());
        let mut guards = Vec::new();
        for candidate in sources {
            if let ByteSource::Write {
                migration,
                byte: 0,
                matches,
            } = candidate
                && forest.migrations[migration].observations.contains(&write)
            {
                guards.push(matches);
            }
        }
        let written = guards
            .into_iter()
            .fold("false".into(), |g, m| format!("(or {g} {m})"));
        entails(&key.prefix, &format!("(= {written} {})", byte == 2));
    }
    assert!(forest.key_sources(second, 0, 4).is_none());

    // Neither early cutoff may assume the later lookup's outcome.
    for prefix in [&request.prefix, &source.prefix, &key.prefix] {
        let old = &prefix.relation.inputs["map_value_0"];
        for v in ["#x000000ddeeff0011", "#x0000000000000000"] {
            check(prefix, &format!("(= {old} {v})"), "sat");
        }
    }
    let results = &forest.arrivals[request.arrival].results;
    assert_eq!(results.len(), 2);
    for &id in results {
        let &[call, input, result] = forest.migrations[id].observations.as_slice() else {
            panic!("expected only call, read and lookup");
        };
        assert_eq!((call, input), (second, read));
        let lookup = &forest.occurrences[result];
        assert_eq!(lookup.event.kind, "map_lookup");
        let fields = &lookup.event.fields;
        entails(
            &lookup.prefix,
            &format!(
                "(and (= {} {}) (= {} (ite (= {} #xdd11ff00) #x01 #x00)))",
                fields["key"], key.key, fields["hit"], key.key
            ),
        );
    }
    let later = forest.query(64, "map_read");
    assert_eq!(later.leaves.len(), 1);
    let load = &forest.occurrences[later.leaves[0].cases[0]];
    assert!(load.helper_keys.is_empty());
    assert_eq!(load.access.as_ref().unwrap().bytes, 1);
    entails(
        &load.prefix,
        &format!(
            "(and (= {} #xdd11ff00) (= {} (_ bv73 64)))",
            load.event.fields["key"], load.event.fields["value"]
        ),
    );
}

#[test]
fn rejected_live_key_keeps_only_its_request_and_the_committed_prefix() {
    let forest = repeated_lookup(5); // Only three bytes left in the entry.
    assert!(forest.ends.is_empty());
    let &[pending] = forest.pending.as_slice() else {
        panic!("expected one rejection")
    };
    let stopped = &forest.migrations[pending];
    assert!(
        matches!(&stopped.exit, Exit::Stop(Outcome::Unresolved { pc: 0x8020, reason })
        if reason.contains("unsupported Sail operation"))
    );
    let &[second] = stopped.observations.as_slice() else {
        panic!("expected only the request")
    };
    let request = &forest.occurrences[second];
    assert_eq!(request.event.kind, "helper_call");
    assert!(request.helper_keys.is_empty());
    assert_eq!(
        request.helper.as_ref().unwrap().arguments[1],
        "#x0000000000006005"
    );
    let history = forest.history(second).unwrap();
    assert!(
        history
            .iter()
            .map(|&id| forest.occurrences[id].event.kind.as_str())
            .eq(["helper_call", "map_lookup", "map_write", "helper_call"])
    );
    assert_eq!(forest.occurrences[history[0]].helper_keys.len(), 1);
    assert_eq!(forest.query(32, "helper_call").leaves.len(), 2);
    let reads = forest.query(32, "map_read");
    assert!(reads.leaves.is_empty());
    assert_eq!(reads.pending, [pending]);
    assert_eq!(forest.query(32, "map_lookup").leaves.len(), 1);
    assert_eq!(request.prefix.state.map, stopped.output.state.map);
}
