//! #69. Replay definitions on a blank solver. All path assertions, including
//! the entry contract, are propositions to compare, never hypotheses.
use super::{oracle::*, *};
use Expression as E;
use isla_lib::{
    bitvector::{BV, b129::B129},
    smt::{
        self, Event, Model, Solver, Sym,
        smtlib::{Def, Ty},
    },
    source_loc::SourceLoc,
};
use std::collections::HashSet;

// Isla introduces fresh, private sum-type discriminants. A restriction to a
// nonempty list of constructors may be assumed only for a fresh non-input tag.
fn tag_domain(mut term: &E) -> Option<Sym> {
    let mut tag = None;
    while let E::Or(head, tail) = term {
        let E::Eq(lhs, rhs) = head.as_ref() else {
            return None;
        };
        let (E::Var(id), E::Bits64(bits)) = (lhs.as_ref(), rhs.as_ref()) else {
            return None;
        };
        if bits.len() != 32 || tag.is_some_and(|t| t != *id) {
            return None;
        }
        tag = Some(*id);
        term = tail;
    }
    if term == &E::Bool(false) { tag } else { None }
}

fn prove(g: &GlobalRelation, path: &[usize], outcome: Option<bool>, checks: Vec<(String, E)>) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    let mut assertions = Vec::new();
    let mut tags = HashSet::new();
    let mut widths = HashMap::new();
    let external = g
        .original
        .values()
        .map(|v| match v {
            Value::Symbolic(s) => *s,
            _ => panic!("#69 fixed input {v:?}"),
        })
        .collect::<HashSet<_>>();
    assert_eq!(
        external.len(),
        g.original.len(),
        "#69 two external inputs share a symbol"
    );
    for event in fresh_domains::sat_prefix(g.checkpoint()).into_iter().rev() {
        let Event::Smt(def, ..) = event else { continue };
        match def {
            Def::DeclareConst(id, Ty::BitVec(width)) => {
                assert!(widths.insert(*id, *width).is_none());
                solver.add(def.clone());
            }
            Def::Assert(term) => {
                assertions.push(term.clone());
                if let Some(id) = tag_domain(term)
                    && !external.contains(&id)
                    && widths.get(&id) == Some(&32)
                    && tags.insert(id)
                {
                    solver.add(def.clone());
                }
            }
            _ => solver.add(def.clone()),
        }
    }
    let vocabulary = [
        ("packet_length", 64),
        ("map_present_0", 1),
        ("map_key_0", 32),
        ("map_value_0", 32),
    ]
    .into_iter()
    .map(|(s, w)| (s.to_string(), w))
    .chain((0..32).map(|i| (format!("packet_{i}"), 8)))
    .chain((8..16).map(|i| (format!("ctx_{i}"), 8)))
    .collect::<BTreeMap<_, _>>();
    assert_eq!(
        g.original
            .iter()
            .map(|(k, v)| {
                let Value::Symbolic(id) = v else {
                    unreachable!()
                };
                (k.clone(), widths[id])
            })
            .collect::<BTreeMap<_, _>>(),
        vocabulary,
        "#69 external inputs"
    );
    assert!(
        g.constraints().eq(assertions.iter()),
        "#69 {path:?} public constraints lost a guard"
    );
    let actual = all(assertions);
    let expected = condition(g, path, outcome);
    let loc = SourceLoc::unknown();
    let label = format!("#69 path={path:?} hit={outcome:?}");
    assert_eq!(
        solver.check_sat_with(&expected, loc),
        SmtResult::Sat,
        "{label} unreachable expected prefix"
    );
    let reject = |solver: &mut Solver<B129>, counter: E, part: &str| match solver
        .check_sat_with(&counter, loc)
    {
        SmtResult::Unsat => (),
        SmtResult::Unknown => panic!("{label} unknown {part}"),
        SmtResult::Sat => {
            let mut model = Model::new(solver);
            model.set_complete_model(true);
            let values = g
                .original
                .iter()
                .map(|(k, v)| (k, model.get_exp(&expr(v)).unwrap().unwrap_exp()))
                .collect::<Vec<_>>();
            panic!("{label} {part} violated {counter:?}, counterexample {values:?}");
        }
    };
    reject(
        &mut solver,
        neg(eq(expected.clone(), actual)),
        "expected XOR actual domain",
    );
    solver.assert(expected);
    if solver.check_sat_with(&neg(all(checks.iter().map(|(_, e)| e.clone()))), loc)
        != SmtResult::Unsat
    {
        for (field, e) in checks {
            reject(&mut solver, neg(e), &field);
        }
        panic!("{label} cannot establish joint state");
    }
}

fn vector<'a>(g: &'a GlobalRelation, name: &str) -> &'a [Value] {
    let Value::Vector(items) = g.state[name].as_ref() else {
        panic!("#69 {name} is not a vector")
    };
    items
}

// Execute only the hand calculation on completed segments. The state being
// checked may be the input of a segment, its output, or a migration boundary.
fn state(g: &GlobalRelation, done: &[usize], hit: Option<bool>) -> Vec<(String, E)> {
    let mut checks = vec![];
    let mut check = |name: String, v: &Value, want: E| checks.push((name, eq(expr(v), want)));
    let mut regs = vec![u(0, 64); 11];
    regs[1] = u(0x2000, 64);
    regs[10] = u(0x4000, 64);
    let mut bytes = (0..32).map(|j| x(g, j)).collect::<Vec<_>>();
    let mut stack = 0;
    let mut j = 0;
    let mut value = input(g, "map_value_0");
    for &slot in done {
        match slot {
            0 => {
                regs[6] = u(0x10000, 64);
                regs[7] = input(g, "packet_length");
            }
            4 => {
                regs[7] = E::ZeroExtend(56, mask(x(g, 0), 3).into());
                regs[8] = E::ZeroExtend(56, mask(x(g, 1), 1).into());
                bytes[4] = u(0x33, 8);
            }
            10 => regs[9] = u(0x10002, 64),
            13 => regs[9] = u(0x3fff, 64),
            15 => {
                if done.contains(&10) {
                    bytes[2] = u(7, 8)
                } else {
                    stack = 7
                }
                regs[9] = u(0, 64);
            }
            18 => {
                bytes[3] = u(j, 8);
                j += 1;
                regs[9] = u(j, 64);
            }
            21 => {
                regs[8] = E::ZeroExtend(56, x(g, 8 + usize::from(done.contains(&10))).into());
                regs[0] = u(if hit.unwrap() { 0x9000 } else { 0 }, 64);
                check(
                    "lookup key".into(),
                    &g.state["xdp_last_map_key"],
                    key(g, done),
                );
                check(
                    "lookup pointer".into(),
                    &g.state["xdp_last_map_ptr"],
                    regs[0].clone(),
                );
            }
            28 => {
                value = plus(value, u(1, 32));
                regs[1] = E::ZeroExtend(32, value.clone().into());
            }
            31 | 35 => regs[0] = result(g, done),
            36 => (),
            _ => unreachable!(),
        }
    }
    if done.contains(&21) {
        let dirty = g.register_dirty_mask().unwrap();
        let expected = if done.contains(&28) { 0x3c } else { 0x3e };
        check("post-lookup dirty mask".into(), dirty, u(expected, 16));
    }
    for (i, r) in regs.into_iter().enumerate() {
        // Lookup invalidates argument registers. Only the hit path writes R1 again.
        if done.contains(&21) && (1..=5).contains(&i) && !(i == 1 && done.contains(&28)) {
            continue;
        }
        check(format!("R{i}"), &vector(g, "xdp_regs")[i], r);
    }
    for i in 8..16 {
        check(
            format!("context[{i}]"),
            &vector(g, "xdp_ctx_extra")[i],
            input(g, &format!("ctx_{i}")),
        );
    }
    for (i, b) in bytes.into_iter().enumerate() {
        check(format!("packet[{i}]"), &vector(g, "xdp_packet")[i], b);
    }
    check(
        "length".into(),
        &g.state["xdp_len"],
        input(g, "packet_length"),
    );
    check(
        "stack[-1]".into(),
        vector(g, "xdp_stack").last().unwrap(),
        u(stack, 8),
    );
    check(
        "initialized[-1]".into(),
        vector(g, "xdp_stack_initialized").last().unwrap(),
        u((stack != 0) as u64, 1),
    );
    for (field, k) in [
        ("xdp_map_keys", "map_key_0"),
        ("xdp_map_present", "map_present_0"),
    ] {
        check(field.into(), &vector(g, field)[0], input(g, k));
    }
    check(
        "map value".into(),
        &vector(g, "xdp_map_values")[0],
        E::ZeroExtend(32, value.into()),
    );
    checks
}

fn check_binding(input: &InputRelation, output: &OutputRelation, label: &str) {
    assert_eq!(input.mapping, input.global.symbols, "{label} input binding");
    assert_eq!(
        input.i,
        input.mapping.keys().copied().collect(),
        "{label} input domain"
    );
    assert_eq!(
        output.mapping, output.global.symbols,
        "{label} output binding"
    );
    assert!(
        input
            .mapping
            .iter()
            .all(|(k, v)| output.mapping.get(k) == Some(v)),
        "{label} invalidated binding"
    );
    assert_eq!(
        output.o,
        output.p.keys().copied().collect(),
        "{label} output definitions"
    );
    let changes = output
        .global
        .state
        .iter()
        .filter(|(name, value)| input.global.state.get(**name) != Some(*value))
        .map(|(&name, value)| (name, Arc::clone(value)))
        .collect::<BTreeMap<_, _>>();
    assert!(
        input
            .global
            .state
            .keys()
            .all(|name| output.global.state.contains_key(name)),
        "{label} dropped persistent entity"
    );
    assert_eq!(
        output.updates.keys().collect::<Vec<_>>(),
        changes.keys().collect::<Vec<_>>(),
        "{label} local update set"
    );
    for (name, value) in changes {
        assert_eq!(output.updates[name], value, "{label} local update {name}");
    }
    let mut used = Default::default();
    for value in output.updates.values() {
        value.collect_symbolic_variables(&mut used);
    }
    assert!(
        used.iter()
            .all(|id| input.i.contains(id) || output.o.contains(id)),
        "{label} missing output"
    );
    let defs = output
        .definitions
        .iter()
        .filter_map(|d| {
            if let Def::DefineConst(s, v) = d {
                Some((*s, v))
            } else {
                None
            }
        })
        .collect::<HashMap<_, _>>();
    for (id, term) in &output.p {
        assert_eq!(term, defs[id], "{label} definition of {id}");
    }
    check_prefix(&output.global, &input.global, &output.definitions, label);
    assert!(
        output
            .definitions
            .iter()
            .filter_map(|d| match d {
                Def::Assert(e) => Some(e),
                _ => None,
            })
            .eq(output.guards.iter()),
        "{label} guard order"
    );
}

fn smt_prefix(g: &GlobalRelation) -> impl Iterator<Item = &Def> {
    fresh_domains::sat_prefix(g.checkpoint())
        .into_iter()
        .rev()
        .filter_map(|event| match event {
            Event::Smt(def, ..) => Some(def),
            _ => None,
        })
}

// The same guards and local delta can hide a different inherited definition.
// Compare the entire typed prefix, allowing only this step's own extension.
fn check_prefix(actual: &GlobalRelation, base: &GlobalRelation, delta: &[Def], label: &str) {
    let mut actual = smt_prefix(actual);
    for (i, expected) in smt_prefix(base).chain(delta).enumerate() {
        let got = actual.next();
        assert!(
            got.is_some_and(|d| same_def(d, expected)),
            "{label} SMT prefix at {i}: expected {expected:?}, got {got:?}"
        );
    }
    assert!(
        actual.next().is_none(),
        "{label} extra SMT definition or guard"
    );
}

fn same_version(a: &GlobalRelation, b: &GlobalRelation, label: &str) {
    same_global(a, b, label);
    check_prefix(a, b, &[], label);
}

fn same_input(a: &InputRelation, b: &InputRelation, label: &str) {
    same_version(&a.global, &b.global, label);
    assert_eq!(a.i, b.i, "{label} input symbols");
    assert_eq!(a.mapping, b.mapping, "{label} input scope");
    assert!(a.operands.keys().eq(b.operands.keys()), "{label} operands");
    if let (Some(x), Some(y)) = (a.bindings(), b.bindings()) {
        for i in 0..=10 {
            same_register(x.binding(i), y.binding(i), label);
        }
        assert!(
            x.stack_writes()
                .map(stack_write)
                .eq(y.stack_writes().map(stack_write)),
            "{label} stack bindings"
        );
    } else {
        assert!(
            a.bindings().is_none() && b.bindings().is_none(),
            "{label} missing provenance"
        );
    }
    for &key in a.operands.keys() {
        assert_eq!(
            a.operand_value(key),
            b.operand_value(key),
            "{label} {key:?}"
        );
    }
}

fn same_output(a: &OutputRelation, b: &OutputRelation, label: &str) {
    same_version(&a.global, &b.global, label);
    same_local_output(a, b, label);
}

// Compare the entire ordered prefix, including repeated visits to W.
fn same_history(
    program: &LocalProgram,
    path: &[usize],
    mut a: Option<&MigrationStep>,
    mut b: Option<&MigrationStep>,
    label: &str,
) {
    for (i, pair) in path.windows(2).enumerate().rev() {
        let edge = direction(pair[0], pair[1]);
        let label = format!(
            "{label} step {} slot {} {:?}",
            i + 1,
            edge.source / 8,
            edge.arm
        );
        let (Some(x), Some(y)) = (a, b) else {
            panic!("{label} missing migration")
        };
        native::check_migration(program, x, edge, &label);
        native::check_migration(program, y, edge, &label);
        assert_eq!(x.factor, y.factor, "{label} migration choice");
        same_input(&x.input, &y.input, &label);
        same_output(&x.output, &y.output, &label);
        (a, b) = (x.previous.as_deref(), y.previous.as_deref());
    }
    assert!(a.is_none() && b.is_none(), "{label} extra migration");
}

fn check_forest(f: &Forest, stop: Option<u64>) {
    let entry = f.entry.as_ref().unwrap();
    prove(entry, &[], None, state(entry, &[], None));
    let mut expected = BTreeMap::<Vec<usize>, BTreeSet<Option<bool>>>::new();
    for exit in exits() {
        for k in 1..=exit.len() {
            if stop.is_some() && exit[1] == 4 && k > 2 {
                break;
            }
            let path = &exit[..k];
            expected
                .entry(path.to_vec())
                .or_default()
                .insert(path.contains(&21).then(|| exit.contains(&28)));
        }
    }
    assert_eq!(f.first_arrivals, BTreeSet::from([0]), "#69 first arrival");
    assert_eq!(f.arrivals[0].source, pc(0));
    let mut paths: Vec<Vec<usize>> = Vec::new();
    let mut seen = BTreeSet::new();
    assert_eq!(
        f.arrivals.len(),
        expected.len(),
        "#69 arrivals, pending {:?}",
        f.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
    );
    for (id, a) in f.arrivals.iter().enumerate() {
        let mut path = a
            .predecessor
            .map(|prev| paths[prev].clone())
            .unwrap_or_default();
        path.push((a.source / 8) as usize);
        assert_eq!(pc(*path.last().unwrap()), a.source);
        let mut cases = expected
            .remove(&path)
            .unwrap_or_else(|| panic!("#69 extra arrival {path:?}"));
        let prior = &path[..path.len() - 1];
        assert_eq!(a.cases.len(), 1, "#69 {path:?}");
        let case = &a.cases[0];
        let g = &case.input.global;
        let before = prior.contains(&21).then(|| path.contains(&28));
        let label = format!("#69 {path:?}");
        for &operand in case.input.operands.keys() {
            if let InputOperand::Frame(slot) = operand
                && let Some(index) = slot.index
            {
                assert_eq!(
                    case.input.operand_value(operand),
                    Some(&vector(g, "xdp_regs")[index]),
                    "{label} successor R{index}"
                );
            }
        }
        assert_eq!(entry.original, g.original, "{label} replaced original");
        if let Some(prev) = case.predecessor {
            let previous = &f.instances[prev];
            assert_eq!(a.predecessor, Some(previous.arrival));
            let m = case.migrations.as_deref().unwrap();
            same_history(
                &f.program,
                prior,
                m.previous.as_deref(),
                previous.migrations.as_deref(),
                &label,
            );
            assert_eq!(
                m.edge,
                direction(*prior.last().unwrap(), path[path.len() - 1])
            );
            same_version(&m.input.global, &previous.output.global, &label);
            same_version(g, &m.output.global, &label);
            check_binding(&m.input, &m.output, &label);
            let reads: &[usize] = match m.edge.source / 8 {
                3 => &[7],
                9 => &[8],
                17 | 20 => &[7, 9],
                27 => &[0],
                _ => &[],
            };
            let mut bound = BTreeSet::new();
            for &operand in m.input.operands.keys() {
                if let Some(slot) = operand.slot()
                    && let Some(i) = slot.index
                {
                    bound.insert(i);
                    assert_eq!(
                        m.input.operand_value(operand),
                        Some(&vector(&previous.output.global, "xdp_regs")[i]),
                        "{label} migration R{i}"
                    );
                }
            }
            assert_eq!(
                bound,
                reads.iter().copied().collect(),
                "{label} migration reads"
            );
        } else {
            assert_eq!(path, [0]);
            same_version(entry, g, &label);
            assert!(case.migrations.is_none());
        }
        prove(g, &path, before, state(g, prior, before));
        for &i in &case.results {
            assert!(seen.insert(i));
            let node = &f.instances[i];
            assert_eq!(
                (node.arrival, node.arrival_case, node.source),
                (id, 0, a.source)
            );
            same_input(&node.input, &case.input, &label);
            same_history(
                &f.program,
                &path,
                node.migrations.as_deref(),
                case.migrations.as_deref(),
                &label,
            );
            assert!(node.fault.is_none(), "{label} {:?}", node.fault);
            assert_eq!(node.terminated, a.source == pc(36), "{label}");
            assert_eq!(
                node.predecessor.as_ref().map(|p| p.predecessor),
                case.predecessor
            );
            if let Some(p) = &node.predecessor {
                assert!(f.instances[p.predecessor].successors.contains(&i));
                let step = case.migrations.as_ref().unwrap();
                assert_eq!(p.edge, step.edge);
                let incoming = format!("{label} Incoming at slot {}", p.edge.source / 8);
                same_input(&p.input, &step.input, &format!("{incoming} input"));
                same_output(&p.output, &step.output, &format!("{incoming} output"));
            }
            let actual = node
                .observations
                .iter()
                .map(|o| (o.pc, o.ordinal, o.event.kind))
                .collect::<Vec<_>>();
            assert_eq!(
                actual,
                sites(&path)
                    .into_iter()
                    .map(|(s, j, k)| (pc(s), j, k))
                    .collect::<Vec<_>>(),
                "{label}"
            );
            let outcome = if a.source == pc(21) {
                match node.output.global.state["xdp_last_map_hit"].as_ref() {
                    Value::Bool(hit) => Some(*hit),
                    v => panic!("{label} invalid hit {v:?}"),
                }
            } else {
                before
            };
            assert!(cases.remove(&outcome), "{label} extra case {outcome:?}");
            if a.source == pc(21) {
                // Require the local helper alternative, the concrete occurrence
                // and the independently checked global predicate to agree.
                let local = f.program.sources[&a.source].project(&node.factors).unwrap();
                let helper = local.p.last().unwrap();
                assert_eq!(helper.choice.pc, pc(26), "{label} helper");
                assert_eq!(
                    helper.native.candidates[2].hit, outcome,
                    "{label} local lookup branch"
                );
                assert_eq!(
                    node.observations[3].event.fields["hit"],
                    bv(u64::from(outcome.unwrap()), 8),
                    "{label} lookup event"
                );
            }
            check_binding(&case.input, &node.output, &label);
            let out = &node.output.global;
            assert_eq!(
                entry.original, out.original,
                "{label} lost original outputs"
            );
            assert_eq!(
                node.successors.iter().copied().collect::<BTreeSet<_>>(),
                f.instances
                    .iter()
                    .enumerate()
                    .filter_map(|(next, n)| n
                        .predecessor
                        .as_ref()
                        .is_some_and(|p| p.predecessor == i)
                        .then_some(next))
                    .collect(),
                "{label} successors"
            );
            assert_eq!(
                a.successors,
                f.arrivals
                    .iter()
                    .enumerate()
                    .filter_map(|(j, b)| (b.predecessor == Some(id)).then_some(j))
                    .collect(),
                "{label} arrival successors"
            );
            let mut checks = state(out, &path, outcome);
            if a.source == pc(18) {
                let write = &node.accesses[0];
                assert_eq!(write.instruction, pc(18));
                checks.push((
                    "old i".into(),
                    eq(
                        expr(write.data.as_ref().unwrap()),
                        u(rounds(&path) as u64 - 1, 8),
                    ),
                ));
            }
            if a.source == pc(36) {
                checks.push((
                    "return".into(),
                    eq(
                        expr(&node.observations[0].event.fields["action"]),
                        result(out, &path),
                    ),
                ));
            }
            prove(out, &path, outcome, checks);
            for o in &node.observations {
                let site = format!("{label} slot {}.{} {}", o.pc / 8, o.ordinal, o.event.kind);
                check_binding(&case.input, &o.relation, &site);
                let at = &o.relation.global;
                let hit = if o.event.kind == "map_lookup" {
                    outcome
                } else {
                    before
                };
                assert_eq!(
                    entry.original, at.original,
                    "{label} replaced observation inputs"
                );
                let mut facts = vec![];
                if o.pc == pc(8) {
                    // A commits this write even when slot 9 cannot run.
                    facts.push((
                        "packet write offset".into(),
                        eq(expr(&o.event.fields["offset"]), u(4, 64)),
                    ));
                    facts.push((
                        "packet write value".into(),
                        eq(expr(&o.event.fields["value"]), u(0x33, 8)),
                    ));
                }
                prove(at, &path, hit, facts);
                if o.event.kind == "helper_call" {
                    let [projection] = f.helper_key_projections(o.reference).unwrap() else {
                        panic!("{label} missing or ambiguous helper read")
                    };
                    check_binding(
                        &case.input,
                        &projection.relation,
                        &format!("{site} key read"),
                    );
                    let read = &projection.relation.global;
                    assert_eq!(
                        entry.original, read.original,
                        "{label} replaced helper inputs"
                    );
                    // This projection owns a separate checkpoint between the
                    // request and lookup. It must admit both lookup outcomes.
                    prove(
                        read,
                        &path,
                        None,
                        vec![
                            ("helper map".into(), eq(expr(&projection.map_id), u(1, 64))),
                            (
                                "helper key".into(),
                                eq(expr(&projection.read.value), key(read, &path)),
                            ),
                        ],
                    );
                }
            }
        }
        assert!(cases.is_empty(), "{label} missing {cases:?}");
        paths.push(path);
    }
    assert!(expected.is_empty());
    assert_eq!(seen.len(), f.instances.len());
    assert_eq!(f.pending.len(), usize::from(stop.is_some()));
    if let Some(location) = stop {
        let pending = &f.pending[0];
        assert!(
            pending.location == location && pending.detail.contains("step budget exhausted"),
            "#69 expected step budget exhausted at slot 9 (file offset {location}), got {:?} at file offset {}",
            pending.detail,
            pending.location
        );
        assert_eq!(pending.edge, None, "#69 selected B before executing slot 9");
        let a = pending.arrival.unwrap();
        assert_eq!(paths[a], [0, 4]);
        let node = &f.instances[pending.instance.unwrap()];
        assert_eq!((node.arrival, node.source), (a, pc(4)));
        assert!(!node.terminated && node.successors.is_empty());
        same_history(
            &f.program,
            &[0, 4],
            pending.migrations.as_deref(),
            node.migrations.as_deref(),
            "#69 pending",
        );
        let migration = pending.migrations.as_ref().unwrap();
        assert_eq!(migration.edge, direction(0, 4));
        assert!(migration.previous.is_none());
        let g = &pending.condition.global;
        same_version(g, &node.output.global, "#69 after A");
        prove(g, &[0, 4], None, state(g, &[0, 4], None));
    }
}

#[test]
fn stage3_symbolic_histories() {
    use object::{Object, ObjectSection};
    let bytes = elf();
    let object = object::File::parse(bytes.as_slice()).unwrap();
    // Pending locations are file offsets. Slot 9 starts 72 bytes into xdp.
    let start = object
        .section_by_name("xdp")
        .unwrap()
        .file_range()
        .unwrap()
        .0;
    let (image, binding, mut limits) = load_fixture(&bytes);
    let graph = hand_graph(&image);
    let full = analyze_linked(&graph, &image, &binding, &limits, None).unwrap();
    check_forest(&full, None);
    limits.max_steps = 9;
    let partial = analyze_linked(&graph, &image, &binding, &limits, None).unwrap();
    check_forest(&partial, Some(start + 9 * 8));
}
