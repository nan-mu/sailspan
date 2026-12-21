//! #69. Replay definitions on a blank solver. All path assertions, including
//! the entry contract, are propositions to compare, never hypotheses.
use super::{oracle::*, *};
use Expression as E;
use isla_lib::{
    bitvector::b129::B129,
    smt::{
        self, Event, Model, Solver, Sym,
        smtlib::{Def, Ty},
    },
    source_loc::SourceLoc,
};
use std::collections::HashSet;

fn prove(g: &GlobalRelation, path: &[usize], outcome: Option<bool>, checks: Vec<(String, E)>) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    let mut assertions = Vec::new();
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
    for def in smt_prefix(g) {
        match def {
            Def::DeclareConst(id, Ty::BitVec(width)) => {
                assert!(widths.insert(*id, *width).is_none());
                solver.add(def.clone());
            }
            Def::Assert(term) => {
                assertions.push(term.clone());
                // Isla can restrict private constructor tags. A satisfiable
                // conjunction over raw, non-input declarations alone cannot
                // narrow the original inputs. Derived names are not raw.
                let mut conjuncts = vec![term];
                while let Some(part) = conjuncts.pop() {
                    if let E::And(left, right) = part {
                        conjuncts.push(left);
                        conjuncts.push(right);
                    } else if part
                        .variables()
                        .iter()
                        .all(|id| widths.contains_key(id) && !external.contains(id))
                    {
                        solver.assert(part.clone());
                    }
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
    reject(
        &mut solver,
        neg(eq(expected.clone(), all(g.constraints().cloned()))),
        "public domain",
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
    check_input(input, label);
    check_output(input, output, label);
    check_prefix(&output.global, &input.global, Some(output), label);
}

fn check_input(input: &InputRelation, label: &str) {
    for (id, symbol) in &input.mapping {
        assert_eq!(
            *symbol, input.global.symbols[id],
            "{label} input mapping {id}"
        );
    }
    assert!(
        input.i.iter().all(|id| input.mapping.contains_key(id)),
        "{label} unmapped input"
    );
    for &key in input.operands.keys() {
        if let Some(value) = input.operand_value(key) {
            for id in value.symbolic_variables() {
                assert!(input.i.contains(&id), "{label} unbound operand {key:?}");
            }
        }
    }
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

// Replay each side with its own derived names. Only declarations from the
// same scope denote a common free input. Do not assume either side's guards
// until their conjunctions have been shown equivalent.
fn renamed(term: &E, names: &HashMap<Sym, Sym>) -> E {
    term.map_var(&mut |id| names.get(id).copied().map(E::Var).ok_or(*id))
        .expect("unbound native expression")
}

fn check_prefix(
    actual: &GlobalRelation,
    base: &GlobalRelation,
    delta: Option<&OutputRelation>,
    label: &str,
) {
    let loc = SourceLoc::unknown();
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    let mut free = HashMap::new();
    let mut enums = HashMap::new();
    let mut replay = |defs: Vec<&Def>, scope: &GlobalRelation| {
        let mut names = HashMap::new();
        let mut guards = vec![];
        for def in defs {
            let (id, value) = match def {
                Def::DeclareConst(id, ty) => {
                    let symbol = scope.symbols[id];
                    let value = *free
                        .entry(symbol)
                        .or_insert_with(|| solver.declare_const(ty.clone(), loc));
                    (*id, value)
                }
                Def::DefineConst(id, term) => {
                    (*id, solver.define_const(renamed(term, &names), loc))
                }
                Def::Assert(term) => {
                    guards.push(renamed(term, &names));
                    continue;
                }
                Def::DefineEnum(name, size) => {
                    if let Some(n) = enums.insert(*name, *size) {
                        assert_eq!(n, *size, "{label} enum size");
                    } else {
                        solver.add(def.clone());
                    }
                    continue;
                }
                other => panic!("{label} unexpected T01 declaration {other:?}"),
            };
            assert!(names.insert(id, value).is_none(), "{label} redefined {id}");
        }
        (names, all(guards))
    };
    let (left, actual_domain) = replay(smt_prefix(actual).collect(), actual);
    let (right, composed) = replay(
        smt_prefix(base)
            .chain(delta.into_iter().flat_map(|o| &o.definitions))
            .collect(),
        delta.map_or(base, |o| &o.global),
    );
    let mut domains = vec![eq(actual_domain.clone(), composed)];
    let mut values = vec![];
    if let Some(output) = delta {
        let public = all(base.constraints().chain(&output.guards).cloned());
        domains.push(eq(actual_domain.clone(), renamed(&public, &right)));
        for (&id, expression) in &output.p {
            assert!(
                !expression.variables().contains(&id),
                "{label} recursive output {id}"
            );
            values.push(eq(E::Var(left[&id]), renamed(expression, &right)));
        }
    }
    assert_eq!(
        solver.check_sat_with(&neg(all(domains)), loc),
        SmtResult::Unsat,
        "{label} inherited definitions or guard changed the domain"
    );
    solver.assert(actual_domain);
    assert_eq!(
        solver.check_sat(loc),
        SmtResult::Sat,
        "{label} empty domain"
    );
    let mut live = Default::default();
    for value in actual.state.values() {
        value.collect_symbolic_variables(&mut live);
    }
    if let Some(output) = delta {
        live.extend(&output.o);
    }
    for id in live {
        values.push(eq(E::Var(left[&id]), E::Var(right[&id])));
    }
    assert_eq!(
        solver.check_sat_with(&neg(all(values)), loc),
        SmtResult::Unsat,
        "{label} inherited state or local expression changed"
    );
}

fn same_version(a: &GlobalRelation, b: &GlobalRelation, label: &str) {
    same_global(a, b, label);
    if !std::ptr::eq(a, b) {
        check_prefix(a, b, None, label);
    }
}

fn same_input(a: &InputRelation, b: &InputRelation, label: &str) {
    same_version(&a.global, &b.global, label);
    check_input(a, label);
    check_input(b, label);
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
        match (a.operand_value(key), b.operand_value(key)) {
            (Some(x), Some(y)) => same_value(&a.global, x, y, label),
            (None, None) => (),
            _ => panic!("{label} operand {key:?}"),
        }
    }
}

fn same_output(input: &InputRelation, a: &OutputRelation, b: &OutputRelation, label: &str) {
    same_version(&a.global, &b.global, label);
    if !std::ptr::eq(a, b) {
        check_binding(input, a, label);
    }
}

// Compare the entire ordered prefix, including repeated visits to W.
fn same_history(
    slots: &native::Slots,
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
        native::check_migration(slots, x, edge, &label);
        if !std::ptr::eq(x, y) {
            native::check_migration(slots, y, edge, &label);
            same_input(&x.input, &y.input, &label);
            same_output(&x.input, &x.output, &y.output, &label);
        }
        (a, b) = (x.previous.as_deref(), y.previous.as_deref());
    }
    assert!(a.is_none() && b.is_none(), "{label} extra migration");
}

fn check_forest(f: &Forest, stop: Option<u64>) {
    let slots = native::sail_slots();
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
    // Arrival IDs are handles. A predecessor may be stored after its child.
    let paths = (0..f.arrivals.len())
        .map(|id| {
            let mut path = Vec::new();
            let mut cursor = Some(id);
            while let Some(i) = cursor {
                assert!(path.len() < f.arrivals.len(), "#69 cyclic arrival {id}");
                let arrival = &f.arrivals[i];
                assert_eq!(arrival.source % 8, 0);
                path.push((arrival.source / 8) as usize);
                cursor = arrival.predecessor;
            }
            path.reverse();
            path
        })
        .collect::<Vec<_>>();
    assert_eq!(f.first_arrivals.len(), 1, "#69 first arrival");
    assert_eq!(paths[*f.first_arrivals.first().unwrap()], [0]);
    let mut seen = BTreeSet::new();
    assert_eq!(
        f.arrivals.len(),
        expected.len(),
        "#69 arrivals, pending {:?}",
        f.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
    );
    for (id, a) in f.arrivals.iter().enumerate() {
        let path = paths[id].as_slice();
        let mut cases = expected
            .remove(path)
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
                let name = native::vector_name(&slots, slot);
                same_value(
                    g,
                    case.input.operand_value(operand).unwrap(),
                    &vector(g, name)[index],
                    &format!("{label} successor {name}[{index}]"),
                );
            }
        }
        assert_eq!(entry.original, g.original, "{label} replaced original");
        if let Some(prev) = case.predecessor {
            let previous = &f.instances[prev];
            assert_eq!(a.predecessor, Some(previous.arrival));
            let m = case.migrations.as_deref().unwrap();
            same_history(
                &slots,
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
                    assert_eq!(
                        native::vector_name(&slots, slot),
                        "xdp_regs",
                        "{label} migration"
                    );
                    bound.insert(i);
                    same_value(
                        &m.input.global,
                        m.input.operand_value(operand).unwrap(),
                        &vector(&previous.output.global, "xdp_regs")[i],
                        &format!("{label} migration R{i}"),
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
        prove(g, path, before, state(g, prior, before));
        for &i in &case.results {
            assert!(seen.insert(i));
            let node = &f.instances[i];
            assert_eq!(
                (node.arrival, node.arrival_case, node.source),
                (id, 0, a.source)
            );
            same_input(&node.input, &case.input, &label);
            same_history(
                &slots,
                path,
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
                same_output(
                    &p.input,
                    &p.output,
                    &step.output,
                    &format!("{incoming} output"),
                );
            }
            let actual = node
                .observations
                .iter()
                .map(|o| (o.pc, o.ordinal, o.event.kind))
                .collect::<Vec<_>>();
            assert_eq!(
                actual,
                sites(path)
                    .into_iter()
                    .map(|(s, j, k)| (pc(s), j, k))
                    .collect::<Vec<_>>(),
                "{label}"
            );
            let outcome = if a.source == pc(21) {
                let [next] = node.successors.as_slice() else {
                    panic!("{label} expected one lookup continuation")
                };
                match f.instances[*next].source / 8 {
                    28 => Some(true),
                    31 => Some(false),
                    _ => panic!("{label} invalid lookup continuation"),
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
                same_value(
                    &node.output.global,
                    &node.output.global.state["xdp_last_map_hit"],
                    &Value::Bool(outcome.unwrap()),
                    &label,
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
            let mut checks = state(out, path, outcome);
            if a.source == pc(18) {
                let write = &node.accesses[0];
                assert_eq!(write.instruction, pc(18));
                checks.push((
                    "old i".into(),
                    eq(
                        expr(write.data.as_ref().unwrap()),
                        u(rounds(path) as u64 - 1, 8),
                    ),
                ));
            }
            if a.source == pc(36) {
                checks.push((
                    "return".into(),
                    eq(
                        expr(&node.observations[0].event.fields["action"]),
                        result(out, path),
                    ),
                ));
            }
            prove(out, path, outcome, checks);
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
                if o.event.kind == "map_lookup" {
                    facts.push((
                        "lookup hit".into(),
                        eq(expr(&o.event.fields["hit"]), u(u64::from(hit.unwrap()), 8)),
                    ));
                }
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
                prove(at, path, hit, facts);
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
                        path,
                        None,
                        vec![
                            ("helper map".into(), eq(expr(&projection.map_id), u(1, 64))),
                            (
                                "helper key".into(),
                                eq(expr(&projection.read.value), key(read, path)),
                            ),
                        ],
                    );
                }
            }
        }
        assert!(cases.is_empty(), "{label} missing {cases:?}");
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
            &slots,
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
    use crate::whole_model::tree_verification::{InputContract, all_leaf_paths};
    let trees = full.input_trees();
    let index = Inference {
        graph,
        forest: full,
        trees,
        pending: vec![],
        faults: vec![],
    };
    let (cases, paths) = all_leaf_paths(&index, &InputContract::from_limits(&limits), 42).unwrap();
    assert_eq!((cases.len(), paths.len()), (85, 17));
}
