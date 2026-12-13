//! Hand calculation for a prefix, shared by the symbolic and public checks.
//! No graph, instruction decoder, evaluator or query supplies these answers.
use super::api::whole_model::ebpf::{OffsetTerm, PointerOrigin, Register, StackWrite};
use super::api::whole_model::inference::{
    Arm, Edge, Expression as E, GlobalRelation, InputRelation, OutputRelation,
};
use super::pc;
use isla_lib::{
    bitvector::b129::B129,
    ir::Val,
    primop_util::smt_value,
    smt::{SmtResult, smtlib::bits64},
    source_loc::SourceLoc,
};
pub type Scalar = Val<B129>;

pub fn expr(v: &Scalar) -> E {
    match v {
        Val::MixedBits(parts) => parts
            .iter()
            .map(|p| expr(&Val::from(p)))
            .reduce(|hi, lo| E::Concat(hi.into(), lo.into()))
            .unwrap(),
        _ => smt_value(v, SourceLoc::unknown()).unwrap(),
    }
}
pub fn u(value: u64, width: u32) -> E {
    bits64(value, width)
}
pub fn eq(a: E, b: E) -> E {
    E::Eq(a.into(), b.into())
}
pub fn neg(a: E) -> E {
    E::Not(a.into())
}
pub fn plus(a: E, b: E) -> E {
    E::Bvadd(a.into(), b.into())
}
pub fn mask(a: E, b: u64) -> E {
    E::Bvand(a.into(), u(b, 8).into())
}
pub fn all(items: impl IntoIterator<Item = E>) -> E {
    // Keep the solver term shallow even on the longest loop history.
    let mut terms = items.into_iter().collect::<Vec<_>>();
    while terms.len() > 1 {
        let mut iter = terms.into_iter();
        terms = Vec::new();
        while let Some(a) = iter.next() {
            terms.push(match iter.next() {
                Some(b) => E::And(a.into(), b.into()),
                None => a,
            });
        }
    }
    terms.pop().unwrap_or(E::Bool(true))
}
pub fn input(g: &GlobalRelation, k: &str) -> E {
    expr(&g.original[k])
}
pub fn x(g: &GlobalRelation, i: usize) -> E {
    input(g, &format!("packet_{i}"))
}
pub fn capacity(g: &GlobalRelation) -> E {
    E::Bvule(input(g, "packet_length").into(), u(32, 64).into())
}
pub fn exits() -> Vec<Vec<usize>> {
    let mut paths = vec![vec![0, 35, 36]];
    for branch in [13, 10] {
        for count in 0..=3 {
            for hit in [false, true] {
                let mut path = vec![0, 4, branch, 15];
                path.extend(std::iter::repeat_n(18, count));
                path.push(21);
                if hit {
                    path.push(28);
                }
                path.extend([31, 36]);
                paths.push(path);
            }
        }
    }
    paths
}
pub fn rounds(path: &[usize]) -> usize {
    path.iter().filter(|&&s| s == 18).count()
}
pub fn key(g: &GlobalRelation, path: &[usize]) -> E {
    let c = if path.contains(&10) { u(7, 8) } else { x(g, 2) };
    let d = match rounds(path) {
        0 => x(g, 3),
        j => u(j as u64 - 1, 8),
    };
    [d, c, x(g, 1), x(g, 0)]
        .into_iter()
        .reduce(|hi, lo| E::Concat(hi.into(), lo.into()))
        .unwrap()
}
pub fn result(g: &GlobalRelation, path: &[usize]) -> E {
    if path.contains(&35) {
        return u(2, 64);
    }
    let z = x(g, 8 + usize::from(path.contains(&10)));
    plus(u(2, 64), E::ZeroExtend(56, mask(z, 1).into()))
}
pub fn membership(g: &GlobalRelation, path: &[usize]) -> E {
    all([
        eq(input(g, "map_present_0"), u(1, 1)),
        eq(input(g, "map_key_0"), key(g, path)),
    ])
}
pub fn condition(g: &GlobalRelation, path: &[usize], outcome: Option<bool>) -> E {
    let mut terms = vec![capacity(g)];
    let short = E::Bvult(input(g, "packet_length").into(), u(16, 64).into());
    if path.contains(&35) {
        terms.push(short);
    } else if path.contains(&4) {
        terms.push(neg(short));
    }
    if path.contains(&10) || path.contains(&13) {
        terms.push(eq(mask(x(g, 1), 1), u(path.contains(&10) as u64, 8)));
    }
    let n = mask(x(g, 0), 3);
    let j = u(rounds(path) as u64, 8);
    if path.contains(&21) {
        terms.push(eq(n, j));
    } else if path.contains(&18) {
        terms.push(E::Bvule(j.into(), n.into()));
    }
    if let Some(hit) = outcome {
        let member = membership(g, path);
        terms.push(if hit { member } else { neg(member) });
    }
    all(terms)
}
pub fn direction(from: usize, to: usize) -> Edge {
    use Arm::*;
    let (site, arm) = match (from, to) {
        (0, 35) => (3, Taken),
        (0, 4) => (3, Fallthrough),
        (4, 13) => (9, Taken),
        (4, 10) => (9, Fallthrough),
        (10, 15) => (12, Jump),
        (13, 15) => (13, Sequential),
        (15, 21) => (17, Taken),
        (15, 18) => (17, Fallthrough),
        (18, 18) => (20, Taken),
        (18, 21) => (20, Fallthrough),
        (21, 31) => (27, Taken),
        (21, 28) => (27, Fallthrough),
        (28, 31) => (28, Sequential),
        (31, 36) => (34, Jump),
        (35, 36) => (35, Sequential),
        _ => panic!("unexpected T01 direction {from} -> {to}"),
    };
    Edge {
        source: pc(site),
        target: Some(pc(to)),
        arm,
    }
}
pub type Site = (usize, usize, &'static str);
pub fn sites(path: &[usize]) -> Vec<Site> {
    match *path.last().unwrap() {
        0 => vec![(0, 0, "context_read"), (1, 0, "context_read")],
        4 => vec![
            (4, 0, "packet_read"),
            (5, 0, "packet_read"),
            (8, 0, "packet_write"),
        ],
        15 if path.contains(&10) => vec![(15, 0, "packet_write")],
        18 => vec![(18, 0, "packet_write")],
        21 => vec![
            (22, 0, "packet_read"),
            (26, 0, "helper_call"),
            (26, 1, "packet_read"),
            (26, 2, "map_lookup"),
        ],
        28 => vec![(28, 0, "map_read"), (30, 0, "map_write")],
        36 => vec![(36, 0, "finish")],
        _ => vec![],
    }
}

// Compare scalar expressions in their common scope. Vectors may contain
// a mixture of concrete and symbolic lanes.
pub fn same_value(g: &GlobalRelation, a: &Scalar, b: &Scalar, label: &str) {
    if a == b {
        return;
    }
    if let (Val::Vector(x), Val::Vector(y)) = (a, b) {
        assert_eq!(x.len(), y.len(), "{label} vector length");
        for (left, right) in x.iter().zip(y) {
            same_value(g, left, right, label);
        }
    } else {
        assert_eq!(
            g.check(&neg(eq(expr(a), expr(b)))),
            Ok(SmtResult::Unsat),
            "{label} different values {a:?} and {b:?}"
        );
    }
}

pub fn same_scope(a: &GlobalRelation, b: &GlobalRelation, label: &str) {
    if std::ptr::eq(a, b) {
        return;
    }
    assert_eq!(a.original, b.original, "{label} original inputs");
    // Only names referenced across the boundary need a common scope.
    // Dead native temporaries need not have been retained on both sides.
    for (from, to) in [(a, b), (b, a)] {
        let mut live = Default::default();
        for value in from.original.values() {
            value.collect_symbolic_variables(&mut live);
        }
        let condition = all(from.constraints().cloned());
        live.extend(condition.variables());
        for id in live {
            assert_eq!(from.symbols[&id], to.symbols[&id], "{label} scope {id}");
        }
        assert_eq!(
            to.check(&neg(condition)),
            Ok(SmtResult::Unsat),
            "{label} path conditions"
        );
    }
}

pub fn same_global(a: &GlobalRelation, b: &GlobalRelation, label: &str) {
    if std::ptr::eq(a, b) {
        return;
    }
    same_scope(a, b, label);
    assert!(a.state.keys().eq(b.state.keys()), "{label} state entities");
    for (from, to) in [(a, b), (b, a)] {
        for (name, value) in &from.state {
            for id in value.symbolic_variables() {
                assert_eq!(
                    from.symbols[&id], to.symbols[&id],
                    "{label} state scope {id}"
                );
            }
            same_value(to, value, &to.state[name], label);
        }
    }
    for i in 0..=10 {
        same_register(a.register_binding(i), b.register_binding(i), label);
    }
    // The only T01 spill is a one-byte scalar store at stack[-1].
    assert!(
        a.stack_writes()
            .map(stack_write)
            .eq(b.stack_writes().map(stack_write)),
        "{label} stack versions"
    );
}

pub fn stack_write(w: &StackWrite) -> (u64, &Scalar, u8, &Scalar) {
    assert!(w.binding.is_none(), "unexpected T01 spill binding");
    (w.instruction, &w.offset, w.width, &w.data)
}

// The numeric register value alone cannot distinguish stack, packet and
// lookup authority. T01 uses no read-only relocation.
pub fn same_register(a: Option<&Register>, b: Option<&Register>, label: &str) {
    use PointerOrigin::*;
    use Register::{Map, Pointer};
    match (a, b) {
        (None, None) => (),
        (Some(Register::Scalar(x)), Some(Register::Scalar(y))) => {
            assert_eq!(x, y, "{label} scalar")
        }
        (Some(Map(x)), Some(Map(y))) => assert_eq!(x, y, "{label} map"),
        (Some(Pointer(x)), Some(Pointer(y))) => {
            assert_eq!(
                (x.object, x.constant, x.packet_end),
                (y.object, y.constant, y.packet_end),
                "{label} object"
            );
            fn term(t: &OffsetTerm) -> (u64, usize, bool, &Scalar) {
                (t.instruction, t.register, t.subtract, &t.operand)
            }
            assert!(
                x.terms.iter().map(term).eq(y.terms.iter().map(term)),
                "{label} offsets"
            );
            match (x.origin.as_ref(), y.origin.as_ref()) {
                (EntryRegister(i), EntryRegister(j)) => assert_eq!(i, j, "{label} entry"),
                (
                    ContextField {
                        instruction: i,
                        offset: x,
                    },
                    ContextField {
                        instruction: j,
                        offset: y,
                    },
                ) => assert_eq!((i, x), (j, y), "{label} context"),
                (
                    Lookup {
                        instruction: i,
                        key: k,
                        result: x,
                    },
                    Lookup {
                        instruction: j,
                        key: l,
                        result: y,
                    },
                ) => assert_eq!((i, k, x), (j, l, y), "{label} lookup"),
                _ => panic!("{label} pointer origin {a:?} vs {b:?}"),
            }
        }
        _ => panic!("{label} register binding {a:?} vs {b:?}"),
    }
}

// Every published name must resolve in this occurrence's own global
// relation. In particular, a matching native ID cannot excuse a foreign scope.
pub fn check_output(input: &InputRelation, output: &OutputRelation, label: &str) {
    let g = &output.global;
    assert_eq!(input.global.original, g.original, "{label} original inputs");
    for (id, symbol) in &input.mapping {
        if let Some(next) = output.mapping.get(id) {
            assert_eq!(next, symbol, "{label} rebound {id}");
        }
    }
    // Applying the advertised updates to the entry must reconstruct the
    // exit. An explicit identity update and inheritance are interchangeable.
    for (name, before) in &input.global.state {
        let after = output.updates.get(name).unwrap_or(before);
        same_value(g, after, &g.state[name], label);
    }
    for (name, value) in &output.updates {
        same_value(g, value, &g.state[name], label);
        for id in value.symbolic_variables() {
            assert!(
                output.mapping.contains_key(&id),
                "{label} missing mapping {id}"
            );
            if input.i.contains(&id) || output.o.contains(&id) {
                continue;
            }
            // A vector update may carry unrelated lanes across the step. A
            // name outside the local relation can only survive in place.
            // In particular a matching name elsewhere in the old vector
            // does not justify copying it to a different register.
            let prior = &input.global.state[name];
            assert_eq!(
                input.global.symbols.get(&id),
                output.mapping.get(&id),
                "{label} rebound inherited {name} {id}"
            );
            match (prior.as_ref(), value.as_ref()) {
                (Val::Vector(before), Val::Vector(after)) => {
                    for (lane, actual) in after.iter().enumerate() {
                        if actual.symbolic_variables().contains(&id) {
                            assert_eq!(
                                before.get(lane),
                                Some(actual),
                                "{label} missing output {name}[{lane}] {id}"
                            );
                        }
                    }
                }
                _ => assert_eq!(prior, value, "{label} missing output {name} {id}"),
            }
        }
    }
    for name in g.state.keys() {
        assert!(
            input.global.state.contains_key(name) || output.updates.contains_key(name),
            "{label} unaccounted entity {name}"
        );
    }

    for (id, symbol) in &output.mapping {
        assert_eq!(symbol.native, *id, "{label} native identity");
        assert_eq!(g.symbols.get(id), Some(symbol), "{label} output scope {id}");
    }
    for value in g.original.values() {
        for id in value.symbolic_variables() {
            assert_eq!(
                g.symbols[&id], input.global.symbols[&id],
                "{label} original scope {id}"
            );
        }
    }
    assert_eq!(
        output.o,
        output.p.keys().copied().collect(),
        "{label} outputs"
    );
    for expression in output.p.values().chain(output.guards.iter()) {
        for id in expression.variables() {
            assert!(
                output.mapping.contains_key(&id),
                "{label} unbound expression {id}"
            );
        }
    }
    for id in &output.o {
        assert!(
            output.mapping.contains_key(id),
            "{label} unbound output {id}"
        );
    }
}
