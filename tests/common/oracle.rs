//! Hand calculation for a prefix, shared by the symbolic and public checks.
//! No graph, instruction decoder, evaluator or query supplies these answers.
use super::api::whole_model::ebpf::{OffsetTerm, PointerOrigin, Register, StackWrite};
use super::api::whole_model::inference::{
    Arm, Edge, Expression as E, GlobalRelation, OutputRelation,
};
use super::pc;
use isla_lib::{
    bitvector::b129::B129, ir::Val, primop_util::smt_value, smt::smtlib::bits64,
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
    items
        .into_iter()
        .fold(E::Bool(true), |a, b| E::And(a.into(), b.into()))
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

// A version can be copied. Compare the scoped names as well as the values
// that use them, since sibling checkpoints may reuse native symbol numbers.
pub fn same_scope(a: &GlobalRelation, b: &GlobalRelation, label: &str) {
    assert_eq!(a.original, b.original, "{label} original inputs");
    assert_eq!(a.symbols, b.symbols, "{label} scoped definitions");
    assert!(
        a.constraints().eq(b.constraints()),
        "{label} path constraints"
    );
}

pub fn same_global(a: &GlobalRelation, b: &GlobalRelation, label: &str) {
    same_scope(a, b, label);
    assert_eq!(a.state, b.state, "{label} state");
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

// Isla's Def and Ty have no PartialEq. Compare the typed SMT prefix, including
// guards, without relying on the trace's allocation or debug representation.
pub fn same_def(a: &isla_lib::smt::smtlib::Def, b: &isla_lib::smt::smtlib::Def) -> bool {
    use isla_lib::smt::smtlib::{Def::*, Ty};
    fn same_ty(a: &Ty, b: &Ty) -> bool {
        match (a, b) {
            (Ty::Bool, Ty::Bool) | (Ty::RoundingMode, Ty::RoundingMode) => true,
            (Ty::BitVec(a), Ty::BitVec(b)) => a == b,
            (Ty::Enum(a), Ty::Enum(b)) => a == b,
            (Ty::Float(a, b), Ty::Float(c, d)) => (a, b) == (c, d),
            (Ty::Array(a, b), Ty::Array(c, d)) => same_ty(a, c) && same_ty(b, d),
            _ => false,
        }
    }
    match (a, b) {
        (DeclareConst(i, t), DeclareConst(j, u)) => i == j && same_ty(t, u),
        (DeclareFun(i, args, t), DeclareFun(j, params, u)) => {
            i == j
                && same_ty(t, u)
                && args.len() == params.len()
                && args.iter().zip(params).all(|(a, b)| same_ty(a, b))
        }
        (DefineConst(i, e), DefineConst(j, f)) => i == j && e == f,
        (DefineEnum(i, n), DefineEnum(j, m)) => (i, n) == (j, m),
        (Assert(e), Assert(f)) => e == f,
        _ => false,
    }
}

// The local relation and its global checkpoint must bind the same symbols.
// Comparing only the global states would miss changes to a copied projection.
pub fn same_local_output(a: &OutputRelation, b: &OutputRelation, label: &str) {
    assert_eq!(
        a.mapping.len(),
        a.global.symbols.len(),
        "{label} output symbol count"
    );
    for (id, symbol) in &a.global.symbols {
        assert_eq!(
            a.mapping.get(id),
            Some(symbol),
            "{label} local/global output scope {id}"
        );
    }
    assert_eq!(a.mapping, b.mapping, "{label} output scope");
    assert_eq!(a.o, b.o, "{label} outputs");
    assert_eq!(a.p, b.p, "{label} expressions");
    assert_eq!(a.guards, b.guards, "{label} guards");
    assert_eq!(a.updates, b.updates, "{label} updates");
    assert_eq!(
        a.definitions.len(),
        b.definitions.len(),
        "{label} definition count"
    );
    assert!(
        a.definitions
            .iter()
            .zip(&b.definitions)
            .all(|(a, b)| same_def(a, b)),
        "{label} definitions"
    );
}
