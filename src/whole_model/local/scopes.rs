//! Declaration identity at Isla cuts that retain different slices of a
//! single execution. The registry lives for one application, never a PC.
use super::*;
use isla_lib::smt::{Sym, smtlib::Def};
use std::collections::HashMap;

pub(in crate::whole_model) type Allocations = Vec<(*const Event<B129>, usize)>;
pub(in crate::whole_model) type Choices = Vec<(u32, u32)>;

#[derive(Default)]
pub(in crate::whole_model) struct Scopes {
    by_fork: BTreeMap<(Choices, Vec<*const Event<B129>>), usize>,
}

fn declared(event: &Event<B129>) -> Option<Sym> {
    match event {
        Event::Smt(
            Def::DeclareConst(id, _) | Def::DeclareFun(id, ..) | Def::DefineConst(id, _),
            ..,
        ) => Some(*id),
        _ => None,
    }
}

impl Scopes {
    /// Scan only the raw prefix through the selected marker. Names added
    /// while projecting an address from this marker are private to that cut.
    pub(in crate::whole_model) fn record(
        &mut self,
        input: &Checkpoint<B129>,
        raw: &[&Event<B129>],
        selected: &Checkpoint<B129>,
        output: &mut Allocations,
    ) -> Result<(), String> {
        let mut word = Choices::new();
        let mut by_name = HashMap::new();
        // A deferred environment decision branches by asserting complementary
        // guards on a common cut. It has no architectural Fork number.
        let mut guards = Vec::new();
        for event in raw.iter().rev() {
            if let Event::Fork(id, _, arm, _) = event {
                word.push((*id, *arm));
            }
            if matches!(event, Event::Smt(Def::Assert(_), ..)) {
                guards.push(std::ptr::from_ref(*event));
            }
            if let Some(sym) = declared(event) {
                let scope = match self.by_fork.entry((word.clone(), guards.clone())) {
                    std::collections::btree_map::Entry::Occupied(item) => *item.get(),
                    std::collections::btree_map::Entry::Vacant(item) => {
                        *item.insert(inference::fresh_scope()?)
                    }
                };
                by_name.insert(sym, scope);
            }
        }
        for event in fresh_domains::suffix(input, selected)? {
            if let Some(sym) = declared(event) {
                let scope = match by_name.get(&sym) {
                    Some(scope) => *scope,
                    None => inference::fresh_scope()?,
                };
                output.push((std::ptr::from_ref(event), scope));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn nested_environment_preserves_the_parent_before_a_shared_guard() -> Result<(), String> {
    use isla_lib::smt::smtlib::{Exp, Ty, bits64};
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    let loc = SourceLoc::unknown();
    let outer = Exp::Var(solver.declare_const(Ty::Bool, loc));
    let inner = Exp::Var(solver.declare_const(Ty::Bool, loc));
    let input = smt::checkpoint(&mut solver);
    let arm = |guard, byte, fault| {
        let mut s = Solver::from_checkpoint(&ctx, input.clone());
        s.add(Def::Assert(guard));
        s.add(Def::Assert(inner.clone()));
        let value = s.define_const(bits64(byte, 8), loc);
        let stop = s.define_const(Exp::Bool(fault), loc);
        (smt::checkpoint(&mut s), value, stop)
    };
    let (a, x, ok) = arm(outer.clone(), 7, false);
    let (b, y, err) = arm(Exp::Not(Box::new(outer)), 19, true);
    assert_eq!((x, ok), (y, err));
    let left = fresh_domains::suffix(&input, &a)?;
    let mut right = fresh_domains::suffix(&input, &b)?;
    // Model two cut projections interning the same innermost assertion.
    // Trace order is newest first. The former last-assertion key collides.
    assert_eq!(left.len(), 4);
    assert!(matches!(left[2], Event::Smt(Def::Assert(_), ..)));
    right[2] = left[2];
    assert!(std::ptr::eq(left[2], right[2]));
    assert!(!std::ptr::eq(left[3], right[3]));
    let mut scopes = Scopes::default();
    let mut defs = HashMap::new();
    for (raw, cut) in [(&left, &a), (&right, &b)] {
        let mut out = vec![];
        scopes.record(&input, raw, cut, &mut out)?;
        assert_eq!(out.len(), 2);
        for (ptr, scope) in out {
            let e = raw.iter().find(|e| std::ptr::eq(**e, ptr)).unwrap();
            let Event::Smt(Def::DefineConst(sym, expr), ..) = e else {
                panic!("missing binding")
            };
            assert!(defs.insert((scope, *sym), expr.clone()).is_none());
        }
    }
    assert_eq!(defs.len(), 4);
    for (scope, sym) in defs.keys() {
        if *sym == x {
            let fault = defs[&(*scope, ok)] == Exp::Bool(true);
            assert_eq!(defs[&(*scope, x)], bits64(if fault { 19 } else { 7 }, 8));
        }
    }
    Ok(())
}
