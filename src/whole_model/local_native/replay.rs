//! One live solver per arrival. A checkpoint clone shares its immutable
//! trace allocation. Holding the checkpoint prevents identity reuse.
use super::*;

pub(in crate::whole_model::local) struct Replay<'ctx> {
    first: Option<&'ctx smt::Context>,
    live: Option<(Checkpoint<B129>, Solver<'ctx, B129>)>,
    #[cfg(test)]
    restores: usize,
}

impl<'ctx> Replay<'ctx> {
    pub(in crate::whole_model::local) fn new(ctx: &'ctx smt::Context) -> Self {
        Self {
            first: Some(ctx),
            live: None,
            #[cfg(test)]
            restores: 0,
        }
    }

    /// Restore a sibling in its own lexical scope. Neither the solver nor
    /// a borrow of its context can escape the higher-ranked callback.
    pub(in crate::whole_model::local) fn sibling<T>(
        start: Checkpoint<B129>,
        run: impl FnOnce(&mut Solver<B129>) -> T,
    ) -> T {
        let context = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&context, start);
        run(&mut solver)
    }

    pub(super) fn apply<T>(
        &mut self,
        start: Checkpoint<B129>,
        run: impl FnOnce(&mut Solver<B129>, &mut Option<Checkpoint<B129>>) -> T,
    ) -> T {
        let mut solver = if self
            .live
            .as_ref()
            .is_some_and(|(cut, _)| std::ptr::eq(cut.trace(), start.trace()))
        {
            self.live.take().unwrap().1
        } else {
            #[cfg(test)]
            {
                self.restores += 1;
            }
            let Some(ctx) = self.first.take() else {
                return Self::sibling(start, |solver| run(solver, &mut None));
            };
            Solver::from_checkpoint(ctx, start)
        };
        let mut end = None;
        let value = run(&mut solver, &mut end);
        if let Some(cut) = end {
            self.live = Some((cut, solver));
        }
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use smt::smtlib::{Exp, Ty, bits64};

    fn chain(n: usize, reuse: bool) -> (usize, Vec<(SmtResult, SmtResult)>) {
        let ctx = smt::Context::new(smt::Config::new());
        let contexts = smt::Context::new(smt::Config::new());
        let mut replay = Replay::new(&contexts);
        let mut seed = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let mut symbols = isla_lib::ir::Symtab::new();
        seed.get_enum(symbols.intern("zReplayArm"), 3);
        let mut v = seed.declare_const(Ty::BitVec(32), loc);
        seed.assert_eq(Exp::Var(v), bits64(0, 32));
        let mut cut = smt::checkpoint(&mut seed);
        let mut results = vec![];
        for i in 1..=n {
            cut = replay.apply(cut, |solver, end| {
                v = solver.define_const(
                    Exp::Bvadd(Box::new(Exp::Var(v)), Box::new(bits64(1, 32))),
                    loc,
                );
                let eq = Exp::Eq(Box::new(Exp::Var(v)), Box::new(bits64(i as u64, 32)));
                results.push((
                    solver.check_sat_with(&eq, loc),
                    solver.check_sat_with(&Exp::Not(Box::new(eq)), loc),
                ));
                let next = smt::checkpoint(solver);
                if reuse {
                    *end = Some(next.clone());
                }
                next
            });
        }
        (replay.restores, results)
    }

    #[test]
    fn consecutive_steps_reuse_only_the_exact_cut() {
        for n in [1, 8, 64] {
            let (count, values) = chain(n, true);
            let (fresh, reference) = chain(n, false);
            assert_eq!((count, fresh), (1, n));
            assert_eq!(values, reference);
            assert!(
                values
                    .iter()
                    .all(|v| matches!(v, (SmtResult::Sat, SmtResult::Unsat)))
            );
        }
    }

    #[test]
    fn sibling_cannot_inherit_the_other_arms_assertion() {
        let ctx = smt::Context::new(smt::Config::new());
        let contexts = smt::Context::new(smt::Config::new());
        let mut replay = Replay::new(&contexts);
        let mut seed = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let mut symbols = isla_lib::ir::Symtab::new();
        seed.get_enum(symbols.intern("zReplayArm"), 3);
        let x = Exp::Var(seed.declare_const(Ty::Bool, loc));
        let root = smt::checkpoint(&mut seed);
        replay.apply(root.clone(), |left, end| {
            left.add(Def::Assert(x.clone()));
            *end = Some(smt::checkpoint(left));
        });
        replay.apply(root, |right, _| {
            assert_eq!(
                right.check_sat_with(&Exp::Not(Box::new(x)), loc),
                SmtResult::Sat
            );
        });
        assert_eq!(replay.restores, 2);
    }
}
