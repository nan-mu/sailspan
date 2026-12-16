//! One live solver per arrival. A checkpoint clone shares its immutable
//! trace allocation. Holding the checkpoint prevents identity reuse.
use super::*;

// Immutable arena scoped to one arrival. No Context is reused for a
// second restoration: Isla's enumeration cache belongs to its Solver.
#[derive(Default)]
pub(in crate::whole_model::local) struct Contexts {
    next: std::cell::OnceCell<(smt::Context, Box<Contexts>)>,
}
impl Contexts {
    fn fresh(&self) -> (&smt::Context, &Contexts) {
        let (ctx, tail) = self
            .next
            .get_or_init(|| (smt::Context::new(smt::Config::new()), Box::default()));
        (ctx, tail)
    }
}
pub(in crate::whole_model::local) struct Replay<'ctx> {
    context: &'ctx Contexts,
    live: Option<(Checkpoint<B129>, Solver<'ctx, B129>)>,
    #[cfg(test)]
    restores: usize,
}

impl<'ctx> Replay<'ctx> {
    pub(in crate::whole_model::local) fn new(context: &'ctx Contexts) -> Self {
        Self {
            context,
            live: None,
            #[cfg(test)]
            restores: 0,
        }
    }

    pub(in crate::whole_model::local) fn resume(
        &mut self,
        start: Checkpoint<B129>,
    ) -> Solver<'ctx, B129> {
        if let Some((cut, solver)) = self.live.take()
            && std::ptr::eq(cut.trace(), start.trace())
        {
            return solver;
        }
        #[cfg(test)]
        {
            self.restores += 1;
        }
        let (ctx, tail) = self.context.fresh();
        self.context = tail;
        Solver::from_checkpoint(ctx, start)
    }

    pub(super) fn save(&mut self, cut: Checkpoint<B129>, solver: Solver<'ctx, B129>) {
        self.live = Some((cut, solver));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use smt::smtlib::{Exp, Ty, bits64};

    fn chain(n: usize, reuse: bool) -> (usize, Vec<(SmtResult, SmtResult)>) {
        let ctx = smt::Context::new(smt::Config::new());
        let contexts = Contexts::default();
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
            let mut solver = replay.resume(cut);
            v = solver.define_const(
                Exp::Bvadd(Box::new(Exp::Var(v)), Box::new(bits64(1, 32))),
                loc,
            );
            let eq = Exp::Eq(Box::new(Exp::Var(v)), Box::new(bits64(i as u64, 32)));
            results.push((
                solver.check_sat_with(&eq, loc),
                solver.check_sat_with(&Exp::Not(Box::new(eq)), loc),
            ));
            cut = smt::checkpoint(&mut solver);
            if reuse {
                replay.save(cut.clone(), solver);
            }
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
        let contexts = Contexts::default();
        let mut replay = Replay::new(&contexts);
        let mut seed = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let mut symbols = isla_lib::ir::Symtab::new();
        seed.get_enum(symbols.intern("zReplayArm"), 3);
        let x = Exp::Var(seed.declare_const(Ty::Bool, loc));
        let root = smt::checkpoint(&mut seed);
        let mut left = replay.resume(root.clone());
        left.add(Def::Assert(x.clone()));
        let cut = smt::checkpoint(&mut left);
        replay.save(cut, left);
        let mut right = replay.resume(root);
        assert_eq!(
            right.check_sat_with(&Exp::Not(Box::new(x)), loc),
            SmtResult::Sat
        );
        assert_eq!(replay.restores, 2);
    }
}
