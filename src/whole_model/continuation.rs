//! A sufficient (deliberately partial) test for sharing completed expansions.
//! The memo is local to one initialized model. A hit reattaches the original
//! native events to the current checkpoint. It never shares a history ID,
//! authorizes a fork, or proves that a loop terminates.
use super::{Frame, control::Address, fresh_domains::suffix};
use isla_lib::{
    bitvector::b129::B129,
    executor::{self, freeze_frame, unfreeze_frame},
    ir::UVal,
    smt::{Checkpoint, Event, smtlib::Def},
};
use std::collections::{BTreeSet, VecDeque};

// Cached frames are short-lived Isla values, never part of the forest or
// an observation. Eviction can only cause ordinary evaluation.
const RETAINED: usize = 16;

mod conditions;
mod replay;
pub(super) use conditions::{same_block, same_conditions};

pub(super) struct Start<'ir> {
    pc: Address,
    frame: executor::Frame<'ir, B129>,
    checkpoint: Checkpoint<B129>,
}

struct Ready<'ir> {
    start: Start<'ir>,
    result: usize,
    steps: usize,
    frame: executor::Frame<'ir, B129>,
    output: Checkpoint<B129>,
    events: usize,
    cuts: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Continuations<'ir> {
    visited: BTreeSet<Address>,
    ready: VecDeque<Ready<'ir>>,
}

pub(super) struct Hit {
    pub result: usize,
    pub output: Checkpoint<B129>,
    pub prefixes: Vec<Checkpoint<B129>>,
}

/// These are the persistent components of LocalFrame::new_call. Both
/// pinned models use strict registers and register-backed XDP objects.
/// A region-backed machine is ineligible. The formal memory callback
/// installed during eBPF compilation is absent from live entry frames.
pub(super) fn same_frame(a: &Frame, b: &Frame) -> bool {
    a.memory().regions().is_empty()
        && b.memory().regions().is_empty()
        && a.regs().iter().count() == b.regs().iter().count()
        && a.regs().iter().all(|(&key, reg)| {
            b.regs().contains_key(key)
                && reg.read_last_if_initialized() == b.regs().get_last_if_initialized(key)
        })
        && same_lets(a, b)
}

pub(super) fn same_lets(a: &Frame, b: &Frame) -> bool {
    a.lets().len() == b.lets().len()
        && a.lets()
            .iter()
            .all(|(key, value)| match (value, b.lets().get(key)) {
                (UVal::Init(x), Some(UVal::Init(y))) => x == y,
                (UVal::Uninit(x), Some(UVal::Uninit(y))) => std::ptr::eq(*x, *y),
                _ => false,
            })
}

impl<'ir> Continuations<'ir> {
    pub fn begin(
        &mut self,
        pc: Address,
        join: bool,
        frame: &Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
    ) -> Option<Start<'ir>> {
        let first = self.visited.insert(pc);
        if !join && first {
            return None;
        }
        Some(Start {
            pc,
            frame: freeze_frame(frame),
            checkpoint: checkpoint.clone(),
        })
    }

    /// Only completed single paths with deterministic intermediates
    /// are eligible. The producer also checks values outside the frame.
    pub fn remember<'c>(
        &mut self,
        start: Start<'ir>,
        result: usize,
        steps: usize,
        frame: &Frame<'ir>,
        output: &Checkpoint<B129>,
        prefixes: impl IntoIterator<Item = &'c Checkpoint<B129>>,
    ) {
        let Ok(trace) = suffix(&start.checkpoint, output) else {
            return;
        };
        let events = trace.len();
        if steps == 0
            || trace.iter().any(|e| {
                !matches!(
                    e,
                    Event::Smt(
                        Def::DefineConst(..) | Def::DefineEnum(..) | Def::Assert(..),
                        ..
                    ) | Event::Function { .. }
                        | Event::ReadReg(..)
                        | Event::WriteReg(..)
                        | Event::ReadMem { .. }
                        | Event::WriteMem { .. }
                )
            })
        {
            return;
        }
        let mut cuts = vec![];
        for prefix in prefixes {
            let Ok(cut) = suffix(&start.checkpoint, prefix) else {
                return;
            };
            if cut.is_empty()
                || cut.len() > events
                || cuts.last().is_some_and(|&n| n > cut.len())
                || !cut
                    .iter()
                    .zip(&trace[events - cut.len()..])
                    .all(|(&a, &b)| replay::same_event(a, b))
            {
                return;
            }
            cuts.push(cut.len());
        }
        self.ready.retain(|old| old.start.pc != start.pc);
        if self.ready.len() == RETAINED {
            self.ready.pop_front();
        }
        self.ready.push_back(Ready {
            start,
            result,
            steps,
            frame: freeze_frame(frame),
            output: output.clone(),
            events,
            cuts,
        });
    }

    pub fn find(
        &self,
        pc: Address,
        frame: &mut Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
        remaining: usize,
        compatible: impl FnOnce(usize, bool) -> bool,
    ) -> Option<Hit> {
        let ready = self.ready.iter().find(|e| e.start.pc == pc)?;
        // Cost affects admission only. Falling back lets a shorter
        // traversal stop in the middle of an otherwise identical source.
        if ready.steps > remaining
            || !same_frame(frame, &unfreeze_frame(&ready.start.frame))
            || !same_conditions(checkpoint, &ready.start.checkpoint)
        {
            return None;
        }
        let trace = ready
            .output
            .trace()
            .as_ref()
            .map_or_else(Vec::new, |t| t.to_vec());
        let (hit, shifted) = replay::reattach(
            ready.result,
            checkpoint,
            &trace[..ready.events],
            &ready.cuts,
        )?;
        let result = unfreeze_frame(&ready.frame);
        if (shifted && !replay::can_shift(&result, &trace[..ready.events]))
            || !compatible(ready.result, shifted)
        {
            return None;
        }
        // A fresh call inherits register and let bindings. Preserve this
        // arrival's own executor metadata, memory and fork identity.
        frame.regs_mut().clone_from(result.regs());
        frame.lets_mut().clone_from(result.lets());
        Some(hit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        smt::{
            self, Solver,
            smtlib::{Exp, Ty},
        },
        source_loc::SourceLoc,
    };

    #[test]
    fn a_common_declaration_may_be_reused_but_sibling_declarations_are_private() {
        let ctx = smt::Context::new(smt::Config::new());
        let mut s = Solver::<B129>::new(&ctx);
        let sym = s.declare_const(Ty::Bool, SourceLoc::unknown());
        let start = smt::checkpoint(&mut s);
        let branch = |choice, private| {
            let mut s = Solver::from_checkpoint(&ctx, start.clone());
            let guard = Exp::Var(sym);
            s.assert(if choice {
                guard
            } else {
                Exp::Not(Box::new(guard))
            });
            if private {
                s.declare_const(Ty::BitVec(8), SourceLoc::unknown());
            }
            smt::checkpoint(&mut s)
        };
        assert!(same_conditions(&branch(true, false), &branch(true, false)));
        assert!(!same_conditions(
            &branch(true, false),
            &branch(false, false)
        ));
        assert!(!same_conditions(&branch(true, true), &branch(true, true)));
        assert!(!same_conditions(&start, &branch(true, false)));
    }

    #[test]
    fn repeating_a_deterministic_guard_cannot_discard_a_fresh_choice_or_new_condition() {
        let ctx = smt::Context::new(smt::Config::new());
        let loc = SourceLoc::unknown();
        let mut solver = Solver::<B129>::new(&ctx);
        let x = solver.declare_const(Ty::Bool, loc);
        let y = solver.declare_const(Ty::Bool, loc);
        let add = |solver: &mut Solver<B129>, input, reverse| {
            let t = solver.define_const(Exp::Not(Box::new(Exp::Var(input))), loc);
            let v = solver.define_const(Exp::Not(Box::new(Exp::Var(t))), loc);
            solver.assert(if reverse {
                Exp::Not(Box::new(Exp::Var(v)))
            } else {
                Exp::Var(v)
            });
        };
        add(&mut solver, x, false);
        let old = smt::checkpoint(&mut solver);
        let later = |input, reverse, fresh| {
            let mut solver = Solver::from_checkpoint(&ctx, old.clone());
            solver.fresh();
            add(&mut solver, input, reverse);
            if fresh {
                solver.declare_const(Ty::Bool, loc);
            }
            smt::checkpoint(&mut solver)
        };
        assert!(same_conditions(&later(x, false, false), &old));
        assert!(!same_conditions(&later(y, false, false), &old));
        assert!(!same_conditions(&later(x, true, false), &old));
        assert!(!same_conditions(&later(x, false, true), &old));
        add(&mut solver, x, false);
        add(&mut solver, x, false);
        add(&mut solver, y, false);
        assert!(!same_conditions(&smt::checkpoint(&mut solver), &old));
    }
}
