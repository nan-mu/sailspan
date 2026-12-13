//! A sufficient (deliberately partial) test for sharing completed expansions.
//! The memo is local to one initialized model. A hit reattaches the original
//! native events to the current checkpoint. It never shares a history ID,
//! authorizes a fork, or proves that a loop terminates.
use super::{
    Frame,
    control::Address,
    fresh_domains::{sat_prefix, suffix},
};
use isla_lib::{
    bitvector::b129::B129,
    executor::{self, freeze_frame, unfreeze_frame},
    ir::UVal,
    smt::{self, Checkpoint, Event, Solver, smtlib::Def},
};
use std::collections::{BTreeSet, VecDeque};

// Cached frames are short-lived Isla values, never part of the forest or
// an observation. Eviction can only cause ordinary evaluation.
const RETAINED: usize = 16;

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
}

#[derive(Default)]
pub(super) struct Continuations<'ir> {
    visited: BTreeSet<Address>,
    ready: VecDeque<Ready<'ir>>,
}

pub(super) struct Hit {
    pub result: usize,
    pub output: Checkpoint<B129>,
}

/// A common declaration is identified by its actual persistent trace
/// event, never by a raw Sym. An equal assertion over a common namespace
/// can be independently allocated. Non-SMT events remain history-local.
pub(super) fn same_conditions(a: &Checkpoint<B129>, b: &Checkpoint<B129>) -> bool {
    if std::ptr::eq(a.trace(), b.trace()) {
        return true;
    }
    let left = sat_prefix(a);
    let right = sat_prefix(b);
    let mut l = left.into_iter().filter(|e| matches!(e, Event::Smt(..)));
    let mut r = right.into_iter().filter(|e| matches!(e, Event::Smt(..)));
    loop {
        match (l.next(), r.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if std::ptr::eq(x, y) => (),
            (Some(Event::Smt(Def::Assert(x), ..)), Some(Event::Smt(Def::Assert(y), ..)))
                if x == y => {}
            _ => return false,
        }
    }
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
        && a.lets().len() == b.lets().len()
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

    /// Only a completed, single path with no local binders, memory
    /// callbacks or choices may use this replay. The adapter separately
    /// checks the materialized local outputs and any non-frame bindings.
    pub fn remember(
        &mut self,
        start: Start<'ir>,
        result: usize,
        steps: usize,
        frame: &Frame<'ir>,
        output: &Checkpoint<B129>,
    ) {
        let Ok(trace) = suffix(&start.checkpoint, output) else {
            return;
        };
        let events = trace.len();
        if steps == 0
            || !trace.iter().all(|e| {
                matches!(
                    e,
                    Event::Function { .. } | Event::ReadReg(..) | Event::WriteReg(..)
                )
            })
        {
            return;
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
        });
    }

    pub fn find(
        &self,
        pc: Address,
        frame: &mut Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
        remaining: usize,
        compatible: impl FnOnce(usize) -> bool,
    ) -> Option<Hit> {
        let ready = self.ready.iter().find(|e| e.start.pc == pc)?;
        // Cost affects admission only. Falling back lets a shorter
        // traversal stop in the middle of an otherwise identical source.
        if ready.steps > remaining
            || !compatible(ready.result)
            || !same_frame(frame, &unfreeze_frame(&ready.start.frame))
            || !same_conditions(checkpoint, &ready.start.checkpoint)
        {
            return None;
        }
        let output = if ready.events == 0 {
            checkpoint.clone()
        } else {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, checkpoint.clone());
            let trace = ready.output.trace().as_ref()?.to_vec();
            for event in trace[..ready.events].iter().rev() {
                solver.add_event((*event).clone());
            }
            smt::checkpoint(&mut solver)
        };
        // A fresh call inherits register and let bindings. Preserve this
        // arrival's own executor metadata, memory and fork identity.
        let result = unfreeze_frame(&ready.frame);
        frame.regs_mut().clone_from(result.regs());
        frame.lets_mut().clone_from(result.lets());
        Some(Hit {
            result: ready.result,
            output,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        smt::smtlib::{Exp, Ty},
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
}
