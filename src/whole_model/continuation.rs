//! A sufficient (deliberately partial) test for sharing completed expansions.
//! The memo is local to one initialized model. A hit reattaches the original
//! native events to the current checkpoint. It never shares a history ID,
//! discards an alternative, or proves that a loop terminates.
use super::{Frame, control::Address, fresh_domains::suffix};
use isla_lib::{
    bitvector::b129::B129,
    executor::{self, freeze_frame, unfreeze_frame},
    ir::UVal,
    smt::{Checkpoint, Event, Sym, smtlib::Def},
};
use std::collections::{BTreeSet, HashMap, hash_map::Entry};
use std::rc::{Rc, Weak};

mod conditions;
mod replay;
pub(super) use conditions::{same_block, same_conditions};

/// An arm and the work queued through it keep one scheduling hint alive.
/// A descendant holds only a weak link back. A later visitor to the arm
/// can therefore discover its children even after the queue drained them.
/// The hint never authorizes a replay.
#[derive(Clone, Default)]
pub(super) struct Ticket(Rc<()>);

pub(super) struct Start<'ir, R> {
    subscribers: Weak<()>,
    arms: Vec<Arm<'ir, R>>,
    pc: Address,
    frame: executor::Frame<'ir, B129>,
    checkpoint: Checkpoint<B129>,
}

struct Ready<'ir, R> {
    start: Start<'ir, R>,
    steps: usize,
}

struct Arm<'ir, R> {
    next: Ticket,
    result: R,
    frame: executor::Frame<'ir, B129>,
    output: Checkpoint<B129>,
    events: usize,
    cuts: Vec<usize>,
}

pub(super) struct Continuations<'ir, R = usize> {
    via: Weak<()>,
    visited: BTreeSet<Address>,
    ready: HashMap<Address, Vec<Ready<'ir, R>>>,
}

impl<R> Default for Continuations<'_, R> {
    fn default() -> Self {
        Self {
            via: Weak::new(),
            visited: BTreeSet::new(),
            ready: HashMap::new(),
        }
    }
}

pub(super) struct Hit<R = usize> {
    pub next: Ticket,
    pub result: R,
    names: HashMap<Sym, Sym>,
    pub output: Checkpoint<B129>,
    pub prefixes: Vec<Checkpoint<B129>>,
}

impl<R> Hit<R> {
    /// Recreate exactly the sharing of a fork's definitions. Equal native
    /// numbers in unrelated siblings have different declaration scopes.
    pub fn declarations<K: Copy + Eq + std::hash::Hash>(
        &self,
        scopes: &mut HashMap<K, K>,
        owner: impl Fn(Sym) -> Option<K>,
        fresh: impl Fn() -> Result<K, String>,
    ) -> Result<HashMap<Sym, K>, String> {
        self.names
            .iter()
            .map(|(&old, &new)| {
                let scope = owner(old).ok_or("missing cached declaration scope")?;
                let here = match scopes.entry(scope) {
                    Entry::Vacant(slot) => *slot.insert(fresh()?),
                    Entry::Occupied(slot) => *slot.get(),
                };
                Ok((new, here))
            })
            .collect()
    }
}

// Compact successor traces can omit different intermediate definitions.
// A shared old declaration must keep one number across all uses of its
// fresh scope. Conversely, two old numbers cannot collapse in that scope.
// Applying this check even to disjoint scopes is conservative.
fn coherent<'a>(branches: impl IntoIterator<Item = &'a HashMap<Sym, Sym>>) -> bool {
    let mut forward = HashMap::new();
    let mut inverse = HashMap::new();
    for (&old, &new) in branches.into_iter().flatten() {
        if *forward.entry(old).or_insert(new) != new || *inverse.entry(new).or_insert(old) != old {
            return false;
        }
    }
    true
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

impl<'ir, R: Clone> Continuations<'ir, R> {
    /// A prior hit only tells us where to look. Every descendant still
    /// needs the usual state, condition, predecessor and resource checks.
    pub fn arrive(&mut self, ticket: Option<&Ticket>) {
        self.via = ticket.map_or_else(Weak::new, |t| Rc::downgrade(&t.0));
    }

    pub fn begin(
        &mut self,
        pc: Address,
        join: bool,
        frame: &Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
    ) -> Option<Start<'ir, R>> {
        let first = self.visited.insert(pc);
        // A later equivalent arrival can be more than one instruction
        // behind us. Keep descendants of a discovered expansion even
        // before the second consumer reaches its root.
        if !join && first && self.via.strong_count() == 0 {
            return None;
        }
        Some(Start {
            subscribers: self.via.clone(),
            arms: Vec::new(),
            pc,
            frame: freeze_frame(frame),
            checkpoint: checkpoint.clone(),
        })
    }

    /// Commit the whole feasible family or none. A missing, pending or
    /// unsupported arm cannot leave a usable partial expansion.
    pub fn remember(&mut self, start: Start<'ir, R>, steps: usize, expected: usize) {
        if steps == 0 || expected == 0 || expected != start.arms.len() {
            return;
        }
        // A cycle can visit arbitrarily many other locations before
        // returning. Retain the latest complete expansion at this PC and
        // any children of retained arms or queued arrivals. Since a hit
        // creates no new entry, even a back edge needs no reference cycle.
        let here = self.ready.entry(start.pc).or_default();
        here.retain(|old| old.start.subscribers.strong_count() != 0);
        here.push(Ready { start, steps });
    }

    /// No caller-owned frame is mutated until all alternatives have been
    /// checked. The producer accounts the resulting split as for a live step.
    pub fn find(
        &self,
        pc: Address,
        frame: &Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
        remaining: usize,
        compatible: impl Fn(&R, bool) -> bool,
    ) -> Option<Vec<(Frame<'ir>, Hit<R>)>> {
        let candidates = self.ready.get(&pc)?.iter().rev();
        let preferred = |r: &&Ready<'ir, R>| {
            self.via.strong_count() > 0 && self.via.ptr_eq(&r.start.subscribers)
        };
        candidates
            .clone()
            .filter(preferred)
            .chain(candidates.filter(|r| !preferred(r)))
            .find_map(|r| r.replay(frame, checkpoint, remaining, &compatible))
    }
}

impl Continuations<'_, usize> {
    /// Source entries require a unique admitted continuation at *each*
    /// instruction. A shorter arrival borrows just the proved choices.
    /// Never attach the saved final checkpoint to a shorter prefix.
    pub fn prefix(
        &self,
        pc: Address,
        frame: &Frame,
        checkpoint: &Checkpoint<B129>,
        remaining: usize,
        compatible: impl Fn(usize) -> bool,
    ) -> Option<usize> {
        if remaining == 0 {
            return None;
        }
        self.ready.get(&pc)?.iter().rev().find_map(|r| {
            let [arm] = r.start.arms.as_slice() else {
                return None;
            };
            (remaining < r.steps
                && same_frame(frame, &unfreeze_frame(&r.start.frame))
                && same_conditions(checkpoint, &r.start.checkpoint)
                && compatible(arm.result))
            .then_some(arm.result)
        })
    }
}

impl<'ir, R: Clone> Ready<'ir, R> {
    fn replay(
        &self,
        frame: &Frame<'ir>,
        checkpoint: &Checkpoint<B129>,
        remaining: usize,
        compatible: impl Fn(&R, bool) -> bool,
    ) -> Option<Vec<(Frame<'ir>, Hit<R>)>> {
        if self.steps > remaining
            || !same_frame(frame, &unfreeze_frame(&self.start.frame))
            || !same_conditions(checkpoint, &self.start.checkpoint)
        {
            return None;
        }
        let entry = freeze_frame(frame);
        let hits = self
            .start
            .arms
            .iter()
            .map(|arm| {
                let trace = arm
                    .output
                    .trace()
                    .as_ref()
                    .map_or_else(Vec::new, |t| t.to_vec());
                let events = &trace[..arm.events];
                let (hit, shifted) = replay::reattach(
                    arm.result.clone(),
                    checkpoint,
                    events,
                    &arm.cuts,
                    arm.next.clone(),
                )?;
                let result = unfreeze_frame(&arm.frame);
                if (shifted && !replay::can_shift(&result, events))
                    || !compatible(&arm.result, shifted)
                {
                    return None;
                }
                // Each alternative keeps this arrival's executor context and
                // memory. Only register and let bindings come from the saved step.
                let mut next = unfreeze_frame(&entry);
                next.regs_mut().clone_from(result.regs());
                next.lets_mut().clone_from(result.lets());
                Some((next, hit))
            })
            .collect::<Option<Vec<_>>>()?;
        if hits.len() > 1 && !coherent(hits.iter().map(|(_, hit)| &hit.names)) {
            return None;
        }
        Some(hits)
    }
}

impl<'ir, R> Start<'ir, R> {
    pub fn ticket(&self, arm: usize) -> Option<Ticket> {
        self.arms.get(arm).map(|a| a.next.clone())
    }

    pub fn record<'c>(
        &mut self,
        result: R,
        frame: &Frame<'ir>,
        output: &Checkpoint<B129>,
        prefixes: impl IntoIterator<Item = &'c Checkpoint<B129>>,
    ) {
        let Ok(trace) = suffix(&self.checkpoint, output) else {
            return;
        };
        let events = trace.len();
        if trace.iter().any(|e| {
            !matches!(
                e,
                Event::Smt(
                    Def::DefineConst(..) | Def::DefineEnum(..) | Def::Assert(..),
                    ..
                ) | Event::Fork(..)
                    | Event::Function { .. }
                    | Event::ReadReg(..)
                    | Event::WriteReg(..)
                    | Event::ReadMem { .. }
                    | Event::WriteMem { .. }
            )
        }) {
            return;
        }
        let mut cuts = vec![];
        for prefix in prefixes {
            let Ok(cut) = suffix(&self.checkpoint, prefix) else {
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
        self.arms.push(Arm {
            next: Ticket::default(),
            result,
            frame: freeze_frame(frame),
            output: output.clone(),
            events,
            cuts,
        });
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
    fn compact_siblings_cannot_split_or_conflate_the_names_of_one_scope() {
        let [a, b, c, d] = [4, 9, 14, 15].map(Sym::from_u32);
        let first = HashMap::from([(a, c)]);
        assert!(coherent([&first, &HashMap::from([(a, c), (b, d)])]));
        assert!(!coherent([&first, &HashMap::from([(a, d)])]));
        assert!(!coherent([&first, &HashMap::from([(b, c)])]));
    }

    #[test]
    fn shifting_guard_definitions_moves_the_fork_and_its_assertion_together() {
        let loc = SourceLoc::unknown();
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let input = solver.declare_const(Ty::Bool, loc);
        let entry = smt::checkpoint(&mut solver);
        let old = solver.define_const(Exp::Not(Box::new(Exp::Var(input))), loc);
        solver.add_event(Event::Fork(3, old, 1, loc));
        solver.assert(Exp::Var(old));
        let output = smt::checkpoint(&mut solver);
        let events = suffix(&entry, &output).unwrap();
        let mut destination = Solver::from_checkpoint(&ctx, entry);
        destination.define_const(Exp::Var(input), loc);
        let next = smt::checkpoint(&mut destination);
        let (hit, shifted) = replay::reattach(0, &next, &events, &[], Ticket::default()).unwrap();
        assert!(shifted);
        let guard = hit.names[&old];
        assert_ne!(old, guard);
        assert!(
            suffix(&next, &hit.output)
                .unwrap()
                .iter()
                .any(|e| matches!(e,Event::Fork(3,s,1,_) if *s==guard))
        );
        let mut solver = Solver::from_checkpoint(&ctx, hit.output);
        assert_eq!(solver.check_sat(loc), smt::SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&Exp::Var(input), loc),
            smt::SmtResult::Unsat
        );
    }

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
    #[test]
    fn deterministic_siblings_share_only_over_the_same_free_bindings() {
        let loc = SourceLoc::unknown();
        let ctx = smt::Context::new(smt::Config::new());
        let mut source = Solver::<B129>::new(&ctx);
        let shared = source.declare_const(Ty::Bool, loc);
        let start = smt::checkpoint(&mut source);
        let branch = |name, size, private, negate| {
            let ctx = smt::Context::new(smt::Config::new());
            let mut s = Solver::from_checkpoint(&ctx, start.clone());
            s.get_enum(isla_lib::ir::Name::from_u32(name), size);
            let input = if private {
                s.declare_const(Ty::Bool, loc)
            } else {
                shared
            };
            let term = Exp::Var(input);
            let v = s.define_const(
                if negate {
                    Exp::Not(Box::new(term))
                } else {
                    term
                },
                loc,
            );
            s.assert(Exp::Var(v));
            smt::checkpoint(&mut s)
        };
        // Isolate type identity from the numeric names allocated after it.
        let typed = |size| {
            let ctx = smt::Context::new(smt::Config::new());
            let mut s = Solver::from_checkpoint(&ctx, start.clone());
            s.get_enum(isla_lib::ir::Name::from_u32(1), size);
            smt::checkpoint(&mut s)
        };
        assert!(same_conditions(&typed(2), &typed(2)));
        assert!(!same_conditions(&typed(2), &typed(3)));
        let a = branch(1, 2, false, false);
        assert!(same_conditions(&a, &branch(1, 2, false, false)));
        assert!(!same_conditions(&a, &branch(1, 2, false, true)));
        assert!(!same_conditions(&a, &branch(2, 2, false, false)));
        assert!(!same_conditions(&a, &branch(1, 3, false, false)));
        assert!(!same_conditions(
            &branch(1, 2, true, true),
            &branch(1, 2, true, true)
        ));
    }
}
