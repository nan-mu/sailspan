//! Reattach a deterministic instruction trace to another incoming history.
//! Rebuild the original observation cutoffs during the same pass. No memory
//! callback is invoked here. Accesses are already resolved native events.
use super::{Hit, Ticket, conditions::rename};
use crate::whole_model::Frame;
use isla_lib::{
    bitvector::b129::B129,
    smt::{self, Checkpoint, Event, Solver, smtlib::Def},
};
use std::collections::HashMap;

// A second compact projection of an RV32 register prefix can contain
// copies of register events or type definitions in the initialized model.
// A value declaration or memory marker must retain persistent identity.
pub(super) fn same_event(a: &Event<B129>, b: &Event<B129>) -> bool {
    std::ptr::eq(a, b)
        || match (a, b) {
            (Event::Smt(Def::DefineEnum(x, n), ..), Event::Smt(Def::DefineEnum(y, m), ..)) => {
                x == y && n == m
            }
            (Event::WriteReg(x, p, u), Event::WriteReg(y, q, v))
            | (Event::ReadReg(x, p, u), Event::ReadReg(y, q, v)) => {
                x == y && p.is_empty() && q.is_empty() && u == v
            }
            _ => false,
        }
}

/// When numeric names change, only guard intermediates and a native
/// WriteMem commit symbol can be renamed. Other values must already
/// belong to the common entry. With identical numbers we still reissue
/// every declaration in the destination's own trace and symbol scope.
pub(super) fn can_shift(frame: &Frame, events: &[&Event<B129>]) -> bool {
    let mut live = Default::default();
    frame.collect_symbolic_variables(&mut live);
    for event in events {
        match event {
            Event::Smt(Def::DefineConst(..) | Def::DefineEnum(..) | Def::Assert(..), ..)
            | Event::Function { .. }
            | Event::Fork(..) => (),
            Event::ReadReg(_, _, v) | Event::WriteReg(_, _, v) => {
                v.collect_symbolic_variables(&mut live);
            }
            Event::ReadMem { .. } => event.collect_memory_symbolic_variables(&mut live),
            Event::WriteMem {
                write_kind,
                address,
                data,
                tag_value,
                ..
            } => {
                for value in [write_kind, address, data].into_iter().chain(tag_value) {
                    value.collect_symbolic_variables(&mut live);
                }
            }
            _ => return false,
        }
    }
    events
        .iter()
        .filter_map(|e| e.defines())
        .all(|v| !live.contains(&v))
}

pub(super) fn reattach<R>(
    result: R,
    input: &Checkpoint<B129>,
    events: &[&Event<B129>],
    cuts: &[usize],
    next: Ticket,
) -> Option<(Hit<R>, bool)> {
    if events.is_empty() && cuts.is_empty() {
        return Some((
            Hit {
                next,
                result,
                names: HashMap::new(),
                output: input.clone(),
                prefixes: vec![],
            },
            false,
        ));
    }
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, input.clone());
    let mut names = HashMap::new();
    let mut prefixes = Vec::with_capacity(cuts.len());
    for (i, &event) in events.iter().rev().enumerate() {
        let mut event = event.clone();
        match &mut event {
            Event::Smt(Def::DefineConst(name, term), ..) => {
                *term = rename(term, &names);
                let fresh = solver.fresh();
                if names.insert(*name, fresh).is_some() {
                    return None;
                }
                *name = fresh;
            }
            Event::Smt(Def::Assert(term), ..) => *term = rename(term, &names),
            Event::Fork(_, value, ..) | Event::WriteMem { value, .. } => {
                if let Some(fresh) = names.get(value) {
                    *value = *fresh;
                }
            }
            _ => (),
        }
        solver.add_event(event);
        while cuts.get(prefixes.len()) == Some(&(i + 1)) {
            prefixes.push(smt::checkpoint(&mut solver));
        }
    }
    let shifted = names.iter().any(|(old, new)| old != new);
    (prefixes.len() == cuts.len()).then(|| {
        (
            Hit {
                next,
                result,
                names,
                output: smt::checkpoint(&mut solver),
                prefixes,
            },
            shifted,
        )
    })
}
