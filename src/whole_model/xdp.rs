//! Resolve the single architectural request in the current arrival domain.
use super::{Frame, NativeObservation, State, Value, as_u64, bv};
use isla_lib::{
    bitvector::b129::B129,
    smt::{self, Checkpoint, Event, SmtResult, Solver, smtlib::Def},
    source_loc::SourceLoc,
};
use std::{collections::BTreeMap, sync::Arc};
mod ctx;
mod helper;
pub(super) mod isla;
mod map;
mod memory;
mod packet;
mod rodata;
mod runtime;
pub(super) mod sites;
mod stack;
mod state;
use super::access::BoundAccess;
use memory::{Access, Object};
pub(super) use runtime::resolve;
use state::Field;

use crate::relation::value_smt as term;
use crate::whole_model::{
    helper::HelperRead,
    inference::Entities,
    local::{
        LocalHelperKey, LocalObservation, LocalRecord, MachineState, ObservationState,
        RelationState,
    },
    storage,
};
use isla_lib::{
    bitvector::BV,
    smt::{
        Sym,
        smtlib::{Exp, bits64},
    },
};
type E = Exp<Sym>;
pub(super) type Branches = Vec<(Checkpoint<B129>, E, Capture)>;
fn c(n: u64) -> E {
    bits64(n, 64)
}
fn add(a: E, b: E) -> E {
    E::Bvadd(a.into(), b.into())
}
fn sub(a: E, b: E) -> E {
    E::Bvsub(a.into(), b.into())
}
fn lt(a: E, b: E) -> E {
    E::Bvult(a.into(), b.into())
}
fn eq(a: E, b: E) -> E {
    E::Eq(a.into(), b.into())
}
fn not(a: E) -> E {
    E::Not(a.into())
}
fn and(a: E, b: E) -> E {
    E::And(a.into(), b.into())
}
fn ext(a: E, n: u32) -> E {
    if n == 0 {
        a
    } else {
        E::ZeroExtend(n, a.into())
    }
}
fn low(a: E, n: u32) -> E {
    E::Extract(n - 1, 0, a.into())
}
fn loc() -> SourceLoc {
    SourceLoc::unknown()
}

struct Arrival<'a, 's, 'ir, 'ctx> {
    site: Site<'s, 'ir>,
    pc: u64,
    before: &'a Frame<'ir>,
    frame: &'a mut Frame<'ir>,
    solver: &'a mut Solver<'ctx, B129>,
    entities: &'a Entities,
    capture: &'a mut Capture,
    pending: &'a mut Branches,
    sat: bool,
}

#[derive(Default, Clone)]
pub(in crate::whole_model) struct Capture {
    /// Feasible environment forks from the request cut, in execution order.
    pub(in crate::whole_model) decisions: Vec<bool>,
    pub(super) result: Option<Value>,
    pub(super) hit: Option<bool>,
    pub(super) fault: bool,
    pub(in crate::whole_model) records: Vec<LocalRecord>,
    pub(in crate::whole_model) accesses: Vec<BoundAccess>,
}

/// Architecture-specific values sampled before applying the request.
pub(super) struct Site<'a, 'ir> {
    pub shared: &'a State<'ir>,
    pub event: Option<&'a Event<B129>>,
    pub file_offset: u64,
    pub stack_pointer: Option<Value>,
    pub dirty_top: Value,
    pub authority: Option<&'a super::ebpf::Prepared>,
    pub provenance: Option<&'a super::ebpf::Registers>,
}

pub(super) struct Call {
    pub id: Value,
    pub handle: Value,
    pub address: Value,
    pub base: Value,
    pub top: Value,

    pub result_bits: u32,
}
pub(super) enum Request {
    Read {
        address: Value,
        bytes: u32,
    },
    Write {
        address: Value,
        bytes: u32,
        data: Value,
    },
    Lookup(Call),
}
fn fits(off: E, size: u64, n: u32) -> E {
    lt(off, c(size.saturating_sub(n as u64 - 1)))
}
