//! Discharge the local JIT memory premises on a source segment's prestates.
use std::collections::{BTreeMap, BTreeSet};

use isla_lib::smt::{Solver, smtlib::bits64};
use serde::Serialize;

use super::{BPF_STACK, MemoryAccess, Term, context, eq, prove, term};
use crate::{
    equivalence::Query,
    whole_model::{Binding, State, Value, as_u64, local::MachineState, name, reg},
};

fn and(left: Term, right: Term) -> Term {
    Term::And(Box::new(left), Box::new(right))
}

#[derive(Debug, Default, Serialize)]
pub struct JitMemory {
    pub checked_objects: BTreeMap<u64, BTreeSet<JitObject>>,
    pub failures: Vec<String>,
    pub queries: Vec<Query>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum JitObject {
    Context,
    Packet,
    DataStack,
}

impl JitObject {
    fn description(self) -> &'static str {
        match self {
            Self::Context => "context",
            Self::Packet => "actual packet",
            Self::DataStack => "512-byte data stack",
        }
    }
}

fn range(addr: &Term, start: u64, last_start: u64) -> Term {
    and(
        Term::Bvuge(Box::new(addr.clone()), Box::new(bits64(start, 64))),
        Term::Bvule(Box::new(addr.clone()), Box::new(bits64(last_start, 64))),
    )
}

impl JitMemory {
    /// Called before each unmodified Sail instruction in an entry or cut segment.
    pub(in crate::whole_model) fn check(
        &mut self,
        shared: &State,
        state: &MachineState,
        binding: &Binding,
        pc: u64,
        word: u64,
        segment: &str,
    ) {
        let result = (|| {
            let Some(Value::Vector(regs)) = reg(&state.frame, name(shared, "xdp_regs")?) else {
                return Err("missing register state".into());
            };
            let frame_pointer = regs.get(10).ok_or("missing r10")?;
            if as_u64(frame_pointer) != Some(binding.stack_top) {
                let context = context();
                self.queries.push(prove(
                    shared,
                    &mut Solver::from_checkpoint(&context, state.checkpoint.clone()),
                    vec![(
                        "fixed source frame pointer",
                        eq(term(frame_pointer)?, bits64(binding.stack_top, 64)),
                    )],
                    format!("JIT {segment} source r10 at PC {pc:#x}"),
                )?);
            }
            let Some(access) = MemoryAccess::decode(word) else {
                return Ok(None);
            };
            let ctx = context();
            let mut solver = Solver::from_checkpoint(&ctx, state.checkpoint.clone());
            if access.base != 10 && access.requires_stack() {
                return Err(
                    "split store through a non-r10 base requires an alias relocation proof".into(),
                );
            }
            let base = term(
                regs.get(access.base)
                    .ok_or("invalid memory base register")?,
            )?;
            let addr = access.address(regs)?;
            let width = u64::from(access.width);
            // These are complete half-open ranges, so no byte can wrap at either
            // end of an object. For packet accesses use the state's actual len.
            let stack = range(
                &addr,
                binding.stack_top - BPF_STACK,
                binding.stack_top - width,
            );
            let context = range(
                &addr,
                binding.ctx_base + if access.write { 8 } else { 0 },
                binding.ctx_base + 16 - width,
            );
            let len = term(reg(&state.frame, name(shared, "xdp_len")?).ok_or("missing length")?)?;
            let packet_end = Term::Bvadd(Box::new(bits64(binding.packet_base, 64)), Box::new(len));
            let packet = and(
                Term::Bvuge(
                    Box::new(addr.clone()),
                    Box::new(bits64(binding.packet_base, 64)),
                ),
                Term::Bvule(
                    Box::new(Term::Bvadd(
                        Box::new(addr.clone()),
                        Box::new(bits64(width, 64)),
                    )),
                    Box::new(packet_end),
                ),
            );
            let rv32 = and(
                Term::Bvule(Box::new(base), Box::new(bits64(u32::MAX.into(), 64))),
                Term::Bvule(
                    Box::new(addr),
                    Box::new(bits64(u64::from(u32::MAX) - (width - 1), 64)),
                ),
            );
            let mut check = |region, object: JitObject| {
                prove(
                    shared,
                    &mut solver,
                    vec![(object.description(), and(rv32.clone(), region))],
                    format!(
                        "JIT {segment} memory premise for {} at PC {pc:#x}",
                        object.description()
                    ),
                )
                .map(|query| Some((object, query)))
            };
            if access.base == 10 {
                check(stack, JitObject::DataStack)
            } else {
                check(packet, JitObject::Packet).or_else(|packet_error| {
                    check(context, JitObject::Context)
                        .map_err(|context_error| format!("{packet_error}; {context_error}"))
                })
            }
        })();
        match result {
            Ok(Some((object, query))) => {
                self.checked_objects.entry(pc).or_default().insert(object);
                self.queries.push(query);
            }
            Ok(None) => {}
            Err(detail) => self
                .failures
                .push(format!("{segment} PC {pc:#x}: {detail}")),
        }
    }
}
