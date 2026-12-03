//! Discharge the local JIT memory premises on a source segment's prestates.
use std::collections::{BTreeMap, BTreeSet};

use isla_lib::{
    bitvector::b129::B129,
    ir::{Def, Exp, Instr, Loc, Name, Symtab, Ty},
    smt::{Event, Solver, smtlib::bits64},
    source_loc::SourceLoc,
};
use serde::Serialize;

use super::{BPF_STACK, JitValidation, MemoryAccess, Term, aligned, context, eq, prove, term};
use crate::{
    equivalence::Query,
    relation::value_expr,
    whole_model::{Binding, State, Value, as_u64, local::MachineState, name, reg},
};

const TRACE: [(&str, Ty<Name>); 3] = [
    ("jit_trace_address", Ty::Bits(64)),
    ("jit_trace_width", Ty::I64),
    ("jit_trace_write", Ty::Bool),
];

/// Record access arguments at the call, before any Sail object or bounds tests.
pub(in crate::whole_model) fn install_access_trace(
    defs: &mut Vec<Def<Name, B129>>,
    symbols: &mut Symtab<'_>,
) -> Result<(), String> {
    let access = symbols
        .get("zaccess")
        .ok_or("missing Sail access function")?;
    let hook = TRACE.each_ref().map(|(label, _)| symbols.intern(label));
    let (args, body) = defs
        .iter_mut()
        .find_map(|def| match def {
            Def::Fn(id, args, body) if *id == access => Some((args, body)),
            _ => None,
        })
        .ok_or("missing Sail access body")?;
    if args.len() != 5 {
        return Err("unexpected Sail access signature".into());
    }
    for instr in body.iter_mut() {
        if let Instr::Jump(_, target, _) | Instr::Goto(target) = instr {
            *target += hook.len();
        }
    }
    body.splice(
        ..0,
        hook.into_iter()
            .zip(args)
            .map(|(dst, &mut src)| Instr::Copy(Loc::Id(dst), Exp::Id(src), SourceLoc::unknown())),
    );
    for (id, (_, ty)) in hook.into_iter().zip(TRACE) {
        defs.push(Def::Register(id, ty, Vec::new()));
    }
    Ok(())
}

#[derive(Debug, Serialize)]
pub struct CheckedAccess {
    pub segment_start: u64,
    pub pc: u64,
    pub address: String,
    pub width: u32,
    pub write: bool,
    pub object: JitObject,
    pub query_index: usize,
}

#[derive(Debug, Default, Serialize)]
pub struct JitMemory {
    pub checked_objects: BTreeMap<u64, BTreeSet<JitObject>>,
    pub failures: Vec<String>,
    pub queries: Vec<Query>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub sail_accesses: Vec<CheckedAccess>,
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

fn and(left: Term, right: Term) -> Term {
    Term::And(Box::new(left), Box::new(right))
}

fn range(addr: &Term, start: u64, last_start: u64) -> Term {
    and(
        Term::Bvuge(Box::new(addr.clone()), Box::new(bits64(start, 64))),
        Term::Bvule(Box::new(addr.clone()), Box::new(bits64(last_start, 64))),
    )
}

fn registers<'a>(shared: &State, state: &'a MachineState) -> Result<&'a [Value], String> {
    match reg(&state.frame, name(shared, "xdp_regs")?) {
        Some(Value::Vector(regs)) => Ok(regs),
        _ => Err("missing register state".into()),
    }
}

impl JitMemory {
    #[allow(clippy::too_many_arguments)]
    pub(in crate::whole_model) fn observe(
        &mut self,
        shared: &State,
        state: &MachineState,
        outcome: &Solver<B129>,
        binding: &Binding,
        pc: u64,
        segment_start: u64,
        jit: &JitValidation,
    ) {
        let purpose = format!("JIT segment {segment_start:#x} at PC {pc:#x}");
        let result: Result<(), String> = (|| {
            let index = jit
                .rules
                .binary_search_by_key(&pc, |rule| rule.ebpf_pc)
                .map_err(|_| "missing local JIT rule")?;
            let rule = &jit.rules[index];
            let regs = registers(shared, state)?;
            let frame_pointer = regs.get(10).ok_or("missing r10")?;
            if as_u64(frame_pointer) != Some(binding.stack_top) {
                let ctx = context();
                let mut solver = Solver::from_checkpoint(&ctx, state.checkpoint().clone());
                self.queries.push(prove(
                    shared,
                    &mut solver,
                    vec![(
                        "fixed source frame pointer",
                        eq(term(frame_pointer)?, bits64(binding.stack_top, 64)),
                    )],
                    format!("{purpose} source r10"),
                )?);
            }

            let prior_count = state
                .checkpoint()
                .trace()
                .as_ref()
                .map_or(0, |trace| trace.to_vec().len());
            let events = outcome.trace().to_vec();
            let delta = events
                .len()
                .checked_sub(prior_count)
                .ok_or("invalid Sail access trace prefix")?;
            let [address_reg, width_reg, write_reg] = TRACE
                .each_ref()
                .map(|(symbol, _)| shared.symtab.get(symbol).expect("installed trace register"));
            let arguments: Vec<_> = events[..delta]
                .iter()
                .rev()
                .enumerate()
                .filter_map(|(index, event)| match event {
                    Event::WriteReg(id, _, value)
                        if [address_reg, width_reg, write_reg].contains(id) =>
                    {
                        Some((index, *id, value))
                    }
                    _ => None,
                })
                .collect();
            match (arguments.as_slice(), rule.memory) {
                ([], None) => Ok(()),
                (
                    [
                        (before_call, a, address),
                        (_, w, Value::I64(width)),
                        (_, d, Value::Bool(write)),
                    ],
                    Some(access),
                ) if (*a, *w, *d) == (address_reg, width_reg, write_reg)
                    && (*width, *write) == (i64::from(access.width), access.write) =>
                {
                    let ctx = context();
                    let mut solver = Solver::from_checkpoint(&ctx, state.checkpoint().clone());
                    // Rebuild only the SMT suffix before access. In particular,
                    // the callee's object and bounds guards cannot prove themselves.
                    for event in events[..delta].iter().rev().take(*before_call) {
                        if matches!(event, Event::Smt(..)) {
                            solver.add_event((*event).clone());
                        }
                    }
                    let prestate = MemoryPrestate {
                        shared,
                        state,
                        regs,
                        binding,
                    };
                    let (object, query) = prestate.prove_access(
                        &mut solver,
                        access,
                        term(address)?,
                        rule.native_access_alignment,
                        &purpose,
                    )?;
                    self.checked_objects.entry(pc).or_default().insert(object);
                    self.sail_accesses.push(CheckedAccess {
                        segment_start,
                        pc,
                        address: value_expr(address)?,
                        width: access.width,
                        write: *write,
                        object,
                        query_index: self.queries.len(),
                    });
                    self.queries.push(query);
                    Ok(())
                }
                _ => Err(
                    "actual Sail access count, width or direction disagrees with the JIT rule"
                        .into(),
                ),
            }
        })();
        if let Err(detail) = result {
            self.failures.push(format!("{purpose}: {detail}"));
        }
    }
}

struct MemoryPrestate<'a, 'ir, 'state> {
    shared: &'a State<'ir>,
    state: &'a MachineState<'state>,
    regs: &'a [Value],
    binding: &'a Binding,
}

impl MemoryPrestate<'_, '_, '_> {
    fn prove_access(
        &self,
        solver: &mut Solver<B129>,
        access: MemoryAccess,
        addr: Term,
        alignment: u32,
        purpose: &str,
    ) -> Result<(JitObject, Query), String> {
        let binding = self.binding;
        let base = term(
            self.regs
                .get(access.base)
                .ok_or("invalid memory base register")?,
        )?;
        let width = u64::from(access.width);
        // Check the address equation and keep the entire access within one
        // object. The packet limit is the actual invocation length.
        let address_eq = eq(addr.clone(), access.address(self.regs)?);
        let rv32 = and(
            Term::Bvule(Box::new(base), Box::new(bits64(u32::MAX.into(), 64))),
            Term::Bvule(
                Box::new(addr.clone()),
                Box::new(bits64(u64::from(u32::MAX) - (width - 1), 64)),
            ),
        );
        let mut check = |region, object: JitObject| {
            let mut checks = vec![
                ("effective address", address_eq.clone()),
                ("RV32 address range", rv32.clone()),
                (object.description(), region),
            ];
            // Direct stack accesses are relocated and their native alignment
            // is proved in the local rule. Packet and context addresses agree.
            if access.base != 10 {
                checks.push(("native alignment", aligned(addr.clone(), alignment)));
            }
            prove(
                self.shared,
                solver,
                checks,
                format!("{purpose} memory premise for {}", object.description()),
            )
            .map(|query| (object, query))
        };
        if access.base == 10 {
            let stack = range(
                &addr,
                binding.stack_top - BPF_STACK,
                binding.stack_top - width,
            );
            return check(stack, JitObject::DataStack);
        }
        let len =
            term(reg(&self.state.frame, name(self.shared, "xdp_len")?).ok_or("missing length")?)?;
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
        let context = range(
            &addr,
            binding.ctx_base + if access.write { 8 } else { 0 },
            binding.ctx_base + 16 - width,
        );
        check(packet, JitObject::Packet).or_else(|packet_error| {
            check(context, JitObject::Context)
                .map_err(|context_error| format!("{packet_error}; {context_error}"))
        })
    }
}
