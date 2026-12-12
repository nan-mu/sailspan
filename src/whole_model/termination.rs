//! Check a single loop cut against the linked image's actual Sail transitions.
//! The checker executes the entry and inductive segments symbolically. It
//! rejects any other reachable cycle or unmodeled step.
use std::collections::BTreeSet;

use isla_lib::{
    bitvector::b129::B129,
    executor::{freeze_frame, unfreeze_frame},
    primop_util::smt_value,
    smt::{
        Sym,
        smtlib::{Exp, Ty, bits64},
    },
};
use serde::{Deserialize, Serialize};

use crate::{equivalence::Query, relation};

use super::{
    super::{
        Binding, InitialMode, Isa, JitMemory, JitValidation, Limits, MAX_PACKET_LENGTH, STACK_SIZE,
        checked_image, panic_detail, with_initial,
    },
    Evaluator, LocalInput, MachineState, Transfer,
};
use super::{SmtResult, Solver, SourceLoc, State, TaskState, Value, bv, name, reg, smt};

/// Candidate cut invariant. All fields must be proved at every incoming edge.
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LoopInvariant {
    pub header_pc: u64,
    pub counter_register: usize,
    pub limit_register: usize,
    pub max_iterations: u32,
    pub packet_length: u64,
    pub packet_register: usize,
}

#[derive(Debug, Default, Serialize)]
pub struct Segment {
    pub finish_paths: usize,
    pub cut_paths: usize,
    pub max_finish_steps: usize,
    pub max_cut_steps: usize,
}

#[derive(Debug, Serialize)]
pub struct Termination {
    pub max_machine_steps: u64,
    pub entry_segment: Segment,
    pub loop_segment: Segment,
    pub modeled_pcs: BTreeSet<u64>,
    pub modeled_edges: BTreeSet<(u64, u64)>,
    pub observations: BTreeSet<String>,
    pub logical_packet_capacity: usize,
    pub modeled_packet_prefix: usize,
    pub queries: Vec<Query>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub jit_memory: Option<JitMemory>,
}

type Term = Exp<Sym>;

fn and(left: Term, right: Term) -> Term {
    Term::And(Box::new(left), Box::new(right))
}

fn invariant(
    shared: &State,
    state: &MachineState,
    binding: &Binding,
    hint: &LoopInvariant,
) -> Result<(Term, Term), String> {
    let loc = SourceLoc::unknown();
    let vector = reg(&state.frame, name(shared, "xdp_regs")?);
    let Some(Value::Vector(regs)) = vector else {
        return Err("missing register state at loop cut".into());
    };
    let expr = |value| smt_value(value, loc).map_err(|error| error.to_string());
    let counter = expr(&regs[hint.counter_register])?;
    let bound = expr(&regs[hint.limit_register])?;
    let len = reg(&state.frame, name(shared, "xdp_len")?).ok_or("missing packet length")?;
    let eq = |left, right| Term::Eq(Box::new(left), Box::new(right));
    Ok((
        [
            Term::Bvult(Box::new(counter.clone()), Box::new(bound.clone())),
            Term::Bvule(
                Box::new(bound),
                Box::new(bits64(hint.max_iterations.into(), 64)),
            ),
            eq(expr(len)?, bits64(hint.packet_length, 64)),
            eq(
                expr(&regs[hint.packet_register])?,
                bits64(binding.packet_base, 64),
            ),
            eq(expr(&regs[10])?, bits64(binding.stack_top, 64)),
        ]
        .into_iter()
        .fold(Term::Bool(true), and),
        counter,
    ))
}

fn prove(
    shared: &State,
    state: &MachineState,
    claim: Term,
    pc: u64,
    purpose: &str,
) -> Result<Query, String> {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, state.checkpoint.clone());
    solver.assert(Term::Not(Box::new(claim)));
    match solver.check_sat(SourceLoc::unknown()) {
        SmtResult::Unsat => {
            let relation =
                relation::capture(shared, &solver, &Default::default(), &Default::default())?;
            Ok(Query {
                purpose: format!("{purpose} at PC {pc:#x}"),
                smtlib: format!(
                    "{}(assert {})\n(check-sat)\n",
                    relation.smtlib, relation.predicate
                ),
                result: "unsat".into(),
            })
        }
        outcome => Err(format!("{purpose} failed at PC {pc:#x}: {outcome:?}")),
    }
}

#[derive(Default)]
struct Coverage {
    pcs: BTreeSet<u64>,
    edges: BTreeSet<(u64, u64)>,
    events: BTreeSet<String>,
}

fn walk<'a>(
    evaluator: &mut Evaluator<'a, '_>,
    cut: u64,
    initial: MachineState<'a>,
    max_steps: usize,
    coverage: &mut Coverage,
    mut observe: impl FnMut(u64, &MachineState<'a>, &Solver<B129>),
    mut at_cut: impl FnMut(u64, &MachineState<'a>) -> Result<(), String>,
) -> Result<Segment, String> {
    let mut segment = Segment::default();
    let start = reg(&initial.frame, evaluator.pc)
        .and_then(super::as_u64)
        .ok_or("symbolic segment start PC")?;
    let mut pending = vec![(start, initial, BTreeSet::new())];
    while let Some((pc, state, mut trail)) = pending.pop() {
        if !trail.insert(pc) {
            return Err(format!("reachable cycle without a cut at PC {pc:#x}"));
        }
        let inst = evaluator
            .image
            .instructions
            .get(&pc)
            .ok_or_else(|| format!("no linked instruction at reachable PC {pc:#x}"))?;
        if inst.word & 0xf7 == 0x85 {
            return Err(format!(
                "call outside the certificate semantics at PC {pc:#x}"
            ));
        }
        let steps = trail.len();
        let output = evaluator.instruction_observed(
            pc,
            LocalInput {
                state,
                remaining_steps: max_steps.saturating_sub(steps - 1),
            },
            |state, outcome| {
                observe(pc, state, outcome);
                Ok(())
            },
        )?;
        if output.is_empty() {
            return Err(format!("no modeled successor at reachable PC {pc:#x}"));
        }
        coverage.pcs.insert(pc);
        for result in output {
            for event in result.observations {
                if !matches!(event.kind.as_str(), "packet_write" | "finish") {
                    return Err(format!("{} at PC {pc:#x}", event.kind));
                }
                coverage.events.insert(event.kind);
            }
            match result.transfer {
                Transfer::Continue {
                    state,
                    target: Some(target),
                } => {
                    coverage.edges.insert((pc, target));
                    if target == cut {
                        at_cut(pc, &state)?;
                        segment.cut_paths += 1;
                        segment.max_cut_steps = segment.max_cut_steps.max(steps);
                    } else {
                        pending.push((target, *state, trail.clone()));
                    }
                }
                Transfer::Terminate { .. } => {
                    segment.finish_paths += 1;
                    segment.max_finish_steps = segment.max_finish_steps.max(steps);
                }
                Transfer::Continue { target: None, .. } => {
                    return Err(format!("symbolic successor PC at {pc:#x}"));
                }
                Transfer::Unresolved { detail, .. } => {
                    return Err(format!("PC {pc:#x}: {detail}"));
                }
            }
        }
    }
    Ok(segment)
}

fn arbitrary_cut<'a>(
    evaluator: &Evaluator<'a, '_>,
    initial: &MachineState<'a>,
    binding: &Binding,
    hint: &LoopInvariant,
) -> Result<(MachineState<'a>, Term), String> {
    let shared = evaluator.shared;
    let mut frame = unfreeze_frame(&freeze_frame(&initial.frame));
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let mut fresh = |width| Value::Symbolic(solver.declare_const(Ty::BitVec(width), loc));
    let mut regs: Vec<_> = (0..32).map(|_| fresh(64)).collect();
    regs[hint.packet_register] = bv(binding.packet_base, 64);
    regs[10] = bv(binding.stack_top, 64);
    for (ident, value) in [
        ("xdp_pc", bv(hint.header_pc, 64)),
        ("xdp_len", bv(hint.packet_length, 64)),
        ("xdp_regs", Value::Vector(regs)),
        (
            "xdp_packet",
            Value::Vector((0..MAX_PACKET_LENGTH).map(|_| fresh(8)).collect()),
        ),
        (
            "xdp_stack",
            Value::Vector((0..STACK_SIZE).map(|_| fresh(8)).collect()),
        ),
        (
            "xdp_ctx_extra",
            Value::Vector((0..16).map(|_| fresh(8)).collect()),
        ),
    ] {
        frame.regs_mut().assign(name(shared, ident)?, value, shared);
    }
    let state = MachineState::new(frame, smt::checkpoint(&mut solver));
    let (claim, initial_counter) = invariant(shared, &state, binding, hint)?;
    solver.assert(claim);
    let state = MachineState::new(state.frame, smt::checkpoint(&mut solver));
    Ok((state, initial_counter))
}

/// Derive an upper bound for every modeled run with length up to the logical
/// capacity. All input data remains symbolic, and every reached operation
/// must complete under the reviewed Sail transition.
pub fn prove_ebpf_termination(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    layout: Option<&str>,
    limits: &Limits,
    hint: &LoopInvariant,
) -> Result<Termination, String> {
    prove_termination(ir, machine, binding, layout, limits, hint, None)
}

pub fn prove_ebpf_termination_for_jit(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    layout: Option<&str>,
    limits: &Limits,
    hint: &LoopInvariant,
    jit: &JitValidation,
) -> Result<Termination, String> {
    prove_termination(ir, machine, binding, layout, limits, hint, Some(jit))
}

fn prove_termination(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    layout: Option<&str>,
    limits: &Limits,
    hint: &LoopInvariant,
    jit: Option<&JitValidation>,
) -> Result<Termination, String> {
    if !super::super::is_reviewed_model(ir) {
        return Err("termination checker requires the reviewed XDP model".into());
    }
    if !matches!(binding.isa, Isa::Ebpf)
        || binding.code_base != 0
        || binding.map.is_some()
        || binding.lookup_target.is_some()
        || limits.map.is_some()
        || !limits.parameters.is_empty()
    {
        return Err("termination checker requires a base-zero mapless eBPF binding".into());
    }
    let packet_end = binding
        .packet_base
        .checked_add(limits.packet_capacity as u64);
    if limits.packet_capacity > MAX_PACKET_LENGTH
        || !packet_end.is_some_and(|end| u32::try_from(end).is_ok())
        || hint.packet_length > limits.packet_capacity as u64
        || hint.max_iterations == 0
    {
        return Err("invalid packet extent or loop bound".into());
    }
    let registers = [
        hint.counter_register,
        hint.limit_register,
        hint.packet_register,
    ];
    if registers.iter().any(|&reg| reg >= 10)
        || registers.into_iter().collect::<BTreeSet<_>>().len() != 3
    {
        return Err("loop invariant requires distinct registers below r10".into());
    }
    let image = checked_image(machine, binding, limits, layout)?;
    if image.rodata.is_some()
        || image.entry == hint.header_pc
        || !image.instructions.contains_key(&hint.header_pc)
    {
        return Err("loop cut requires an internal instruction and no read-only data".into());
    }
    std::panic::catch_unwind(|| {
        with_initial(
            ir,
            &image,
            binding,
            limits,
            None,
            if jit.is_some() {
                InitialMode::VectorJit
            } else {
                InitialMode::Vector
            },
            |shared, _, isa, pc, initial| {
                let mut evaluator = Evaluator {
                    shared,
                    image: &image,
                    isa,
                    pc,
                    packet: None,
                    inference_interface: None,
                    events: Some([name(shared, "xdp_event")?, name(shared, "xdp_event2")?]),
                    task: TaskState::new(),
                    remaining_expansions: limits.max_paths,
                };
                let (loop_state, initial_counter) =
                    arbitrary_cut(&evaluator, &initial, binding, hint)?;
                let mut coverage = Coverage::default();
                let mut queries = Vec::new();
                let mut jit_memory = jit.map(|_| JitMemory::default());
                let mut observe = |start, pc, state: &MachineState<'_>, outcome: &Solver<B129>| {
                    if let (Some(memory), Some(jit)) = (&mut jit_memory, jit) {
                        memory.observe(shared, state, outcome, binding, pc, start, jit);
                    }
                };
                let entry_segment = walk(
                    &mut evaluator,
                    hint.header_pc,
                    initial,
                    limits.max_steps,
                    &mut coverage,
                    |pc, state, outcome| observe(image.entry, pc, state, outcome),
                    |pc, state| {
                        let (claim, counter) = invariant(shared, state, binding, hint)?;
                        queries.push(prove(
                            shared,
                            state,
                            and(claim, Term::Eq(Box::new(counter), Box::new(bits64(0, 64)))),
                            pc,
                            "loop entry invariant and zero initialization",
                        )?);
                        Ok(())
                    },
                )?;
                if entry_segment.cut_paths == 0 {
                    return Err("loop cut was never reached".into());
                }
                let loop_segment = walk(
                    &mut evaluator,
                    hint.header_pc,
                    loop_state,
                    limits.max_steps,
                    &mut coverage,
                    |pc, state, outcome| observe(hint.header_pc, pc, state, outcome),
                    |pc, state| {
                        let (claim, counter) = invariant(shared, state, binding, hint)?;
                        queries.push(prove(
                            shared,
                            state,
                            and(
                                claim,
                                Term::Bvult(Box::new(initial_counter.clone()), Box::new(counter)),
                            ),
                            pc,
                            "back edge invariant preservation and rank decrease",
                        )?);
                        Ok(())
                    },
                )?;
                if loop_segment.finish_paths == 0 {
                    return Err("no modeled loop-segment exit".into());
                }
                // The natural-valued rank is max_iterations - counter. Each cut
                // strictly decreases it and its minimum at the header is one.
                let with_loop = (loop_segment.max_cut_steps as u64)
                    .checked_mul(u64::from(hint.max_iterations - 1))
                    .and_then(|n| n.checked_add(entry_segment.max_cut_steps as u64))
                    .and_then(|n| n.checked_add(loop_segment.max_finish_steps as u64))
                    .ok_or("machine step bound overflows")?;
                Ok(Termination {
                    max_machine_steps: with_loop.max(entry_segment.max_finish_steps as u64),
                    entry_segment,
                    loop_segment,
                    modeled_pcs: coverage.pcs,
                    modeled_edges: coverage.edges,
                    observations: coverage.events,
                    logical_packet_capacity: limits.packet_capacity,
                    modeled_packet_prefix: MAX_PACKET_LENGTH,
                    queries,
                    jit_memory,
                })
            },
        )
        .map(|(proof, _)| proof)
    })
    .map_err(panic_detail)?
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_a_cut_without_progress_and_an_access_beyond_backing_memory() {
        let mut words = [
            0x0000_0000_0000_13bfu64, // r3 = r1
            0x0000_0000_0000_3261,    // r2 = *(u32 *)(r3 + 0)
            0x0000_0000_0004_1161,    // r1 = *(u32 *)(r1 + 4)
            0x0000_2042_0000_0207,    // r2 += 8258
            0x0000_0000_0006_122d,    // if r2 > r1 goto exit
            0x0000_0000_0000_3261,    // r2 = *(u32 *)(r3 + 0)
            0x0000_0000_0000_06b4,    // w6 = 0
            0x0000_0004_0000_05b4,    // w5 = 4
            0x0000_0000_0000_2071,    // w0 = *(u8 *)(r2 + 0)
            0x0000_0001_0000_0604,    // w6 += 1
            0x0000_0000_fffd_56ae,    // if w6 < w5 goto slot 8
            0x95,                     // exit
        ];
        let binding = Binding {
            packet_base: 0x20000,
            ..Binding::new(Isa::Ebpf, "0".into())
        };
        let limits = Limits {
            packet_capacity: 8258,
            ..Limits::default()
        };
        let hint = LoopInvariant {
            header_pc: 64,
            counter_register: 6,
            limit_register: 5,
            max_iterations: 4,
            packet_length: 8258,
            packet_register: 2,
        };
        let layout = r#"{
            "schema":"libbpf-mcu.portable-image.v1","program":"test","mode":"ebpf",
            "base":0,"entry_offset":0,"alignment":8,"maps":[],"fixups":[],
            "regions":[{"name":"xdp","kind":"code","offset":0,"size":96,"alignment":8}]
        }"#;
        let check = |words: &[u64]| {
            let bytes: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
            prove_ebpf_termination(
                include_str!("../../model/xdp.ir"),
                &bytes,
                &binding,
                Some(layout),
                &limits,
                &hint,
            )
        };
        let proof = check(&words).unwrap();
        assert_eq!(proof.max_machine_steps, 21);
        words[9] &= u64::from(u32::MAX);
        assert!(check(&words).unwrap_err().contains("rank decrease"));
        words[8] |= 8258 << 16;
        assert!(
            check(&words)
                .unwrap_err()
                .contains("unsupported Sail operation")
        );
    }
}
