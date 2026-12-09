//! Verify inductive cutpoints and unsigned lexicographic ranks over Sail steps.
use std::collections::{BTreeMap, BTreeSet};

use isla_lib::{
    bitvector::b129::B129,
    executor::{freeze_frame, unfreeze_frame},
    ir::Name,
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
        panic_detail, with_initial,
    },
    Evaluator, LocalInput, MachineState, Transfer,
};
use super::{SmtResult, Solver, SourceLoc, State, TaskState, Value, bv, name, reg, smt};

#[derive(Debug, Default, Serialize)]
pub struct Segment {
    pub finish_paths: usize,
    pub cut_paths: usize,
    pub max_finish_steps: usize,
    pub max_cut_steps: usize,
}

#[derive(Debug, Serialize)]
pub struct RankedProof {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub determinacy: Option<super::super::Determinacy>,
    pub max_machine_steps: String,
    pub entry_segment: Segment,
    pub cut_segments: BTreeMap<u64, Segment>,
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
    cuts: &BTreeMap<u64, Cut>,
    initial: MachineState<'a>,
    max_steps: usize,
    coverage: &mut Coverage,
    mut observe: impl FnMut(
        u64,
        &MachineState<'a>,
        &super::Frame<'a>,
        &Solver<B129>,
    ) -> Result<(), String>,
    mut at_cut: impl FnMut(u64, u64, &MachineState<'a>) -> Result<(), String>,
) -> Result<Segment, String> {
    let mut segment = Segment::default();
    let start = reg(&initial.frame, evaluator.pc)
        .and_then(super::as_u64)
        .ok_or("symbolic ranked segment start")?;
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
            |state, frame, outcome| observe(pc, state, frame, outcome),
        )?;
        if output.is_empty() {
            return Err(format!("no modeled successor at reachable PC {pc:#x}"));
        }
        coverage.pcs.insert(pc);
        for result in output {
            for event in result.observations {
                if !matches!(
                    event.kind.as_str(),
                    "packet_write" | "context_write" | "finish"
                ) {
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
                    if cuts.contains_key(&target) {
                        at_cut(pc, target, &state)?;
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

/// All values are unsigned 64-bit bitvectors. Narrow reads zero-extend.
#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Read {
    Constant(u64),
    Register(usize),
    Low32(usize),
    Stack { offset: usize, width: usize },
    Length,
    Add(Box<Read>, Box<Read>),
    Sub(Box<Read>, Box<Read>),
    Mul(Box<Read>, Box<Read>),
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Condition {
    Eq(Read, Read),
    Lt(Read, Read),
    Le(Read, Read),
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Cut {
    invariant: Vec<Condition>,
    rank: Vec<Read>,
}

/// Each cut is keyed by linked byte PC. Rank bounds apply at every cut.
#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RankedCertificate {
    cuts: BTreeMap<u64, Cut>,
    rank_bounds: Vec<u64>,
}

fn vector<'a>(shared: &State, state: &'a MachineState, ident: &str) -> Result<&'a [Value], String> {
    match reg(&state.frame, name(shared, ident)?) {
        Some(Value::Vector(values)) => Ok(values),
        _ => Err(format!("missing vector {ident}")),
    }
}

fn expr(value: &Value) -> Result<Term, String> {
    smt_value(value, SourceLoc::unknown()).map_err(|err| err.to_string())
}

impl Read {
    fn eval(&self, shared: &State, state: &MachineState) -> Result<Term, String> {
        let register = |idx| {
            let values = vector(shared, state, "xdp_regs")?;
            expr(
                values
                    .get(idx)
                    .ok_or("ranked certificate register out of range")?,
            )
        };
        Ok(match self {
            Self::Constant(value) => bits64(*value, 64),
            Self::Register(idx) => register(*idx)?,
            Self::Low32(idx) => Term::ZeroExtend(
                32,
                Box::new(Term::Extract(31, 0, Box::new(register(*idx)?))),
            ),
            Self::Stack { offset, width } => {
                if !matches!(width, 1 | 2 | 4 | 8) {
                    return Err("ranked certificate invalid stack read width".into());
                }
                let end = offset.checked_add(*width).ok_or("stack read overflow")?;
                let bytes = vector(shared, state, "xdp_stack")?
                    .get(*offset..end)
                    .ok_or("ranked certificate stack read out of range")?;
                let mut bytes = bytes.iter().rev().map(expr);
                let first = bytes.next().ok_or("empty stack read")??;
                let word = bytes.try_fold(first, |hi, lo| {
                    Ok::<_, String>(Term::Concat(Box::new(hi), Box::new(lo?)))
                })?;
                if *width == 8 {
                    word
                } else {
                    Term::ZeroExtend(64 - *width as u32 * 8, Box::new(word))
                }
            }
            Self::Length => {
                expr(reg(&state.frame, name(shared, "xdp_len")?).ok_or("missing packet length")?)?
            }
            Self::Add(a, b) => Term::Bvadd(
                Box::new(a.eval(shared, state)?),
                Box::new(b.eval(shared, state)?),
            ),
            Self::Sub(a, b) => Term::Bvsub(
                Box::new(a.eval(shared, state)?),
                Box::new(b.eval(shared, state)?),
            ),
            Self::Mul(a, b) => Term::Bvmul(
                Box::new(a.eval(shared, state)?),
                Box::new(b.eval(shared, state)?),
            ),
        })
    }
}

impl Cut {
    fn evaluate(
        &self,
        shared: &State,
        state: &MachineState,
        bounds: &[u64],
    ) -> Result<(Term, Vec<Term>), String> {
        let rank = self
            .rank
            .iter()
            .map(|term| term.eval(shared, state))
            .collect::<Result<Vec<_>, _>>()?;
        let mut invariant = Term::Bool(true);
        for predicate in &self.invariant {
            let (a, b, compare) = match predicate {
                Condition::Eq(a, b) => (a, b, Term::Eq as fn(_, _) -> _),
                Condition::Lt(a, b) => (a, b, Term::Bvult as fn(_, _) -> _),
                Condition::Le(a, b) => (a, b, Term::Bvule as fn(_, _) -> _),
            };
            invariant = and(
                invariant,
                compare(
                    Box::new(a.eval(shared, state)?),
                    Box::new(b.eval(shared, state)?),
                ),
            );
        }
        for (term, bound) in rank.iter().zip(bounds) {
            invariant = and(
                invariant,
                Term::Bvule(Box::new(term.clone()), Box::new(bits64(*bound, 64))),
            );
        }
        Ok((invariant, rank))
    }
}

fn and(a: Term, b: Term) -> Term {
    Term::And(Box::new(a), Box::new(b))
}

fn lex_decreases(after: Vec<Term>, before: Vec<Term>) -> Term {
    after
        .into_iter()
        .zip(before)
        .rev()
        .fold(Term::Bool(false), |tail, (a, b)| {
            let a = Box::new(a);
            let b = Box::new(b);
            Term::Or(
                Box::new(Term::Bvult(a.clone(), b.clone())),
                Box::new(and(Term::Eq(a, b), tail)),
            )
        })
}

const CUT_REGISTERS: [&str; 6] = [
    "xdp_pc",
    "xdp_len",
    "xdp_regs",
    "xdp_packet",
    "xdp_stack",
    "xdp_ctx_extra",
];

/// At a cut, every register is either generalized, reconstructed from the
/// logical state, or checked against its initialized value on every incoming
/// path. The actual upstream step executes for every segment.
struct UpstreamCut {
    mirrored: Vec<Name>,
    pc: Name,
    events: [Name; 2],
    instruction_word: Name,
    preserved: Vec<(Name, Option<Value>)>,
}

impl UpstreamCut {
    fn from_initial(shared: &State, initial: &MachineState) -> Result<Self, String> {
        let mirrored = (0..=10)
            .map(|index| name(shared, &format!("r{index}")))
            .collect::<Result<Vec<_>, _>>()?;
        let pc = name(shared, "PC")?;
        let events = [name(shared, "xdp_event")?, name(shared, "xdp_event2")?];
        let instruction_word = name(shared, "xdp_ebpf_word")?;
        let generalized = CUT_REGISTERS
            .iter()
            .map(|field| name(shared, field))
            .collect::<Result<Vec<_>, _>>()?;

        let mut preserved = Vec::new();
        for (&register, _) in initial.frame.regs() {
            if mirrored.contains(&register)
                || events.contains(&register)
                || register == instruction_word
                || generalized.contains(&register)
                || register == pc
            {
                continue;
            }
            let value = reg(&initial.frame, register).cloned();
            if value.as_ref().is_some_and(Value::is_symbolic) {
                return Err("upstream cut omits an initialized symbolic register".into());
            }
            preserved.push((register, value));
        }
        Ok(Self {
            mirrored,
            pc,
            events,
            instruction_word,
            preserved,
        })
    }

    fn assign<'a>(
        &self,
        state: &State<'a>,
        frame: &mut super::super::Frame<'a>,
        pc: u64,
        registers: &[Value],
        fresh: &mut impl FnMut(u32) -> Value,
    ) -> Result<(), String> {
        frame
            .regs_mut()
            .assign(self.pc, Value::I128(i128::from(pc / 8)), state);
        for (&dst, value) in self.mirrored.iter().zip(registers) {
            frame.regs_mut().assign(dst, value.clone(), state);
        }
        for event in self.events {
            let fields = [
                ("kind", 8),
                ("offset", 64),
                ("width", 8),
                ("value", 64),
                ("map_id", 64),
                ("key", 32),
            ]
            .into_iter()
            .map(|(field, width)| Ok((name(state, field)?, fresh(width))))
            .collect::<Result<_, String>>()?;
            frame.regs_mut().assign(event, Value::Struct(fields), state);
        }
        frame
            .regs_mut()
            .assign(self.instruction_word, fresh(64), state);
        Ok(())
    }

    fn check(&self, shared: &State, state: &MachineState, successor: u64) -> Result<(), String> {
        let registers = vector(shared, state, "xdp_regs")?;
        if reg(&state.frame, self.pc) != Some(&Value::I128(i128::from(successor / 8)))
            || self
                .mirrored
                .iter()
                .zip(registers)
                .any(|(&architectural, exported)| {
                    reg(&state.frame, architectural) != Some(exported)
                })
        {
            return Err(format!(
                "upstream architectural state disagrees at cut {successor:#x}"
            ));
        }
        if let Some((id, _)) = self
            .preserved
            .iter()
            .find(|(register, expected)| reg(&state.frame, *register) != expected.as_ref())
        {
            return Err(format!(
                "unrepresented upstream register {} changed at cut {successor:#x}",
                shared.symtab.to_str_demangled(*id)
            ));
        }
        Ok(())
    }
}

fn arbitrary_cut<'a>(
    shared: &State<'a>,
    initial: &MachineState<'a>,
    pc: u64,
    cut: &Cut,
    bounds: &[u64],
    capacity: usize,
    upstream: Option<&UpstreamCut>,
) -> Result<(MachineState<'a>, Vec<Term>), String> {
    let mut frame = unfreeze_frame(&freeze_frame(&initial.frame));
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::new(&ctx);
    let packet = super::super::vector::arbitrary_packet(&mut solver);
    let mut fresh =
        |width| Value::Symbolic(solver.declare_const(Ty::BitVec(width), SourceLoc::unknown()));
    let mut regs: Vec<_> = (0..32).map(|_| fresh(64)).collect();
    let mut stack: Vec<_> = (0..STACK_SIZE).map(|_| fresh(8)).collect();
    let mut length = fresh(64);
    // Materialize exact cut equalities so Sail uses concrete indices for
    // accesses through fixed pointers. Still assert every invariant below.
    for condition in &cut.invariant {
        let (read, value) = match condition {
            Condition::Eq(read, Read::Constant(value))
            | Condition::Eq(Read::Constant(value), read) => (read, *value),
            _ => continue,
        };
        match read {
            Read::Length => length = bv(value, 64),
            Read::Register(index) if *index < regs.len() => regs[*index] = bv(value, 64),
            Read::Stack { offset, width } if matches!(width, 1 | 2 | 4 | 8) => {
                if let Some(bytes) = offset
                    .checked_add(*width)
                    .and_then(|end| stack.get_mut(*offset..end))
                {
                    for (byte, value) in bytes.iter_mut().zip(value.to_le_bytes()) {
                        *byte = bv(u64::from(value), 8);
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(upstream) = upstream {
        upstream.assign(shared, &mut frame, pc, &regs, &mut fresh)?;
    }
    let generalized: [Value; CUT_REGISTERS.len()] = [
        bv(pc, 64),
        length,
        Value::Vector(regs),
        packet,
        Value::Vector(stack),
        Value::Vector(
            vec![bv(0, 8); 8]
                .into_iter()
                .chain((0..8).map(|_| fresh(8)))
                .collect(),
        ),
    ];
    for (ident, value) in CUT_REGISTERS.into_iter().zip(generalized) {
        frame.regs_mut().assign(name(shared, ident)?, value, shared);
    }
    let state = MachineState::new(frame, smt::checkpoint(&mut solver));
    let (claim, rank) = cut.evaluate(shared, &state, bounds)?;
    solver.assert(claim);
    solver.assert(Term::Bvule(
        Box::new(Read::Length.eval(shared, &state)?),
        Box::new(bits64(capacity as u64, 64)),
    ));
    if solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat {
        return Err(format!("cut invariant is not satisfiable at {pc:#x}"));
    }
    let state = MachineState::reachable(state.frame, smt::checkpoint(&mut solver));
    Ok((state, rank))
}

pub(crate) fn is_upstream_ebpf(ir: &str) -> bool {
    use sha2::{Digest, Sha256};
    const UPSTREAM_EBPF: &str = "db9736dfb473c87d55dc38d9d8ee3b5736fac4b1c725df194c592b781a20ebfe";
    format!("{:x}", Sha256::digest(ir.as_bytes())) == UPSTREAM_EBPF
}

/// Check all feasible paths over the original input domain and all inductive
/// cut segments using the reviewed model and the linked machine bytes.
pub fn prove_ranked_ebpf(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    layout: Option<&str>,
    limits: &Limits,
    certificate: &RankedCertificate,
) -> Result<RankedProof, String> {
    prove_ranked(ir, machine, binding, layout, limits, certificate, None)
}

/// Prove ranked execution with the memory requirements of the local rules
/// validated on this same source image and binding.
pub fn prove_ranked_ebpf_for_jit(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    layout: Option<&str>,
    limits: &Limits,
    certificate: &RankedCertificate,
    jit: &JitValidation,
) -> Result<RankedProof, String> {
    prove_ranked(ir, machine, binding, layout, limits, certificate, Some(jit))
}

fn prove_ranked(
    ir: &str,
    machine: &[u8],
    binding: &Binding,
    layout: Option<&str>,
    limits: &Limits,
    certificate: &RankedCertificate,
    jit: Option<&JitValidation>,
) -> Result<RankedProof, String> {
    use super::super::{image::Image, validate_binding};
    let upstream_model = is_upstream_ebpf(ir);
    let eligible_model = if upstream_model {
        jit.is_none()
    } else {
        super::super::is_reviewed_model(ir)
    };
    if limits.packet_capacity > MAX_PACKET_LENGTH
        || !eligible_model
        || !matches!(binding.isa, Isa::Ebpf)
        || binding.map.is_some()
        || binding.lookup_target.is_some()
        || limits.map.is_some()
        || !limits.parameters.is_empty()
    {
        return Err("ranked checker requires the reviewed model and a mapless eBPF binding".into());
    }
    let bounds = &certificate.rank_bounds;
    let cuts = &certificate.cuts;
    if !cuts.is_empty()
        && (bounds.is_empty() || cuts.values().any(|cut| cut.rank.len() != bounds.len()))
    {
        return Err("all cuts must have a common nonempty rank shape".into());
    }
    let rank_count = bounds
        .iter()
        .try_fold(1u128, |count, &bound| {
            count.checked_mul(u128::from(bound) + 1)
        })
        .ok_or("rank cardinality exceeds u128")?;
    validate_binding(binding, limits, machine.len())?;
    let image = Image::load_with_layout(machine, binding, layout, limits.map.as_ref())?;
    if cuts
        .keys()
        .any(|pc| *pc == image.entry || !image.instructions.contains_key(pc))
    {
        return Err("cuts must be internal linked instruction PCs".into());
    }
    std::panic::catch_unwind(|| {
        with_initial(
            ir,
            &image,
            binding,
            limits,
            None,
            if jit.is_some() {
                InitialMode::RankedJit
            } else {
                InitialMode::Ranked
            },
            |shared, _, isa, pc, initial, entry| {
                let mut evaluator = Evaluator {
                    shared,
                    image: &image,
                    isa,
                    pc,
                    packet: None,
                    events: [name(shared, "xdp_event")?, name(shared, "xdp_event2")?],
                    task: TaskState::new(),
                    remaining_expansions: limits.max_paths,
                };
                let upstream = upstream_model
                    .then(|| UpstreamCut::from_initial(shared, &initial))
                    .transpose()?;
                let template = MachineState::new(
                    unfreeze_frame(&freeze_frame(&initial.frame)),
                    initial.checkpoint.clone(),
                );
                let mut coverage = Coverage::default();
                let mut queries = Vec::new();
                let mut jit_memory = jit.map(|_| JitMemory::default());
                let mut determinacy = entry.map(|total_initializer| super::super::Determinacy {
                    total_initializer,
                    segments: BTreeMap::new(),
                });
                if upstream_model && determinacy.is_none() {
                    return Err("missing upstream initializer coverage".into());
                }
                let mut observe = |start,
                                   pc,
                                   state: &MachineState<'_>,
                                   frame: &super::Frame<'_>,
                                   outcome: &Solver<B129>| {
                    if let Some(proof) = &mut determinacy {
                        super::super::determinacy::check(
                            shared,
                            super::super::determinacy::state_symbols(shared, &state.frame)?,
                            &super::fresh_domains::sat_prefix(&state.checkpoint),
                            &outcome.trace().to_vec(),
                            frame,
                        )
                        .map_err(|err| format!("determinacy from {start:#x} at {pc:#x}: {err}"))?;
                        *proof
                            .segments
                            .entry(start)
                            .or_default()
                            .entry(pc)
                            .or_default() += 1;
                    }
                    if let (Some(memory), Some(jit)) = (&mut jit_memory, jit) {
                        memory.observe(shared, state, outcome, binding, pc, start, jit);
                    }
                    Ok(())
                };
                let entry_segment = walk(
                    &mut evaluator,
                    cuts,
                    initial,
                    limits.max_steps,
                    &mut coverage,
                    |pc, state, frame, outcome| observe(image.entry, pc, state, frame, outcome),
                    |from, to, state| {
                        if let Some(upstream) = &upstream {
                            upstream.check(shared, state, to)?;
                        }
                        let (claim, _) = cuts[&to].evaluate(shared, state, bounds)?;
                        queries.push(prove(
                            shared,
                            state,
                            claim,
                            from,
                            &format!("establish cut {to:#x}"),
                        )?);
                        Ok(())
                    },
                )?;
                let mut cut_segments = BTreeMap::new();
                for (&start, cut) in cuts {
                    let (state, rank) = arbitrary_cut(
                        shared,
                        &template,
                        start,
                        cut,
                        bounds,
                        limits.packet_capacity,
                        upstream.as_ref(),
                    )?;
                    let segment = walk(
                        &mut evaluator,
                        cuts,
                        state,
                        limits.max_steps,
                        &mut coverage,
                        |pc, state, frame, outcome| observe(start, pc, state, frame, outcome),
                        |from, to, state| {
                            if let Some(upstream) = &upstream {
                                upstream.check(shared, state, to)?;
                            }
                            let (invariant, next_rank) =
                                cuts[&to].evaluate(shared, state, bounds)?;
                            let claim = and(invariant, lex_decreases(next_rank, rank.clone()));
                            queries.push(prove(
                                shared,
                                state,
                                claim,
                                from,
                                &format!("preserve cut {to:#x} and decrease rank from {start:#x}"),
                            )?);
                            Ok(())
                        },
                    )?;
                    cut_segments.insert(start, segment);
                }
                let longest_cut_segment = cut_segments
                    .values()
                    .map(|seg| seg.max_cut_steps.max(seg.max_finish_steps))
                    .max()
                    .unwrap_or(0);
                let bound = rank_count
                    .checked_mul(longest_cut_segment as u128)
                    .and_then(|steps| {
                        steps.checked_add(
                            entry_segment
                                .max_cut_steps
                                .max(entry_segment.max_finish_steps)
                                as u128,
                        )
                    })
                    .ok_or("step bound exceeds u128")?;
                Ok(RankedProof {
                    determinacy,
                    max_machine_steps: bound.to_string(),
                    entry_segment,
                    cut_segments,
                    queries,
                    jit_memory,
                    modeled_pcs: coverage.pcs,
                    modeled_edges: coverage.edges,
                    observations: coverage.events,
                    logical_packet_capacity: limits.packet_capacity,
                    modeled_packet_prefix: MAX_PACKET_LENGTH,
                })
            },
        )
    })
    .map_err(panic_detail)?
    .map(|(proof, _)| proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranked_entry_preserves_equal_reads_at_a_symbolic_packet_index() {
        let mut words = [
            0x0000_0000_0000_1261u64, // w2 = *(u32 *)(r1 + 0)
            0x0000_0000_0004_1161,    // w1 = *(u32 *)(r1 + 4)
            0x0000_0000_0000_23bf,    // r3 = r2
            0x0000_0100_0000_0307,    // r3 += 256
            0x0000_0000_0005_132d,    // if r3 > r1 goto slot 10
            0x0000_0000_0000_2371,    // w3 = *(u8 *)(r2 + 0)
            0x0000_0000_0000_320f,    // r2 += r3
            0x0000_0000_0000_2071,    // w0 = *(u8 *)(r2 + 0)
            0x0000_0000_0000_2471,    // w4 = *(u8 *)(r2 + 0)
            0x0000_0000_0001_405e,    // if w0 != w4 goto slot 11
            0x95,                     // exit
            0x0000_0000_0100_2071,    // w0 = *(u8 *)(r2 + 256)
            0x95,                     // exit
        ];
        let layout = r#"{
            "schema":"libbpf-mcu.portable-image.v1","program":"test","mode":"ebpf",
            "base":0,"entry_offset":0,"alignment":8,"maps":[],"fixups":[],
            "regions":[{"name":"xdp","kind":"code","offset":0,"size":104,"alignment":8}]
        }"#;
        let certificate = RankedCertificate {
            cuts: BTreeMap::new(),
            rank_bounds: Vec::new(),
        };
        let binding = Binding::new(Isa::Ebpf, "0".into());
        let check = |words: &[u64]| {
            let bytes: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
            prove_ranked_ebpf(
                include_str!("../../model/xdp.ir"),
                &bytes,
                &binding,
                Some(layout),
                &Limits {
                    packet_capacity: 256,
                    ..Limits::default()
                },
                &certificate,
            )
        };
        let proof = check(&words).unwrap();
        assert_eq!(proof.entry_segment.finish_paths, 2);
        assert!(!proof.modeled_pcs.contains(&88));
        words[9] = 0x0000_0000_0001_401e; // if w0 == w4 goto slot 11
        assert!(
            check(&words)
                .unwrap_err()
                .contains("runtime_packet_bounds at PC 0x58")
        );
    }

    #[test]
    fn packet_array_preserves_ordered_sail_observations() {
        use crate::whole_model::{image::Image, vector::arbitrary_packet};
        use std::{
            io::Write,
            process::{Command, Stdio},
        };

        let words = [
            0x0000_0011_0000_0672u64, // *(u8 *)(r6 + 0) = 0x11
            0x0000_0022_0000_0672,    // *(u8 *)(r6 + 0) = 0x22
            0x0000_0000_0000_6071,    // w0 = *(u8 *)(r6 + 0)
            0x0000_0000_0001_0673,    // *(u8 *)(r6 + 1) = w0
            0x0000_0000_0002_6071,    // w0 = *(u8 *)(r6 + 2)
            0x95,                     // exit
        ];
        let bytes: Vec<_> = words.into_iter().flat_map(u64::to_le_bytes).collect();
        let layout = r#"{
            "schema":"libbpf-mcu.portable-image.v1","program":"test","mode":"ebpf",
            "base":0,"entry_offset":0,"alignment":8,"maps":[],"fixups":[],
            "regions":[{"name":"xdp","kind":"code","offset":0,"size":48,"alignment":8}]
        }"#;
        let binding = Binding::new(Isa::Ebpf, "0".into());
        let image = Image::load_with_layout(&bytes, &binding, Some(layout), None).unwrap();
        let limits = Limits {
            packet_capacity: MAX_PACKET_LENGTH,
            ..Limits::default()
        };
        with_initial(
            include_str!("../../model/xdp.ir"),
            &image,
            &binding,
            &limits,
            None,
            InitialMode::Ranked,
            |shared, _, isa, pc, mut state, _| {
                let loc = SourceLoc::unknown();
                let ctx = smt::Context::new(smt::Config::new());
                let mut solver = Solver::new(&ctx);
                let packet = arbitrary_packet(&mut solver);
                let offset = solver.declare_const(Ty::BitVec(64), loc);
                solver.assert(Term::Bvule(
                    Box::new(Term::Var(offset)),
                    Box::new(bits64(MAX_PACKET_LENGTH as u64 - 3, 64)),
                ));
                let addr = solver.define_const(
                    Term::Bvadd(
                        Box::new(bits64(binding.packet_base, 64)),
                        Box::new(Term::Var(offset)),
                    ),
                    loc,
                );
                let mut regs = vector(shared, &state, "xdp_regs")?.to_vec();
                regs[6] = Value::Symbolic(addr);
                for (ident, value) in [
                    ("xdp_packet", packet.clone()),
                    ("xdp_regs", Value::Vector(regs)),
                    ("xdp_len", bv(MAX_PACKET_LENGTH as u64, 64)),
                ] {
                    state
                        .frame
                        .regs_mut()
                        .assign(name(shared, ident)?, value, shared);
                }
                let state = MachineState::new(state.frame, smt::checkpoint(&mut solver));
                let mut evaluator = Evaluator {
                    shared,
                    image: &image,
                    isa,
                    pc,
                    packet: None,
                    events: [name(shared, "xdp_event")?, name(shared, "xdp_event2")?],
                    task: TaskState::new(),
                    remaining_expansions: 16,
                };
                let mut outputs = evaluator.node(
                    &[0, 8, 16, 24, 32, 40],
                    LocalInput {
                        state,
                        remaining_steps: 6,
                    },
                )?;
                assert_eq!(outputs.len(), 1);
                let output = outputs.pop().unwrap();
                let Transfer::Terminate { checkpoint, .. } = output.transfer else {
                    panic!("Sail did not reach exit");
                };
                let [first, second, third, finish] = output.observations.as_slice() else {
                    panic!("unexpected Sail observations: {:?}", output.observations);
                };
                for event in [first, second, third] {
                    assert_eq!(event.kind, "packet_write");
                    assert_eq!(event.fields["width"], "#x01");
                }
                assert_eq!(finish.kind, "finish");
                let expected = format!(
                    "(and (= {} v{offset}) (= {} #x0000000000000011)
                          (= {} v{offset}) (= {} #x0000000000000022)
                          (= {} (bvadd v{offset} (_ bv1 64))) (= {} #x0000000000000022)
                          (= {} ((_ zero_extend 56)
                            (select {} ((_ zero_extend 64) (bvadd v{offset} (_ bv2 64)))))))",
                    first.fields["offset"],
                    first.fields["value"],
                    second.fields["offset"],
                    second.fields["value"],
                    third.fields["offset"],
                    third.fields["value"],
                    finish.fields["action"],
                    relation::value_expr(&packet)?,
                );
                let solver = Solver::from_checkpoint(&ctx, checkpoint);
                let trace =
                    relation::capture(shared, &solver, &Default::default(), &Default::default())?;
                let mut z3 = Command::new("z3")
                    .args(["-in", "-smt2"])
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .spawn()
                    .unwrap();
                writeln!(
                    z3.stdin.take().unwrap(),
                    "{}(assert {})\n(assert (not {expected}))\n(check-sat)",
                    trace.smtlib,
                    trace.predicate
                )
                .unwrap();
                let result = z3.wait_with_output().unwrap();
                assert_eq!(String::from_utf8_lossy(&result.stdout).trim(), "unsat");
                assert!(result.status.success());
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn checks_rank_across_two_cuts_and_rejects_missing_progress() {
        let mut words = [
            0xb4u64,               // w0 = 0
            0x0000_0001_0000_0004, // w0 += 1
            0x0000_0003_fffe_00a6, // if w0 < 3 goto slot 1
            0x95,                  // exit
        ];
        let layout = r#"{
            "schema":"libbpf-mcu.portable-image.v1","program":"test","mode":"ebpf",
            "base":0,"entry_offset":0,"alignment":8,"maps":[],"fixups":[],
            "regions":[{"name":"xdp","kind":"code","offset":0,"size":32,"alignment":8}]
        }"#;
        let candidate = serde_json::json!({
            "rank_bounds": [6],
            "cuts": {
                "8": {
                    "invariant": [{"lt": [{"low32": 0}, {"constant": 3}]}],
                    "rank": [{"sub": [{"constant": 6}, {"mul": [{"low32": 0}, {"constant": 2}]}]}]
                },
                "16": {
                    "invariant": [
                        {"le": [{"constant": 1}, {"low32": 0}]},
                        {"le": [{"low32": 0}, {"constant": 3}]}
                    ],
                    "rank": [{"sub": [{"constant": 7}, {"mul": [{"low32": 0}, {"constant": 2}]}]}]
                }
            }
        });
        let binding = Binding::new(Isa::Ebpf, "0".into());
        let check = |words: &[u64], candidate| {
            let certificate = serde_json::from_value(candidate).unwrap();
            let bytes: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
            prove_ranked_ebpf(
                include_str!("../../model/xdp.ir"),
                &bytes,
                &binding,
                Some(layout),
                &Limits {
                    packet_capacity: 16,
                    ..Limits::default()
                },
                &certificate,
            )
        };
        let proof = check(&words, candidate.clone()).unwrap();
        assert_eq!(proof.cut_segments.len(), 2);
        assert_eq!(proof.queries.len(), 3);
        assert_eq!(proof.observations, BTreeSet::from(["finish".into()]));
        let mut wrong_stride = candidate.clone();
        wrong_stride["cuts"]["16"]["rank"][0]["sub"][1]["mul"][1]["constant"] = 1.into();
        assert!(
            check(&words, wrong_stride)
                .unwrap_err()
                .contains("decrease rank")
        );
        words[1] = 4;
        assert!(
            check(&words, candidate)
                .unwrap_err()
                .contains("decrease rank")
        );
    }
}
