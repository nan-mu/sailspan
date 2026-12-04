//! Local translation validation for the mapless libbpf-mcu RV32 ABI.
//! Candidate boundaries select bytes. Both sides' transitions come from Jib.
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use isla_lib::{
    bitvector::b129::B129,
    executor::{Frame as FrozenFrame, TaskState, freeze_frame, unfreeze_frame},
    init::initialize_architecture,
    ir::{
        AssertionMode, Def, ExitCause, Exp as IrExp, IRTypeInfo, Instr, Loc, Name, RETURN, Symtab,
        Ty, Val,
    },
    ir_lexer::new_ir_lexer,
    ir_parser::IrParser,
    smt::{
        self, Checkpoint, SmtResult, Solver, Sym,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use serde::Serialize;

use super::{
    Binding, Frame, Isa, Limits, State, Value, as_u64, bv,
    image::{Image, Instruction},
    name, reg,
};
use crate::{
    equivalence::Query,
    model::{call_model, local_config, panic_detail},
    relation::{self, value_smt},
};

mod access_lemma;

mod memory;
pub use memory::JitMemory;
pub(super) use memory::install_access_trace;

const RETURN_ADDRESS: u64 = 0xffff_ffff;
const MAX_FRAGMENT_STEPS: usize = 128;
const FRAME: u64 = 592;
pub(super) const BPF_STACK: u64 = 512;
const SAVED: [usize; 9] = [1, 8, 9, 18, 19, 20, 21, 22, 23];
// Low and high words. R6–R9 instead use distinct private spill locations.
const PAIRS: [(usize, usize); 11] = [
    (9, 18),
    (10, 11),
    (12, 13),
    (14, 15),
    (16, 17),
    (19, 20),
    (44, 40),
    (52, 48),
    (60, 56),
    (68, 64),
    (21, 22),
];

/// Local rule evidence alone does not establish program equivalence.
///
/// ```compile_fail
/// use sailspan::whole_model::{JitMemory, JitValidation};
/// fn forge(jit: &JitValidation) {
///     let memory = JitMemory::default();
///     jit.compose(&Default::default(), Some(&memory));
/// }
/// ```
#[derive(Serialize)]
pub struct JitValidation {
    pub model: &'static str,
    pub entry: Result<(), String>,
    pub rules: Vec<JitRule>,
    pub full_domain_layout: Result<(), String>,
    access_lemma: Result<access_lemma::AccessLemma, String>,
    pub stack_relocation: StackRelocation,
    pub entry_queries: Vec<Query>,
}

impl JitValidation {
    /// Pair local rules with the source traversal produced by paired verification.
    pub(super) fn compose<'a>(
        &'a self,
        source: &'a super::verify::JitSourceProof<'_>,
    ) -> JitComposition<'a> {
        let (source_pcs, memory) = source.premises();
        let mut uncovered = source_pcs.clone();
        let mut unchecked_memory = Vec::new();
        for rule in &self.rules {
            if rule.result.is_ok()
                && uncovered.remove(&rule.ebpf_pc)
                && rule.condition.is_some()
                && !memory.is_some_and(|proof| proof.checked_objects.contains_key(&rule.ebpf_pc))
            {
                unchecked_memory.push(rule.ebpf_pc);
            }
        }
        let mut remaining = Vec::new();
        if self.entry.is_err() {
            remaining.push("JIT invocation prologue does not establish the state relation");
        }
        if self.full_domain_layout.is_err() {
            remaining.push("JIT layout is unproved for the original domain");
        }
        if self.access_lemma.is_err() {
            remaining.push("Original Sail access does not establish the JIT memory summary");
        }
        if !uncovered.is_empty() {
            remaining.push("reachable eBPF PCs lack a successful JIT step rule");
        }
        if !unchecked_memory.is_empty() || !memory.is_some_and(|proof| proof.failures.is_empty()) {
            remaining
                .push("JIT memory or register premises are unproved at reachable source prestates");
        }
        JitComposition {
            established: remaining.is_empty(),
            source_terminates: true,
            entry: &self.entry,
            full_domain_layout: &self.full_domain_layout,
            uncovered_source_pcs: uncovered,
            unchecked_memory_pcs: unchecked_memory,
            memory_premise_failures: memory.map(|proof| proof.failures.as_slice()),
            remaining,
        }
    }

    pub fn native_step_bound(&self, source_steps: u64) -> u128 {
        // Each source step runs one native fragment, plus the entry prologue.
        self.checked_native_step_bound(source_steps.into())
            .expect("u64 step bound fits u128")
    }

    pub fn checked_native_step_bound(&self, source_steps: u128) -> Option<u128> {
        source_steps
            .checked_add(1)?
            .checked_mul(MAX_FRAGMENT_STEPS as u128)
    }
}

#[derive(Serialize)]
pub struct JitComposition<'a> {
    pub established: bool,
    source_terminates: bool,
    entry: &'a Result<(), String>,
    full_domain_layout: &'a Result<(), String>,
    uncovered_source_pcs: BTreeSet<u64>,
    unchecked_memory_pcs: Vec<u64>,
    memory_premise_failures: Option<&'a [String]>,
    pub remaining: Vec<&'static str>,
}

/// Byte addresses used by the release frame. The ranges are half-open.
#[derive(Serialize)]
pub struct StackRelocation {
    source_data: Range<u64>,
    native_data: Range<u64>,
    native_private: Range<u64>,
}

impl StackRelocation {
    fn new(source_top: u64, native_top: u64) -> Result<Self, String> {
        let source_base = source_top
            .checked_sub(BPF_STACK)
            .ok_or("source data stack underflows")?;
        let native_base = native_top
            .checked_sub(FRAME)
            .ok_or("JIT frame underflows")?;
        let data_end = native_base + BPF_STACK;
        let private_start = native_top - 17 * 4;
        if data_end > private_start || !native_top.is_multiple_of(16) {
            return Err("JIT data stack overlaps the aligned save and spill area".into());
        }
        Ok(Self {
            source_data: source_base..source_top,
            native_data: native_base..data_end,
            native_private: private_start..native_top,
        })
    }

    fn translate(&self, address: Term) -> Term {
        Exp::Bvadd(
            Box::new(address),
            Box::new(bits64(
                self.native_data.start.wrapping_sub(self.source_data.start),
                64,
            )),
        )
    }
}

#[derive(Serialize)]
pub struct JitRule {
    pub ebpf_pc: u64,
    pub ebpf_file_offset: u64,
    pub ebpf_opcode: u8,
    pub rv32_offset: u64,
    pub rv32_end_offset: u64,
    pub condition: Option<&'static str>,
    memory: Option<MemoryAccess>,
    pub native_access_alignment: u32,
    pub result: Result<(), String>,
    pub queries: Vec<Query>,
}

#[derive(Clone, Copy, Serialize)]
pub(super) struct MemoryAccess {
    pub base: usize,
    pub displacement: i16,
    pub width: u32,
    pub write: bool,
}

impl MemoryAccess {
    pub(super) fn decode(word: u64) -> Option<Self> {
        let opcode = word & 255;
        let class = opcode & 7;
        if opcode & 0xe0 != 0x60 || !matches!(class, 1..=3) {
            return None;
        }
        let write = class != 1;
        Some(Self {
            base: ((word >> if write { 8 } else { 12 }) & 15) as usize,
            displacement: (word >> 16) as i16,
            width: match (opcode >> 3) & 3 {
                0 => 4,
                1 => 2,
                2 => 1,
                _ => 8,
            },
            write,
        })
    }

    pub(super) fn address(self, registers: &[Value]) -> Result<Term, String> {
        let base = registers
            .get(self.base)
            .ok_or("invalid memory base register")?;
        Ok(Exp::Bvadd(
            Box::new(term(base)?),
            Box::new(bits64(i64::from(self.displacement) as u64, 64)),
        ))
    }
}

type Term = Exp<Sym>;
type Cp = Checkpoint<B129>;

#[derive(Clone)]
struct Access {
    address: Value,
    width: u32,
    write: bool,
    value: Value,
}

struct Native<'a> {
    frame: Frame<'a>,
    checkpoint: Cp,
    private: BTreeMap<u64, Value>,
    accesses: Vec<Access>,
}

struct Transition<'a> {
    frame: Frame<'a>,
    checkpoint: Cp,
    access: Option<Access>,
    finish: Option<Value>,
}

struct Jib<'a> {
    shared: &'a State<'a>,
    base: FrozenFrame<'a, B129>,
    task: TaskState<B129>,
    pc: Name,
    regs: Name,
    hook: [Name; 6],
    event: Name,
    event2: Name,
    kind: Name,
    value: Name,
}

// Replace only the shared memory callee. The hook records the exact arguments
// computed by Sail and returns a value supplied by the relational checker.
// A second call within one instruction is rejected.
fn instrument(
    defs: &mut Vec<Def<Name, B129>>,
    symbols: &mut Symtab<'_>,
) -> Result<[Name; 6], String> {
    let access = symbols
        .get("zaccess")
        .ok_or("missing Sail access function")?;
    let names = [
        ("jit_touched", Ty::Bool),
        ("jit_address", Ty::Bits(64)),
        ("jit_width", Ty::I64),
        ("jit_writing", Ty::Bool),
        ("jit_value", Ty::Bits(64)),
        ("jit_read", Ty::Bits(64)),
    ];
    let hook = names.each_ref().map(|(name, _)| symbols.intern(name));
    let (_, args, body) = defs
        .iter_mut()
        .find_map(|def| match def {
            Def::Fn(id, args, body) if *id == access => Some((id, args, body)),
            _ => None,
        })
        .ok_or("missing Sail access function body")?;
    if args.len() != 5 {
        return Err("unexpected Sail access signature".into());
    }
    *body = vec![Instr::Jump(IrExp::Id(hook[0]), 8, SourceLoc::unknown())];
    body.push(Instr::Copy(
        Loc::Id(hook[0]),
        IrExp::Bool(true),
        SourceLoc::unknown(),
    ));
    for (&dst, &src) in hook[1..5].iter().zip(args.iter()) {
        body.push(Instr::Copy(
            Loc::Id(dst),
            IrExp::Id(src),
            SourceLoc::unknown(),
        ));
    }
    body.push(Instr::Copy(
        Loc::Id(RETURN),
        IrExp::Id(hook[5]),
        SourceLoc::unknown(),
    ));
    body.push(Instr::End);
    body.push(Instr::Exit(
        ExitCause::AssertionFailure,
        SourceLoc::unknown(),
    ));
    for (id, (_, ty)) in hook.into_iter().zip(names) {
        defs.push(Def::Register(id, ty, Vec::new()));
    }
    Ok(hook)
}

impl<'a> Jib<'a> {
    fn set(&self, frame: &mut Frame<'a>, reg: Name, val: Value) {
        frame.regs_mut().assign(reg, val, self.shared);
    }

    fn frame(&self, pc: u64, registers: Vec<Value>) -> Frame<'a> {
        let mut frame = unfreeze_frame(&self.base);
        self.set(&mut frame, self.pc, bv(pc, 64));
        self.set(&mut frame, self.regs, Val::Vector(registers));
        frame
    }

    fn pc(&self, frame: &Frame<'_>) -> Result<u64, String> {
        reg(frame, self.pc)
            .and_then(as_u64)
            .ok_or("symbolic successor PC".into())
    }

    fn registers<'b>(&self, frame: &'b Frame<'_>) -> Result<&'b [Value], String> {
        match reg(frame, self.regs) {
            Some(Val::Vector(regs)) if regs.len() == 32 => Ok(regs),
            _ => Err("missing Sail register file".into()),
        }
    }

    fn step(
        &self,
        mut frame: Frame<'a>,
        checkpoint: Cp,
        isa: u64,
        insn: &Instruction,
        read: Value,
    ) -> Result<Vec<Transition<'a>>, String> {
        if let Some(reason) = &insn.unresolved {
            return Err(reason.clone());
        }
        self.set(&mut frame, self.hook[0], Val::Bool(false));
        self.set(&mut frame, self.hook[5], read);
        let mut successors = Vec::new();
        for (output, checkpoint) in call_model(
            self.shared,
            &frame,
            &self.task,
            checkpoint,
            "xdp_step",
            &[bv(isa, 8), bv(insn.word, 64), bv(insn.extra, 64)],
        )? {
            let ctx = context();
            let mut solver = Solver::from_checkpoint(&ctx, checkpoint.clone());
            match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Sat => {}
                SmtResult::Unsat => continue,
                SmtResult::Unknown => return Err("unknown Sail path feasibility".into()),
            }
            let (Val::Unit, frame) = output? else {
                return Err("Sail xdp_step returned a non-unit value".into());
            };
            if frame.get_exception().is_some() {
                return Err("Sail xdp_step raised an exception".into());
            }
            let field = |event, member| match reg(&frame, event) {
                Some(Val::Struct(fields)) => fields.get(&member).ok_or("missing Sail event field"),
                _ => Err("missing Sail event"),
            };
            let finish = match (
                as_u64(field(self.event, self.kind)?),
                as_u64(field(self.event2, self.kind)?),
            ) {
                (Some(0), Some(0)) => None,
                (Some(1), Some(0)) => Some(field(self.event, self.value)?.clone()),
                _ => return Err(format!("unsupported Sail observation for {:#x}", insn.word)),
            };
            let get = |i: usize| reg(&frame, self.hook[i]).ok_or("missing Sail access argument");
            let access = match get(0)? {
                Val::Bool(false) => None,
                Val::Bool(true) => {
                    let width = match get(2)? {
                        Val::I64(n) if matches!(n, 1 | 2 | 4 | 8) => *n as u32,
                        _ => return Err("unsupported Sail access width".into()),
                    };
                    let Val::Bool(write) = get(3)? else {
                        return Err("symbolic Sail access direction".into());
                    };
                    Some(Access {
                        address: get(1)?.clone(),
                        width,
                        write: *write,
                        value: get(4)?.clone(),
                    })
                }
                _ => return Err("symbolic Sail access count".into()),
            };
            successors.push(Transition {
                frame,
                checkpoint,
                access,
                finish,
            });
        }
        if successors.is_empty() {
            return Err("Sail did not produce a feasible successor".into());
        }
        Ok(successors)
    }
}

fn context() -> smt::Context {
    let mut config = smt::Config::new();
    config.set_param_value("timeout", "3000");
    smt::Context::new(config)
}

fn term(value: &Value) -> Result<Term, String> {
    value_smt(value)
}

fn fresh(solver: &mut Solver<B129>, width: u32) -> Value {
    Val::Symbolic(solver.declare_const(smt::smtlib::Ty::BitVec(width), SourceLoc::unknown()))
}

fn define(solver: &mut Solver<B129>, exp: Term) -> Value {
    Val::Symbolic(solver.define_const(exp, SourceLoc::unknown()))
}

fn slice(term: Term, lo: u32, width: u32) -> Term {
    Exp::Extract(lo + width - 1, lo, Box::new(term))
}

fn zext(term: Term, width: u32) -> Term {
    if width == 64 {
        term
    } else {
        Exp::ZeroExtend(64 - width, Box::new(term))
    }
}

fn eq(a: Term, b: Term) -> Term {
    Exp::Eq(Box::new(a), Box::new(b))
}

fn equals(a: &Value, b: &Value) -> Result<Term, String> {
    Ok(eq(term(a)?, term(b)?))
}

fn prove(
    shared: &State,
    solver: &mut Solver<B129>,
    checks: Vec<(&str, Term)>,
    purpose: String,
) -> Result<Query, String> {
    let conjunction = checks.iter().fold(Exp::Bool(true), |acc, (_, expr)| {
        Exp::And(Box::new(acc), Box::new(expr.clone()))
    });
    let negated = Exp::Not(Box::new(conjunction));
    match solver.check_sat_with(&negated, SourceLoc::unknown()) {
        SmtResult::Unsat => {
            solver.assert(negated);
            let relation =
                relation::capture(shared, solver, &Default::default(), &Default::default())?;
            Ok(Query {
                purpose,
                smtlib: format!(
                    "{}(assert {})\n(check-sat)\n",
                    relation.smtlib, relation.predicate
                ),
                result: "unsat".into(),
            })
        }
        SmtResult::Unknown => Err("solver returned unknown on the negated rule".into()),
        SmtResult::Sat => {
            for (description, expr) in checks {
                match solver.check_sat_with(&Exp::Not(Box::new(expr)), SourceLoc::unknown()) {
                    SmtResult::Sat => return Err(format!("countermodel to local {description}")),
                    SmtResult::Unknown => return Err(format!("unknown local {description}")),
                    SmtResult::Unsat => {}
                }
            }
            Err("solver did not identify the failed local condition".into())
        }
    }
}

struct Validator<'a, 'b> {
    jib: Jib<'a>,
    image: &'b Image,
    top: u64,
    epilogue: u64,
    code_end: u64,
    ctx_base: u64,
    stack: &'b StackRelocation,
}

impl<'a> Validator<'a, '_> {
    fn private(&self) -> BTreeMap<u64, Value> {
        (1..=17)
            .map(|i| {
                (
                    self.top - i * 4,
                    bv(if i == 1 { RETURN_ADDRESS } else { 0 }, 64),
                )
            })
            .collect()
    }

    fn set_pair(
        &self,
        index: usize,
        low: Value,
        high: Value,
        registers: &mut [Value],
        private: &mut BTreeMap<u64, Value>,
    ) {
        let (lo, hi) = PAIRS[index];
        if (6..=9).contains(&index) {
            private.insert(self.top - lo as u64, low);
            private.insert(self.top - hi as u64, high);
        } else {
            registers[lo] = low;
            registers[hi] = high;
        }
    }

    fn native_pair(&self, index: usize, native: &Native<'a>) -> Result<Term, String> {
        let (lo, hi) = PAIRS[index];
        let regs = self.jib.registers(&native.frame)?;
        let word = |slot: usize| {
            if (6..=9).contains(&index) {
                term(&native.private[&(self.top - slot as u64)])
            } else {
                term(&regs[slot])
            }
        };
        Ok(Exp::Concat(
            Box::new(slice(word(hi)?, 0, 32)),
            Box::new(slice(word(lo)?, 0, 32)),
        ))
    }

    fn stable(&self, native: &Native<'a>) -> Result<Vec<(&'static str, Term)>, String> {
        let regs = self.jib.registers(&native.frame)?;
        let mut checks = vec![
            ("RV32 x0 preservation", equals(&regs[0], &bv(0, 64))?),
            (
                "RV32 SP preservation",
                equals(&regs[2], &bv(self.top - FRAME, 64))?,
            ),
            ("RV32 FP preservation", equals(&regs[8], &bv(self.top, 64))?),
        ];
        for i in 1..=9 {
            checks.push((
                "callee-save slot preservation",
                equals(
                    &native.private[&(self.top - 4 * i)],
                    &bv(if i == 1 { RETURN_ADDRESS } else { 0 }, 64),
                )?,
            ));
        }
        Ok(checks)
    }

    // This prediction chooses a response to a native load. Address, width and
    // direction are independently recovered from the Sail call to access.
    fn predict_access(
        &self,
        frame: &Frame<'_>,
        word: u64,
    ) -> Result<Option<(Option<u64>, u32, bool)>, String> {
        let op = word & 0x7f;
        let writing = match op {
            3 => false,
            0x23 => true,
            _ => return Ok(None),
        };
        let width = match (writing, (word >> 12) & 7) {
            (_, 0) | (false, 4) => 1,
            (_, 1) | (false, 5) => 2,
            (_, 2) => 4,
            _ => return Err("unsupported native memory encoding".into()),
        };
        let disp = if writing {
            ((word >> 25) << 5) | ((word >> 7) & 31)
        } else {
            word >> 20
        };
        let disp = ((disp as u32) << 20) as i32 >> 20;
        let base = &self.jib.registers(frame)?[((word >> 15) & 31) as usize];
        let address = as_u64(base).map(|b| (b as u32).wrapping_add_signed(disp) as u64);
        Ok(Some((address, width, writing)))
    }

    fn follow(
        &self,
        initial: Native<'a>,
        start: u64,
        end: u64,
        successor: Option<u64>,
        external_read: &Value,
        finishing: bool,
    ) -> Result<Vec<(Native<'a>, Option<Value>)>, String> {
        let mut paths = vec![(initial, 0)];
        let mut out = Vec::new();
        let mut expansions = 0;
        while let Some((native, count)) = paths.pop() {
            expansions += 1;
            if expansions > 4096 {
                return Err("native fragment path budget exhausted".into());
            }
            let pc = self.jib.pc(&native.frame)?;
            if count != 0 && Some(pc) == successor && !finishing {
                out.push((native, None));
                continue;
            }
            let allowed = (start..end).contains(&pc)
                || (finishing && (self.epilogue..self.code_end).contains(&pc));
            if count == MAX_FRAGMENT_STEPS || !allowed || !pc.is_multiple_of(4) {
                return Err(format!(
                    "native path does not reach its related boundary (at {pc:#x})"
                ));
            }
            let insn = self
                .image
                .instructions
                .get(&pc)
                .ok_or("missing native fetch")?;
            if insn.word & 3 != 3 {
                return Err(format!("non-RV32 word at {pc:#x}"));
            }
            let predicted = self.predict_access(&native.frame, insn.word)?;
            let private = predicted.and_then(|(addr, width, _)| {
                addr.filter(|a| width == 4 && native.private.contains_key(a))
            });
            let mut native = native;
            let read = if let Some(addr) = private {
                native.private[&addr].clone()
            } else if let Some((_, width, false)) = predicted {
                let bytes = native
                    .accesses
                    .iter()
                    .map(|access| access.width)
                    .sum::<u32>();
                if bytes + width > 8 {
                    return Err("native fragment reads more than eight object bytes".into());
                }
                let ctx = context();
                let mut solver = Solver::from_checkpoint(&ctx, native.checkpoint.clone());
                let read = define(
                    &mut solver,
                    zext(slice(term(external_read)?, bytes * 8, width * 8), width * 8),
                );
                native.checkpoint = smt::checkpoint(&mut solver);
                read
            } else {
                bv(0, 64)
            };
            self.advance(
                native, insn, predicted, private, read, finishing, count, &mut paths, &mut out,
            )
            .map_err(|detail| format!("RV32 {pc:#x}: {detail}"))?;
        }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn advance(
        &self,
        native: Native<'a>,
        insn: &Instruction,
        predicted: Option<(Option<u64>, u32, bool)>,
        private: Option<u64>,
        read: Value,
        finishing: bool,
        count: usize,
        paths: &mut Vec<(Native<'a>, usize)>,
        out: &mut Vec<(Native<'a>, Option<Value>)>,
    ) -> Result<(), String> {
        for step in self
            .jib
            .step(native.frame, native.checkpoint, 1, insn, read)?
        {
            let mut next = Native {
                frame: step.frame,
                checkpoint: step.checkpoint,
                private: native.private.clone(),
                accesses: native.accesses.clone(),
            };
            match (step.access, predicted) {
                (Some(access), Some((_, width, writing)))
                    if access.width == width && access.write == writing =>
                {
                    if let Some(addr) = private {
                        if as_u64(&access.address) != Some(addr) || addr % 4 != 0 {
                            return Err(
                                "Sail private access address disagrees with its prediction".into(),
                            );
                        }
                        if writing {
                            next.private.insert(addr, access.value);
                        }
                    } else {
                        next.accesses.push(access);
                    }
                }
                (None, None) => {}
                _ => return Err("Sail and native memory access shape disagree".into()),
            }
            if step.finish.is_some() {
                if !finishing {
                    return Err("native fragment terminated before its related boundary".into());
                }
                out.push((next, step.finish));
            } else {
                paths.push((next, count + 1));
            }
        }
        Ok(())
    }

    fn entry(&self, entry: u64, first: u64, queries: &mut Vec<Query>) -> Result<(), String> {
        let ctx = context();
        let mut solver = Solver::new(&ctx);
        let mut registers = vec![bv(0, 64); 32];
        registers[1] = bv(RETURN_ADDRESS, 64);
        registers[2] = bv(self.top, 64);
        registers[10] = bv(self.ctx_base, 64);
        let private = self
            .private()
            .into_keys()
            .map(|addr| (addr, bv(0, 64)))
            .collect();
        let state = Native {
            frame: self.jib.frame(entry, registers),
            checkpoint: smt::checkpoint(&mut solver),
            private,
            accesses: Vec::new(),
        };
        for (native, _) in self.follow(state, entry, first, Some(first), &bv(0, 64), false)? {
            if !native.accesses.is_empty() {
                return Err("native prologue accesses a shared object".into());
            }
            let mut checks = self.stable(&native)?;
            for i in 0..11 {
                let expected = match i {
                    1 => self.ctx_base,
                    10 => self.stack.native_data.end,
                    _ => 0,
                };
                checks.push((
                    "entry register relation",
                    eq(self.native_pair(i, &native)?, bits64(expected, 64)),
                ));
            }
            queries.push(prove(
                self.jib.shared,
                &mut Solver::from_checkpoint(&ctx, native.checkpoint),
                checks,
                format!("JIT invocation prologue at RV32 PC {entry:#x}"),
            )?);
        }
        Ok(())
    }

    fn rule(
        &self,
        pc: u64,
        insn: &Instruction,
        start: u64,
        end: u64,
        boundaries: &BTreeMap<u64, u64>,
        alignment: &mut u32,
    ) -> (Option<&'static str>, Result<(), String>, Vec<Query>) {
        let ctx = context();
        let mut solver = Solver::new(&ctx);
        let mut left_registers = vec![bv(0, 64); 32];
        let mut right_registers = (0..32)
            .map(|_| {
                let low = fresh(&mut solver, 32);
                define(&mut solver, zext(term(&low).expect("fresh bitvector"), 32))
            })
            .collect::<Vec<_>>();
        right_registers[0] = bv(0, 64);
        right_registers[2] = bv(self.top - FRAME, 64);
        right_registers[8] = bv(self.top, 64);
        let mut private = self.private();
        for (i, bpf) in left_registers.iter_mut().enumerate().take(11) {
            if i == 10 {
                *bpf = bv(self.stack.source_data.end, 64);
                self.set_pair(
                    i,
                    bv(self.stack.native_data.end, 64),
                    bv(0, 64),
                    &mut right_registers,
                    &mut private,
                );
            } else {
                *bpf = fresh(&mut solver, 64);
                let bpf = term(bpf).expect("fresh bitvector");
                let lo = define(&mut solver, zext(slice(bpf.clone(), 0, 32), 32));
                let hi = define(&mut solver, zext(slice(bpf, 32, 32), 32));
                self.set_pair(i, lo, hi, &mut right_registers, &mut private);
            }
        }
        let memory = fresh(&mut solver, 64);
        let opcode = insn.word & 255;
        let access = MemoryAccess::decode(insn.word);
        let width = access.map_or(0, |access| access.width);
        let condition = access.map(|shape| {
            if shape.base == 10 {
                "the complete r10-relative access stays in the relocated 512-byte stack"
            } else {
                "the complete access is defined in the common packet or context, fits RV32 and meets the native alignment"
            }
        });
        let mut queries = Vec::new();
        let result = (|| {
            // Calls and helpers change state besides the machine register file
            // and the one memory access currently handled by the checker.
            if opcode == 0x85 {
                return Err("eBPF calls and helpers are outside this checker".into());
            }
            let read = if access.is_some_and(|shape| !shape.write) {
                define(
                    &mut solver,
                    zext(slice(term(&memory)?, 0, width * 8), width * 8),
                )
            } else {
                bv(0, 64)
            };
            let expected_address = access
                .map(|shape| shape.address(&left_registers))
                .transpose()?;
            let left = self.jib.step(
                self.jib.frame(pc, left_registers),
                smt::checkpoint(&mut solver),
                0,
                insn,
                read,
            )?;
            for step in left {
                if step
                    .access
                    .as_ref()
                    .map(|access| (access.width, access.write))
                    != access.map(|shape| (shape.width, shape.write))
                {
                    return Err("unexpected eBPF memory transition".into());
                }
                let left_regs = self.jib.registers(&step.frame)?;
                let mut solver = Solver::from_checkpoint(&ctx, step.checkpoint);
                let mut native_address = None;
                if let (Some(shape), Some(access)) = (access, &step.access) {
                    let source_addr = term(&access.address)?;
                    if shape.base == 10 {
                        let upper = self.stack.source_data.end;
                        let range = Exp::And(
                            Box::new(Exp::Bvuge(
                                Box::new(source_addr.clone()),
                                Box::new(bits64(self.stack.source_data.start, 64)),
                            )),
                            Box::new(Exp::Bvule(
                                Box::new(source_addr.clone()),
                                Box::new(bits64(upper - u64::from(width), 64)),
                            )),
                        );
                        solver.assert(range);
                    }
                    let addr = if shape.base == 10 {
                        self.stack.translate(source_addr)
                    } else {
                        source_addr
                    };
                    solver.assert(Exp::Bvule(
                        Box::new(addr.clone()),
                        Box::new(bits64(u64::from(u32::MAX) - u64::from(width - 1), 64)),
                    ));
                    native_address = Some(addr);
                    if solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat {
                        return Err(
                            "could not establish a nonempty local access precondition".into()
                        );
                    }
                }
                let target = if step.finish.is_none() {
                    let pc = self.jib.pc(&step.frame)?;
                    Some(
                        *boundaries
                            .get(&pc)
                            .ok_or_else(|| format!("unmapped eBPF successor {pc:#x}"))?,
                    )
                } else {
                    None
                };
                let initial = Native {
                    frame: self.jib.frame(start, right_registers.clone()),
                    checkpoint: smt::checkpoint(&mut solver),
                    private: private.clone(),
                    accesses: Vec::new(),
                };
                for (native, finish) in
                    self.follow(initial, start, end, target, &memory, step.finish.is_some())?
                {
                    let mut checks = Vec::new();
                    if let (Some(access), Some(expected)) = (&step.access, &expected_address) {
                        checks.push((
                            "Sail source effective address",
                            eq(term(&access.address)?, expected.clone()),
                        ));
                    }
                    compare_access(
                        step.access.as_ref().zip(native_address.clone()),
                        &native.accesses,
                        access.is_some_and(|shape| shape.base == 10),
                        &mut checks,
                    )?;
                    let mut solver = Solver::from_checkpoint(&ctx, native.checkpoint.clone());
                    if let (Some(shape), Some(address)) = (access, &native_address) {
                        let required = native
                            .accesses
                            .iter()
                            .map(|access| access.width)
                            .max()
                            .unwrap_or(1);
                        *alignment = (*alignment).max(required);
                        if shape.base != 10 {
                            solver.assert(aligned(address.clone(), required));
                            if solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat {
                                return Err(
                                    "could not establish a nonempty local alignment premise".into(),
                                );
                            }
                        }
                    }
                    match (&step.finish, finish) {
                        (None, None) => {
                            checks.extend(self.stable(&native)?);
                            for (i, reg) in left_regs.iter().enumerate().take(11) {
                                let expected = term(reg)?;
                                checks.push((
                                    "eBPF register relation",
                                    eq(
                                        if i == 10 {
                                            self.stack.translate(expected)
                                        } else {
                                            expected
                                        },
                                        self.native_pair(i, &native)?,
                                    ),
                                ));
                            }
                        }
                        (Some(expected), Some(actual)) => {
                            checks.push(("terminal action", equals(expected, &actual)?));
                            let registers = self.jib.registers(&native.frame)?;
                            checks.push((
                                "returned stack pointer",
                                equals(&registers[2], &bv(self.top, 64))?,
                            ));
                            for r in SAVED {
                                let expected = if r == 1 { RETURN_ADDRESS } else { 0 };
                                checks.push((
                                    "returned invocation register",
                                    equals(&registers[r], &bv(expected, 64))?,
                                ));
                            }
                        }
                        _ => return Err("terminal observation disagreement".into()),
                    }
                    queries.push(prove(
                        self.jib.shared,
                        &mut solver,
                        checks,
                        format!("JIT refinement of eBPF PC {pc:#x} at RV32 PC {start:#x}"),
                    )?);
                }
            }
            Ok(())
        })();
        (condition, result, queries)
    }
}

fn compare_access(
    left: Option<(&Access, Term)>,
    right: &[Access],
    data_stack: bool,
    checks: &mut Vec<(&'static str, Term)>,
) -> Result<(), String> {
    let Some((left, start)) = left else {
        return if right.is_empty() {
            Ok(())
        } else {
            Err("extra native access to a shared object".into())
        };
    };
    if left.write && right.len() > 1 && !data_stack {
        return Err("split packet or context store changes the ordered observations".into());
    }
    let mut offset = 0;
    for access in right {
        if access.write != left.write || offset + access.width > left.width {
            return Err("native shared access has a different width or direction".into());
        }
        let address = if offset == 0 {
            start.clone()
        } else {
            Exp::Bvadd(
                Box::new(start.clone()),
                Box::new(bits64(u64::from(offset), 64)),
            )
        };
        checks.push((
            "ordered access address",
            eq(term(&access.address)?, address),
        ));
        if access.width > 1 {
            checks.push((
                "native alignment",
                aligned(term(&access.address)?, access.width),
            ));
        }
        if access.write {
            checks.push((
                "ordered write bytes",
                eq(
                    slice(term(&access.value)?, 0, access.width * 8),
                    slice(term(&left.value)?, offset * 8, access.width * 8),
                ),
            ));
        }
        offset += access.width;
    }
    if offset != left.width {
        return Err("native fragment does not access the complete eBPF byte range".into());
    }
    Ok(())
}

fn aligned(address: Term, width: u32) -> Term {
    if width == 1 {
        return Exp::Bool(true);
    }
    let bits = width.trailing_zeros();
    eq(slice(address, 0, bits), bits64(0, bits))
}

type Side<'a> = (&'a str, &'a [u8], &'a Binding, Option<&'a str>);

/// Recheck local Sail refinement obligations selected by candidate native
/// offsets. The return value is supplementary evidence for `verify`.
pub fn validate_jit_steps(
    left: Side<'_>,
    right: Side<'_>,
    limits: &Limits,
    offsets: &[u64],
) -> Result<JitValidation, String> {
    std::panic::catch_unwind(|| validate(left, right, limits, offsets)).map_err(panic_detail)?
}

// This checks only the shared XDP object transition. Native memory request
// formation, split/commit, alignment and local register refinement remain
// separate premises of a whole-program JIT proof.
pub(super) fn check_upstream_xdp_access(
    left: Side<'_>,
    right: Side<'_>,
    limits: &Limits,
) -> Result<Vec<Query>, String> {
    let (left_ir, elf, source, _) = left;
    let (right_ir, machine, target, _) = right;
    if !matches!((source.isa, target.isa), (Isa::Ebpf, Isa::Rv32)) || limits.map.is_some() {
        return Err("the access lemma requires a mapless eBPF/RV32 pair".into());
    }
    if limits.packet_capacity > super::MAX_PACKET_LENGTH {
        return Err("packet domain exceeds Sail backing capacity".into());
    }
    super::validate_binding(source, limits, elf.len())?;
    super::validate_binding(target, limits, machine.len())?;
    let relocation = StackRelocation::new(source.stack_top, target.stack_top)?;
    std::panic::catch_unwind(|| {
        access_lemma::check_upstream(
            (left_ir, source),
            (right_ir, target),
            limits.packet_capacity,
            &relocation,
        )
        .map(|proof| proof.queries)
    })
    .map_err(panic_detail)?
}

fn validate(
    left: Side<'_>,
    right: Side<'_>,
    limits: &Limits,
    offsets: &[u64],
) -> Result<JitValidation, String> {
    let (left_ir, elf, left, left_layout) = left;
    let (right_ir, machine, right, right_layout) = right;
    if left_ir != right_ir
        || !super::is_reviewed_model(left_ir)
        || !matches!((left.isa, right.isa), (Isa::Ebpf, Isa::Rv32))
        || left_layout.is_some()
        || right_layout.is_none()
        || limits.map.is_some()
        || !limits.parameters.is_empty()
        || [left, right].iter().any(|binding| {
            binding.map.is_some()
                || binding.lookup_target.is_some()
                || !binding.parameter_registers.is_empty()
        })
    {
        return Err("the reviewed model, eBPF ELF, and mapless native layout are required".into());
    }
    if left.packet_base != right.packet_base
        || left.ctx_base != right.ctx_base
        || right.stack_top > u64::from(u32::MAX)
    {
        return Err(
            "the local rules require common packet and context bases and a representable JIT stack"
                .into(),
        );
    }
    let stack = StackRelocation::new(left.stack_top, right.stack_top)?;
    let left_image = Image::load(elf, left)?;
    let image = Image::load_with_layout(machine, right, right_layout, None)?;
    // Validate the current backing model's layout. Packet capacity and the
    // full-domain proof are separate from the local memory-call refinement.
    let backing_layout = Limits {
        packet_capacity: 0,
        ..Limits::default()
    };
    super::validate_binding(left, &backing_layout, elf.len())?;
    super::validate_binding(right, &backing_layout, machine.len())?;
    let full_domain_layout = if limits.packet_capacity > super::MAX_PACKET_LENGTH {
        Err("packet domain exceeds Sail backing capacity".into())
    } else {
        super::validate_binding(left, limits, elf.len())
            .and_then(|_| super::validate_binding(right, limits, machine.len()))
    };
    let access_lemma = full_domain_layout
        .as_ref()
        .map_err(Clone::clone)
        .and_then(|()| access_lemma::check(left_ir, left, right, limits.packet_capacity, &stack));
    let empty_exit = left_image
        .instructions
        .last_key_value()
        .is_some_and(|(_, insn)| insn.word == 0x95);
    if left_image.rodata.is_some()
        || image.rodata.is_some()
        || offsets.len() != left_image.instructions.len() + 1
        || offsets.windows(2).enumerate().any(|(i, window)| {
            window[0] > window[1]
                || (window[0] == window[1] && !(empty_exit && i + 2 == offsets.len()))
        })
        || offsets
            .iter()
            .any(|offset| !offset.is_multiple_of(4) || *offset >= machine.len() as u64)
        || right.code_base % 4 != 0
    {
        return Err("invalid native boundaries or unsupported read-only data".into());
    }
    let mut boundaries = BTreeMap::new();
    for (&left_address, offset) in left_image.instructions.keys().zip(offsets) {
        let pc = right.code_base + offset;
        if !image.instructions.contains_key(&pc) {
            return Err("native boundary outside the bound code".into());
        }
        boundaries.insert(left_address, pc);
    }
    let first = boundaries[&left_image.entry];
    if image.entry >= first {
        return Err("missing native prologue before the entry boundary".into());
    }
    let mut symbols = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(left_ir))
        .map_err(|e| e.to_string())?;
    let hook = instrument(&mut defs, &mut symbols)?;
    let pc = symbols.get("zxdp_pc").ok_or("missing xdp_pc")?;
    let types = IRTypeInfo::new(&defs);
    let arch = initialize_architecture(
        &mut defs,
        symbols,
        types,
        &local_config(pc),
        AssertionMode::Pessimistic,
        true,
    );
    let shared = &arch.shared_state;
    let entry = name(shared, "xdp_step")?;
    let (params, ty, body) = shared.functions.get(&entry).ok_or("missing step body")?;
    let mut base = Frame::new(entry, params, ty, None, body);
    base.add_regs(&arch.regs).add_lets(&arch.lets);
    base.regs_mut()
        .assign(name(shared, "xdp_lookup_target")?, bv(0, 64), shared);
    let check = Validator {
        jib: Jib {
            shared,
            base: freeze_frame(&base),
            task: TaskState::new(),
            pc,
            hook,
            regs: name(shared, "xdp_regs")?,
            event: name(shared, "xdp_event")?,
            event2: name(shared, "xdp_event2")?,
            kind: name(shared, "kind")?,
            value: name(shared, "value")?,
        },
        image: &image,
        top: right.stack_top,
        epilogue: right.code_base + offsets[offsets.len() - 1],
        code_end: right.code_base + machine.len() as u64,
        ctx_base: right.ctx_base,
        stack: &stack,
    };
    let mut entry_queries = Vec::new();
    let entry = check.entry(image.entry, first, &mut entry_queries);
    let rules: Vec<_> = left_image
        .instructions
        .iter()
        .zip(offsets.windows(2))
        .map(|((&pc, insn), offsets)| {
            let mut alignment = 1;
            let (condition, result, queries) = check.rule(
                pc,
                insn,
                right.code_base + offsets[0],
                right.code_base + offsets[1],
                &boundaries,
                &mut alignment,
            );
            JitRule {
                ebpf_pc: pc,
                ebpf_file_offset: insn.file_offset,
                ebpf_opcode: insn.word as u8,
                rv32_offset: offsets[0],
                rv32_end_offset: offsets[1],
                condition,
                memory: MemoryAccess::decode(insn.word),
                native_access_alignment: alignment,
                result,
                queries,
            }
        })
        .collect();
    Ok(JitValidation {
        model: "Sail xdp_step with factored access calls and the Sail invocation initial registers",
        entry,
        rules,
        full_domain_layout,
        access_lemma,
        stack_relocation: stack,
        entry_queries,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_actual_split_stores_require_the_data_stack() {
        let store = |width, address, value| Access {
            address: bv(address, 64),
            width,
            write: true,
            value: bv(value, 64),
        };
        let source = store(4, 0x20000, 0xa1b2c3d4);
        let split = [store(2, 0x20000, 0xc3d4), store(2, 0x20002, 0xa1b2)];
        let address = term(&source.address).unwrap();
        let check = |fragment: &[Access], stack| {
            let mut checks = Vec::new();
            compare_access(
                Some((&source, address.clone())),
                fragment,
                stack,
                &mut checks,
            )?;
            let ctx = context();
            let mut solver = Solver::<B129>::new(&ctx);
            for (label, equality) in checks {
                assert_eq!(
                    solver.check_sat_with(&Exp::Not(Box::new(equality)), SourceLoc::unknown()),
                    SmtResult::Unsat,
                    "{label}"
                );
            }
            Ok::<(), String>(())
        };
        check(std::slice::from_ref(&source), false).unwrap();
        assert!(
            check(&split, false)
                .unwrap_err()
                .contains("ordered observations")
        );
        check(&split, true).unwrap();
    }
}
