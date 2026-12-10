use std::cell::RefCell;
use std::collections::BTreeMap;

use isla_lib::bitvector::{BV, b129::B129};
use isla_lib::config::{ISAConfig, Tool};
use isla_lib::executor::{self, LocalFrame, Run, TaskId, TaskState};
use isla_lib::init::{Initialized, initialize_architecture};
use isla_lib::ir::{AssertionMode, BitsSegment, IRTypeInfo, Name, SharedState, Symtab, Val};
use isla_lib::ir_lexer::new_ir_lexer;
use isla_lib::ir_parser::IrParser;
use isla_lib::smt::smtlib::{Exp, Ty};
use isla_lib::smt::{self, Checkpoint, SmtResult, Solver, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use serde::Serialize;

use crate::relation::{self, Inputs, Relation};

#[cfg(test)]
mod tests;

pub struct Item {
    pub steps: Vec<Step>,
    pub boundary: bool,
}

/// A relocation symbol in this object’s ELF symbol table.
pub struct Binding {
    pub symbol_index: usize,
    pub name: String,
}

impl std::fmt::Display for Binding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.symbol_index, self.name)
    }
}

pub struct Step {
    pub id: usize,
    pub slot: usize,
    pub bytes: Vec<u8>,
    pub binding: Option<Binding>,
    pub addend: i64,
    pub symbolic_call_operand: bool,
}

#[derive(Serialize)]
pub struct PathResult {
    pub instruction_ids: Vec<usize>,
    pub entry: String,
    pub result: String,
    pub detail: String,
    pub values: BTreeMap<String, String>,
    pub pc: Option<i128>,
    #[serde(skip)]
    pub comparison_taken: Option<bool>,
    #[serde(skip)]
    pub symbolic_call_operand: bool,
    pub relation: Option<Relation>,
    pub error: Option<String>,
}

pub type ItemResult = Result<Vec<PathResult>, String>;

pub fn analyze(ir: &str, items: &[Item]) -> Result<Vec<ItemResult>, String> {
    // isla-lib also uses Rust panics to report incompatible model declarations.
    std::panic::catch_unwind(|| analyze_ir(ir, items)).map_err(panic_detail)?
}

pub(crate) fn panic_detail(panic: Box<dyn std::any::Any + Send>) -> String {
    let message = panic
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| panic.downcast_ref::<&str>().copied())
        .unwrap_or("unknown error");
    format!("Isla model execution failed: {message}")
}

fn analyze_ir(ir: &str, items: &[Item]) -> Result<Vec<ItemResult>, String> {
    let mut symbols = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(ir))
        .map_err(|e| e.to_string())?;
    let types = IRTypeInfo::new(&defs);
    let pc = symbols.get("zPC").ok_or("model lacks PC register")?;
    let mut config = local_config(pc);
    trace_comparisons(&symbols, &mut config);
    let arch = initialize_architecture(
        &mut defs,
        symbols,
        types,
        &config,
        AssertionMode::Pessimistic,
        true,
    );
    Ok(items
        .iter()
        .map(|item| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| analyze_item(&arch, item)))
                .map_err(panic_detail)?
        })
        .collect())
}

pub(crate) fn trace_comparisons(symbols: &Symtab, config: &mut ISAConfig<B129>) {
    for function in ["finish_jmp_cmp", "jump_by_off16"] {
        if let Some(id) = symbols.get(&zencode::encode(function)) {
            config.trace_functions.insert(id);
        }
    }
}

// The library's litmus assembler, linker and thread layout do not participate in a local IR call.
pub(crate) fn local_config(pc: Name) -> ISAConfig<B129> {
    let unused = || Tool {
        executable: Default::default(),
        options: vec![],
    };
    ISAConfig {
        pc,
        assembler: unused(),
        linker: unused(),
        objdump: unused(),
        nm: unused(),
        register_event_sets: Default::default(),
        page_table_base: 0,
        page_size: 4096,
        s2_page_table_base: 0,
        s2_page_size: 4096,
        default_page_table_setup: String::new(),
        thread_base: 0,
        thread_top: 0,
        thread_stride: 0,
        symbolic_addr_base: 0,
        symbolic_addr_top: 0,
        symbolic_addr_stride: 0,
        default_registers: Default::default(),
        reset_registers: vec![],
        reset_constraints: vec![],
        const_primops: Default::default(),
        function_assumptions: vec![],
        register_renames: Default::default(),
        ignored_registers: Default::default(),
        relaxed_registers: Default::default(),
        probes: Default::default(),
        probe_functions: Default::default(),
        trace_functions: Default::default(),
        translation_function: None,
        in_program_order: Default::default(),
        default_sizeof: 4,
        zero_announce_exit: false,
        comment_prefixes: vec![],
    }
}

type Value = Val<B129>;
type State<'a> = SharedState<'a, B129>;
type Frame<'a> = LocalFrame<'a, B129>;
type Outputs = BTreeMap<String, Value>;

pub(crate) fn name(shared: &State, ident: &str) -> Result<Name, String> {
    shared
        .symtab
        .get(&zencode::encode(ident))
        .ok_or_else(|| format!("missing model identifier {ident}"))
}

fn gprs() -> impl Iterator<Item = String> {
    (0..=10)
        .map(|i| format!("r{i}"))
        .chain(std::iter::once(String::from("rax")))
}

fn analyze_item(arch: &Initialized<B129>, item: &Item) -> Result<Vec<PathResult>, String> {
    let first = item.steps.first().ok_or("empty local item")?;
    let mut results = run_entry(arch, item, false)?;
    if item.boundary && first.bytes.first() == Some(&0x95) {
        results.extend(run_entry(arch, item, true)?);
    }
    Ok(results)
}

fn fresh_input(inputs: &mut Inputs, solver: &mut Solver<B129>, label: &str, width: u32) -> Value {
    let var = *inputs
        .entry(label.to_owned())
        .or_insert_with(|| solver.declare_const(Ty::BitVec(width), SourceLoc::unknown()));
    Val::Symbolic(var)
}

fn configure_entry<'a>(
    frame: &mut Frame<'a>,
    arch: &Initialized<'a, B129>,
    inputs: &mut Inputs,
    solver: &mut Solver<B129>,
    step: &Step,
    caller: bool,
) -> Result<(), String> {
    let shared = &arch.shared_state;
    frame.add_regs(&arch.regs).add_lets(&arch.lets);
    for r in gprs() {
        frame.regs_mut().assign(
            name(shared, &r)?,
            fresh_input(inputs, solver, &r, 64),
            shared,
        );
    }
    frame
        .regs_mut()
        .assign(name(shared, "PC")?, Val::I128(step.slot as i128), shared);
    let control_id = name(shared, "runtime_control")?;
    let Some(Val::Struct(mut control)) = frame.regs().get_last_if_initialized(control_id).cloned()
    else {
        return Err("model initializer did not construct runtime_control".into());
    };
    if step.bytes.first() == Some(&0xf5) {
        let count = fresh_input(inputs, solver, "completed_tail_calls", 128);
        let symbol = inputs["completed_tail_calls"];
        solver.assert(Exp::Bvsge(
            Box::new(Exp::Var(symbol)),
            Box::new(isla_lib::smt::smtlib::bits64(0, 128)),
        ));
        control.insert(name(shared, "completed_tail_calls")?, count);
    }
    let stack = if caller {
        let mut saved = Vec::new();
        for field in [
            "saved_r6",
            "saved_r7",
            "saved_r8",
            "saved_r9",
            "saved_r10",
            "saved_rax",
            "callee_stack_top",
            "return_pc",
        ] {
            let width = if field == "return_pc" { 128 } else { 64 };
            saved.push((
                name(shared, field)?,
                fresh_input(inputs, solver, field, width),
            ));
        }
        vec![Val::Struct(saved.into_iter().collect())]
    } else {
        vec![]
    };
    control.insert(name(shared, "internal_call_stack")?, Val::List(stack));
    frame
        .regs_mut()
        .assign(control_id, Val::Struct(control), shared);
    Ok(())
}

fn instruction_words(
    step: &Step,
    inputs: &Inputs,
    solver: &mut Solver<B129>,
) -> Result<Vec<Value>, String> {
    let expected = if step.bytes.first() == Some(&0x18) {
        16
    } else {
        8
    };
    if step.bytes.len() != expected {
        return Err(format!("invalid instruction length at slot {}", step.slot));
    }
    if !step.symbolic_call_operand
        && step.binding.is_some()
        && (step.bytes.len() != 16 || step.bytes[0] != 0x18)
    {
        return Err("symbolic relocation requires LDDW".into());
    }
    let mut words = Vec::new();
    for (i, chunk) in step.bytes.as_chunks::<8>().0.iter().enumerate() {
        let word = u64::from_le_bytes(*chunk);
        let upper = if step.symbolic_call_operand {
            Some(inputs[&call_label(step)])
        } else if let Some(binding) = &step.binding {
            let v = inputs[&format!("binding.{binding}")];
            let lo = i as u32 * 32;
            let half = solver.define_const(
                Exp::Extract(
                    lo + 31,
                    lo,
                    Box::new(if step.addend == 0 {
                        Exp::Var(v)
                    } else {
                        Exp::Bvadd(
                            Box::new(Exp::Var(v)),
                            Box::new(isla_lib::smt::smtlib::bits64(step.addend as u64, 64)),
                        )
                    }),
                ),
                SourceLoc::unknown(),
            );
            Some(half)
        } else {
            None
        };
        if let Some(half) = upper {
            words.push(Val::MixedBits(vec![
                BitsSegment::Symbolic(half),
                BitsSegment::Concrete(B129::new(word & 0xffff_ffff, 32)),
            ]));
        } else {
            words.push(Val::Bits(B129::from_u64(word)));
        }
    }
    Ok(words)
}

fn call_label(step: &Step) -> String {
    step.binding
        .as_ref()
        .map_or_else(|| "call.target".into(), |binding| format!("call.{binding}"))
}

// The pinned model calls finish_jmp_cmp for both arms and jump_by_off16
// only for the taken arm. This trace survives even when both PCs are equal.
fn comparison_taken(shared: &State, solver: &Solver<B129>) -> Option<bool> {
    comparison_taken_in(shared, solver.trace().to_vec())
}

pub(crate) fn comparison_taken_in<'a>(
    shared: &State,
    events: impl IntoIterator<Item = &'a smt::Event<B129>>,
) -> Option<bool> {
    let mut comparison = false;
    let mut jump = false;
    for event in events {
        if let smt::Event::Function { name, call: true } = event {
            match shared.symtab.to_str(*name) {
                "zfinish_jmp_cmp" => comparison = true,
                "zjump_by_off16" => jump = true,
                _ => {}
            }
        }
    }
    comparison.then_some(jump)
}

struct Branch<'a> {
    frame: Frame<'a>,
    checkpoint: Checkpoint<B129>,
    memory: Sym,
}

type ModelExit<'a> = Result<(Value, Frame<'a>), String>;
type Outcome<'a> = (ModelExit<'a>, Checkpoint<B129>);

pub(crate) fn call_model<'a>(
    shared: &State<'a>,
    frame: &Frame<'a>,
    task_state: &TaskState<B129>,
    cp: Checkpoint<B129>,
    function: &str,
    arguments: &[Value],
) -> Result<Vec<Outcome<'a>>, String> {
    collect_model(
        shared,
        frame,
        task_state,
        cp,
        function,
        arguments,
        |outcome, solver| (outcome, smt::checkpoint(solver)),
    )
}

/// Collect each model exit while its original solver is still live.
pub(crate) fn collect_model<'a, T>(
    shared: &State<'a>,
    frame: &Frame<'a>,
    task_state: &TaskState<B129>,
    cp: Checkpoint<B129>,
    function: &str,
    arguments: &[Value],
    collect: impl FnMut(ModelExit<'a>, &mut Solver<B129>) -> T,
) -> Result<Vec<T>, String> {
    let f = name(shared, function)?;
    let (params, ty, body) = shared
        .functions
        .get(&f)
        .ok_or_else(|| format!("missing {function} body"))?;
    let call = frame.new_call(f, params, ty, Some(arguments), body);
    let task = call.task_with_checkpoint(TaskId::fresh(), task_state, cp);
    let results = RefCell::new((Vec::new(), collect));
    executor::start_single(
        task,
        shared,
        &results,
        &|_, _, run, _, mut solver, results| {
            let outcome = match run {
                Ok((Run::Finished(val), frame)) => Ok((val, frame)),
                Ok((Run::Dead, _)) => return,
                Ok((Run::Exit, _)) => Err("Sail exit".into()),
                Ok((Run::Suspended, _)) => Err("suspended model execution".into()),
                Err((err, _)) => Err(err.to_string()),
            };
            let (results, collect) = &mut *results.borrow_mut();
            results.push(collect(outcome, &mut solver));
        },
    );
    Ok(results.into_inner().0)
}

fn execute_instruction<'a>(
    shared: &State<'a>,
    frame: &Frame<'a>,
    task_state: &TaskState<B129>,
    cp: Checkpoint<B129>,
    mut words: Vec<Value>,
) -> Result<Vec<Outcome<'a>>, String> {
    // Decode only the instruction being analyzed. decode_ldimm64 indexes its
    // local two-word list; the architectural PC in the frame remains absolute.
    let double = words.len() == 2;
    let decoded = if double {
        let first = words[0].clone();
        words.reverse(); // Sail list head is at the end of the vector.
        call_model(
            shared,
            frame,
            task_state,
            cp,
            "decode_ldimm64",
            &[Val::List(words), Val::I128(0), first],
        )?
    } else {
        call_model(shared, frame, task_state, cp, "ext_decode", &words)?
    };
    let mut executed = Vec::new();
    for (outcome, cp) in decoded {
        let (mut instruction, frame) = match outcome {
            Ok(pair) => pair,
            Err(e) => {
                executed.push((Err(e), cp));
                continue;
            }
        };
        if double {
            match instruction {
                Val::Ctor(ctor, body)
                    if shared.symtab.to_str_demangled(ctor).starts_with("zSome") =>
                {
                    instruction = *body
                }
                _ => {
                    executed.push((
                        Err(format!(
                            "model rejected LDDW: {}",
                            instruction.to_string(shared)
                        )),
                        cp,
                    ));
                    continue;
                }
            }
        }
        executed.extend(call_model(
            shared,
            &frame,
            task_state,
            cp,
            "execute",
            &[instruction],
        )?);
    }
    Ok(executed)
}

// Names below refer to fields of the model's ExecutionResult union. Scalar values
// reference the same SMT symbols as the register and memory relation.
fn outcome_values(
    shared: &State,
    result: &str,
    ret: &Value,
    regs: &Outputs,
) -> Result<BTreeMap<String, String>, String> {
    let Val::Ctor(_, payload) = ret else {
        return Err("expected ExecutionResult variant".into());
    };
    let mut fields = BTreeMap::new();
    match result {
        "Call_Request" | "Tail_Call_Request" => {
            let Val::Struct(tuple) = payload.as_ref() else {
                return Err(format!("invalid {result} payload"));
            };
            let mut members: Vec<_> = tuple
                .iter()
                .map(|(id, v)| (shared.symtab.to_str(*id), v))
                .collect();
            members.sort_by_key(|(key, _)| *key);
            let [(_, first), (_, second)] = members.as_slice() else {
                return Err(format!("invalid {result} tuple"));
            };
            if result == "Call_Request" {
                let Val::Enum(e) = first else {
                    return Err("invalid call kind".into());
                };
                let id = shared.type_info.enums[&e.enum_id.to_name()][e.member];
                fields.insert("kind".into(), zencode::decode(shared.symtab.to_str(id)));
                fields.insert("identifier".into(), relation::value_expr(second)?);
            } else {
                fields.insert("map".into(), relation::value_expr(first)?);
                fields.insert("index".into(), relation::value_expr(second)?);
            }
        }
        "Internal_Call_Request" => {
            fields.insert("relative_target".into(), relation::value_expr(payload)?);
        }
        "Stack_Free_Request" => {
            fields.insert("stack_top".into(), relation::value_expr(payload)?);
            fields.insert("return_pc".into(), relation::value_expr(&regs["pc"])?);
        }
        "Program_Exit" => {
            fields.insert("r0".into(), relation::value_expr(&regs["r0"])?);
        }
        _ => {}
    }
    Ok(fields)
}

fn run_entry<'a>(
    arch: &Initialized<'a, B129>,
    item: &Item,
    caller: bool,
) -> Result<Vec<PathResult>, String> {
    let shared = &arch.shared_state;
    let f = name(shared, "execute")?;
    let (params, ty, body) = shared.functions.get(&f).ok_or("missing execute body")?;
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::new(&ctx);
    let mut inputs = Inputs::new();
    let mut frame = Frame::new(f, params, ty, None, body);
    configure_entry(
        &mut frame,
        arch,
        &mut inputs,
        &mut solver,
        &item.steps[0],
        caller,
    )?;
    let memory = solver.declare_const(
        Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))),
        SourceLoc::unknown(),
    );
    inputs.insert("memory".into(), memory);
    for s in &item.steps {
        if s.symbolic_call_operand {
            fresh_input(&mut inputs, &mut solver, &call_label(s), 32);
        } else if let Some(b) = &s.binding {
            fresh_input(&mut inputs, &mut solver, &format!("binding.{b}"), 64);
        }
    }
    let mut active = vec![Branch {
        frame,
        checkpoint: smt::checkpoint(&mut solver),
        memory,
    }];
    let mut completed = vec![];
    let mut ids = vec![];
    let task_state = TaskState::new();
    for (index, step) in item.steps.iter().enumerate() {
        ids.push(step.id);
        let mut next = vec![];
        for branch in active {
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, branch.checkpoint);
            let event_count = solver.trace().to_vec().len();
            solver.add_event(smt::Event::Instr(Val::I64(
                i64::try_from(step.id).map_err(|_| "instruction ID overflow")?,
            )));
            let pc_reg = name(shared, "PC")?;
            if branch.frame.regs().get_last_if_initialized(pc_reg)
                != Some(&Val::I128(step.slot as i128))
            {
                return Err(format!(
                    "model PC at instruction {} differs from slot {}",
                    step.id, step.slot
                ));
            }
            let words = instruction_words(step, &inputs, &mut solver)?;
            let paths = execute_instruction(
                shared,
                &branch.frame,
                &task_state,
                smt::checkpoint(&mut solver),
                words,
            )?;
            for (outcome, cp) in paths {
                let ctx = smt::Context::new(smt::Config::new());
                let mut solver = Solver::from_checkpoint(&ctx, cp);
                let mem = relation::apply_memory(&mut solver, branch.memory, event_count)?;
                match solver.check_sat(SourceLoc::unknown()) {
                    SmtResult::Unsat => continue,
                    SmtResult::Unknown => {
                        return Err(format!("solver unknown at instruction {}", step.id));
                    }
                    SmtResult::Sat => {}
                }
                let mut output = PathResult {
                    instruction_ids: ids.clone(),
                    entry: if caller { "call_frame" } else { "local" }.into(),
                    pc: None,
                    comparison_taken: if item.boundary {
                        comparison_taken(shared, &solver)
                    } else {
                        None
                    },
                    symbolic_call_operand: step.symbolic_call_operand,
                    result: String::new(),
                    detail: String::new(),
                    values: BTreeMap::new(),
                    relation: None,
                    error: None,
                };
                match outcome {
                    Ok((ret, frame)) => {
                        output.result = match &ret {
                            Val::Ctor(n, _) => zencode::decode(shared.symtab.to_str_demangled(*n)),
                            _ => {
                                return Err(format!(
                                    "unexpected model result {}",
                                    ret.to_string(shared)
                                ));
                            }
                        };
                        output.detail = ret.to_string(shared);
                        let mut regs = Outputs::new();
                        for r in gprs() {
                            let val = frame
                                .regs()
                                .get_last_if_initialized(name(shared, &r)?)
                                .ok_or_else(|| format!("uninitialized {r}"))?;
                            regs.insert(r, val.clone());
                        }
                        let pc = frame
                            .regs()
                            .get_last_if_initialized(pc_reg)
                            .ok_or("uninitialized PC")?;
                        output.pc = match pc {
                            Val::I128(x) => Some(*x),
                            Val::I64(x) => Some(*x as i128),
                            _ => None,
                        };
                        regs.insert("pc".into(), pc.clone());
                        output.values = outcome_values(shared, &output.result, &ret, &regs)?;
                        if let Some((v, loc)) = frame.get_exception() {
                            output.error =
                                Some(format!("model exception at {loc}: {}", v.to_string(shared)));
                        } else if output.result == "Retire_Success" && index + 1 < item.steps.len()
                        {
                            next.push(Branch {
                                frame,
                                checkpoint: smt::checkpoint(&mut solver),
                                memory: mem,
                            });
                            continue;
                        } else if output.result == "Illegal_Instruction" {
                            output.error = Some(output.detail.clone());
                        }
                        regs.insert("memory".into(), Val::Symbolic(mem));
                        output.relation = Some(relation::capture(shared, &solver, &inputs, &regs)?);
                    }
                    Err(err) => {
                        output.result = "Error".into();
                        output.error = Some(err);
                        output.relation = Some(relation::capture(
                            shared,
                            &solver,
                            &inputs,
                            &Outputs::new(),
                        )?);
                    }
                }
                completed.push(output);
            }
        }
        active = next;
    }
    if completed.is_empty() {
        return Err("model produced no feasible paths".into());
    }
    Ok(completed)
}
