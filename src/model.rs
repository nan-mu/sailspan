use std::cell::RefCell;

use isla_lib::bitvector::b129::B129;
use isla_lib::config::{ISAConfig, Tool};
use isla_lib::executor::{self, LocalFrame, Run, TaskId, TaskState};
use isla_lib::ir::{Name, SharedState, Symtab, Val};
use isla_lib::smt::{self, Checkpoint, Solver};
use isla_lib::zencode;
pub(crate) mod memory;

pub(crate) fn panic_detail(panic: Box<dyn std::any::Any + Send>) -> String {
    let message = panic
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| panic.downcast_ref::<&str>().copied())
        .unwrap_or("unknown error");
    format!("Isla model execution failed: {message}")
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

pub(crate) fn name(shared: &State, ident: &str) -> Result<Name, String> {
    shared
        .symtab
        .get(&zencode::encode(ident))
        .ok_or_else(|| format!("missing model identifier {ident}"))
}

// The pinned model calls finish_jmp_cmp for both arms and jump_by_off16
// only for the taken arm. This trace survives even when both PCs are equal.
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
