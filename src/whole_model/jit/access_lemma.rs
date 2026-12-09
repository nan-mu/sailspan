//! Check the memory summary against the original Jib access function.
use std::{
    collections::HashMap,
    ops::Range,
    sync::{Arc, Mutex},
};

use isla_lib::{
    executor::{self, Run, TaskId},
    smt::{Event, smtlib::Def as SmtDef},
};

use super::{
    Binding, Cp, Frame, FrozenFrame, StackRelocation, State, Term, Value, bv, context, define, eq,
    freeze_frame, fresh, name, prove, reg, slice, term, unfreeze_frame, zext,
};
use crate::{
    equivalence::Query,
    model::local_config,
    whole_model::{LEGACY_PACKET_EXTENT, MAX_PACKET_LENGTH, STACK_SIZE, vector},
};
use isla_lib::{
    bitvector::b129::B129,
    executor::TaskState,
    init::initialize_architecture,
    ir::{AssertionMode, IRTypeInfo, Name, Symtab, Val},
    ir_lexer::new_ir_lexer,
    ir_parser::IrParser,
    smt::{
        self, SmtResult, Solver, Sym,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use serde::Serialize;

const OBJECTS: [(&str, usize); 3] = [
    ("xdp_packet", MAX_PACKET_LENGTH),
    ("xdp_ctx_extra", 16),
    ("xdp_stack", STACK_SIZE),
];
const FIELDS: [(&str, u32); 6] = [
    ("kind", 8),
    ("offset", 64),
    ("width", 8),
    ("value", 64),
    ("map_id", 64),
    ("key", 32),
];

#[derive(Serialize)]
pub(super) struct AccessLemma {
    pub queries: Vec<Query>,
}

#[derive(Clone, Copy, Debug)]
enum Object {
    Packet = 0,
    Context = 1,
    Stack = 2,
}

#[derive(Clone, Copy)]
struct Case {
    object: Object,
    width: u32,
    write: bool,
}

struct Layout<'a> {
    label: &'static str,
    binding: &'a Binding,
    extent: u64,
    stack: Range<u64>,
}

impl Layout<'_> {
    fn bounds(&self, case: Case) -> (u64, Range<u64>) {
        match case.object {
            Object::Packet => (self.binding.packet_base, 0..self.extent),
            Object::Context => (
                self.binding.ctx_base,
                if case.write { 8..16 } else { 0..16 },
            ),
            Object::Stack => {
                let base = self.binding.stack_top - STACK_SIZE as u64;
                (base, self.stack.start - base..self.stack.end - base)
            }
        }
    }
}

pub(super) fn check(
    ir: &str,
    left: &Binding,
    right: &Binding,
    capacity: usize,
    relocation: &StackRelocation,
) -> Result<AccessLemma, String> {
    // validate_binding has already checked each physical object and the full
    // packet extent. Include the whole JIT frame, covering relocated data as
    // well as private save/spill slots at every width used by the fragments.
    let layouts = layouts(left, right, capacity, relocation);
    let cases = layouts.iter().flat_map(|layout| {
        access_cases(layout).filter(|(_, case)| {
            layout.label == "eBPF"
                || left.stack_top != right.stack_top
                || matches!(case.object, Object::Stack)
        })
    });
    check_cases(ir, "access", cases)
}

pub(super) fn check_upstream(
    left: (&str, &Binding),
    right: (&str, &Binding),
    capacity: usize,
    relocation: &StackRelocation,
) -> Result<AccessLemma, String> {
    let layouts = layouts(left.1, right.1, capacity, relocation);
    let mut queries = check_cases(left.0, "xdp_access", access_cases(&layouts[0]))?.queries;
    queries.extend(check_cases(right.0, "xdp_access", access_cases(&layouts[1]))?.queries);
    Ok(AccessLemma { queries })
}

fn layouts<'a>(
    left: &'a Binding,
    right: &'a Binding,
    capacity: usize,
    relocation: &StackRelocation,
) -> [Layout<'a>; 2] {
    let extent = capacity.max(LEGACY_PACKET_EXTENT) as u64;
    [
        Layout {
            label: "eBPF",
            binding: left,
            extent,
            stack: relocation.source_data.clone(),
        },
        Layout {
            label: "RV32",
            binding: right,
            extent,
            stack: relocation.native_data.start..right.stack_top,
        },
    ]
}

fn access_cases<'a>(layout: &'a Layout<'a>) -> impl Iterator<Item = (&'a Layout<'a>, Case)> {
    [Object::Packet, Object::Context, Object::Stack]
        .into_iter()
        .flat_map(move |object| {
            [1, 2, 4, 8].into_iter().flat_map(move |width| {
                [false, true].into_iter().map(move |write| {
                    (
                        layout,
                        Case {
                            object,
                            width,
                            write,
                        },
                    )
                })
            })
        })
}

fn check_cases<'a>(
    ir: &str,
    function: &str,
    cases: impl IntoIterator<Item = (&'a Layout<'a>, Case)>,
) -> Result<AccessLemma, String> {
    let mut symbols = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(ir))
        .map_err(|e| e.to_string())?;
    // Only replace the byte-vector primitives. The real Jib access, emit,
    // bounds checks, and any callees execute in this separate architecture.
    vector::install::<false>(&mut defs, true, &[]);
    let pc = symbols.get("zxdp_pc").ok_or("missing Sail xdp_pc")?;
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
    let access = name(shared, function)?;
    let (params, ty, body) = shared
        .functions
        .get(&access)
        .ok_or("missing Sail access body")?;
    let mut base = Frame::new(access, params, ty, None, body);
    base.add_regs(&arch.regs).add_lets(&arch.lets);
    let base = freeze_frame(&base);
    let ctx = context();
    let mut queries = Vec::new();
    for (layout, case) in cases {
        let purpose = format!(
            "{} original Jib access {:?} {} {}",
            layout.label,
            case.object,
            if case.write { "write" } else { "read" },
            case.width
        );
        check_case(
            shared,
            (access, &base),
            &ctx,
            layout,
            case,
            &purpose,
            &mut queries,
        )
        .map_err(|detail| format!("{purpose}: {detail}"))?;
    }
    Ok(AccessLemma { queries })
}

fn add(left: Term, right: Term) -> Term {
    Exp::Bvadd(Box::new(left), Box::new(right))
}

fn ule(left: Term, right: Term) -> Term {
    Exp::Bvule(Box::new(left), Box::new(right))
}

fn symbol(value: &Value) -> Result<Sym, String> {
    match value {
        Val::Symbolic(sym) => Ok(*sym),
        _ => Err("expected a symbolic byte array".into()),
    }
}

fn struct_fields(shared: &State, values: [Value; 6]) -> Result<Value, String> {
    Ok(Val::Struct(
        FIELDS
            .iter()
            .zip(values)
            .map(|((member, _), value)| Ok((name(shared, member)?, value)))
            .collect::<Result<_, String>>()?,
    ))
}

fn check_case<'a>(
    shared: &State<'a>,
    access: (Name, &FrozenFrame<'a, B129>),
    ctx: &smt::Context,
    layout: &Layout<'_>,
    case: Case,
    purpose: &str,
    queries: &mut Vec<Query>,
) -> Result<(), String> {
    let mut frame = unfreeze_frame(access.1);
    let mut solver = Solver::new(ctx);
    let len = fresh(&mut solver, 64);
    let offset = term(&fresh(&mut solver, 64))?;
    let input = fresh(&mut solver, 64);
    let word = fresh(&mut solver, 64);
    let (address_base, range) = layout.bounds(case);
    let width = u64::from(case.width);
    solver.assert(ule(term(&len)?, bits64(layout.extent, 64)));
    solver.assert(ule(bits64(range.start, 64), offset.clone()));
    solver.assert(ule(offset.clone(), bits64(range.end - width, 64)));
    if matches!(case.object, Object::Packet) {
        solver.assert(ule(add(offset.clone(), bits64(width, 64)), term(&len)?));
    }
    let address = define(&mut solver, add(bits64(address_base, 64), offset.clone()));
    if solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat {
        return Err("missing satisfiable access premise".into());
    }
    let object_regs = OBJECTS
        .map(|(register, _)| name(shared, register))
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let memory = [(); OBJECTS.len()].map(|_| vector::arbitrary_packet(&mut solver));
    let events = [name(shared, "xdp_event")?, name(shared, "xdp_event2")?];
    let empty_event = struct_fields(shared, FIELDS.map(|(_, width)| bv(0, width)))?;
    let mut modeled_regs = object_regs.clone();
    for (ident, value) in [
        ("xdp_packet_base", bv(layout.binding.packet_base, 64)),
        ("xdp_ctx_base", bv(layout.binding.ctx_base, 64)),
        ("xdp_stack_top", bv(layout.binding.stack_top, 64)),
        ("xdp_packet_extent", bv(layout.extent, 64)),
        ("xdp_len", len.clone()),
        ("xdp_map_base", bv(0, 64)),
        ("xdp_rodata_base", bv(0, 64)),
        ("xdp_rodata_len", bv(0, 64)),
        ("xdp_event", empty_event.clone()),
        ("xdp_event2", empty_event),
    ] {
        let register = name(shared, ident)?;
        frame.regs_mut().assign(register, value, shared);
        modeled_regs.push(register);
    }
    for (&reg, bytes) in object_regs.iter().zip(memory.iter().cloned()) {
        frame.regs_mut().assign(reg, bytes, shared);
    }

    let expected = Expected::new(case, &memory, offset, term(&input)?, term(&len)?, layout)?;
    let initial = smt::checkpoint(&mut solver);
    let params = [
        address,
        Val::I64(i64::from(case.width)),
        Val::Bool(case.write),
        input,
        word,
    ];
    let outcomes = execute_access(shared, access.0, &frame, &params, initial.clone())?;
    let prefix = initial
        .trace()
        .as_ref()
        .map_or(0, |trace| trace.to_vec().len());
    let mut covered = Exp::Bool(false);
    let mut coverage = Solver::from_checkpoint(ctx, initial);
    for (index, (run, checkpoint)) in outcomes.into_iter().enumerate() {
        let mut path = Solver::from_checkpoint(ctx, checkpoint);
        match path.check_sat(SourceLoc::unknown()) {
            SmtResult::Unsat => continue,
            SmtResult::Unknown => return Err("unknown Sail access path feasibility".into()),
            SmtResult::Sat => {}
        }
        let (Run::Finished(result), after) = run? else {
            return Err("feasible Sail access did not return".into());
        };
        if after.get_exception().is_some() {
            return Err("feasible Sail access raised an exception".into());
        }
        let mut checks = expected.postconditions(shared, &after, result, &object_regs, &events)?;
        let trace = path.trace().to_vec();
        let delta = trace
            .len()
            .checked_sub(prefix)
            .ok_or("invalid Sail access trace")?;
        let mut observation_writes = Vec::new();
        let mut arrays = memory
            .iter()
            .zip(OBJECTS)
            .map(|(arr, (_, size))| Ok((symbol(arr)?, size as u64)))
            .collect::<Result<HashMap<_, _>, String>>()?;
        let mut renamed = HashMap::new();
        let mut guard = Exp::Bool(true);
        for event in trace[..delta].iter().rev() {
            match event {
                Event::Smt(SmtDef::DefineConst(sym, rhs), ..) => {
                    // Array lowering checks the packet-wide bound. Also check
                    // the smaller finite context and stack bounds at each use.
                    if let Exp::Select(array, addr) | Exp::Store(array, addr, _) = rhs {
                        let Exp::Var(array) = array.as_ref() else {
                            return Err("unknown byte array origin".into());
                        };
                        let size = *arrays.get(array).ok_or("unknown byte array origin")?;
                        checks.push((
                            "finite byte-vector bound",
                            Exp::Bvult(addr.clone(), Box::new(bits64(size, 128))),
                        ));
                        if matches!(rhs, Exp::Store(..)) {
                            arrays.insert(*sym, size);
                        }
                    }
                    // The executor can reuse IDs on different paths. Rename
                    // their definitions while preserving the common inputs.
                    let expr = rename(rhs, &renamed);
                    renamed.insert(*sym, coverage.define_const(expr, SourceLoc::unknown()));
                }
                Event::Smt(SmtDef::Assert(expr), ..) => {
                    let expr = rename(expr, &renamed);
                    guard = Exp::And(Box::new(guard), Box::new(expr));
                }
                Event::Smt(..) => {
                    return Err("Sail access introduced an unexpected free symbol".into());
                }
                Event::WriteReg(id, fields, _) if events.contains(id) && fields.is_empty() => {
                    observation_writes.push(*id)
                }
                Event::WriteReg(id, _, _)
                    if *id == object_regs[case.object as usize] && case.write => {}
                Event::WriteReg(id, _, _) => {
                    return Err(format!(
                        "unexpected Sail access write to {}",
                        shared.symtab.to_str(*id)
                    ));
                }
                Event::ReadReg(id, _, _) if !modeled_regs.contains(id) => {
                    return Err(format!(
                        "unexpected Sail access read of {}",
                        shared.symtab.to_str(*id)
                    ));
                }
                Event::ReadMem { .. }
                | Event::WriteMem { .. }
                | Event::Abstract { .. }
                | Event::UseFunAssumption { .. } => {
                    return Err("unmodeled effect in Sail access".into());
                }
                _ => {}
            }
        }
        let expected_writes = if expected.emits { &events[..1] } else { &[] };
        if observation_writes != expected_writes {
            return Err("unexpected number or order of Sail observations".into());
        }
        queries.push(prove(
            shared,
            &mut path,
            checks,
            format!("{purpose} successor {index}"),
        )?);
        covered = Exp::Or(Box::new(covered), Box::new(guard));
    }
    queries.push(prove(
        shared,
        &mut coverage,
        vec![("access successor coverage", covered)],
        format!("{purpose} coverage"),
    )?);
    Ok(())
}

fn rename(expr: &Term, renamed: &HashMap<Sym, Sym>) -> Term {
    expr.map_var(&mut |var| {
        Ok::<_, std::convert::Infallible>(Exp::Var(*renamed.get(var).unwrap_or(var)))
    })
    .unwrap()
}

type AccessOutcome<'a> = (Result<(Run<B129>, Frame<'a>), String>, Cp);

fn execute_access<'a>(
    shared: &State<'a>,
    access: Name,
    frame: &Frame<'a>,
    params: &[Value],
    initial: Cp,
) -> Result<Vec<AccessOutcome<'a>>, String> {
    let (names, ty, body) = &shared.functions[&access];
    let call = frame.new_call(access, names, ty, Some(params), body);
    let task_state = TaskState::new();
    let task = call.task_with_checkpoint(TaskId::fresh(), &task_state, initial);
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    executor::start_multi(
        1,
        Some(10),
        vec![task],
        shared,
        outcomes.clone(),
        &|_, _, run, _, mut solver, outcomes| {
            outcomes.lock().unwrap().push((
                run.map_err(|(error, _)| error.to_string()),
                smt::checkpoint(&mut solver),
            ));
        },
    );
    Arc::try_unwrap(outcomes)
        .map_err(|_| "unfinished Sail access tasks".into())
        .map(|outcomes| outcomes.into_inner().unwrap())
}

struct Expected {
    result: Term,
    memory: [Term; 3],
    events: [[Term; 6]; 2],
    emits: bool,
}

impl Expected {
    fn postconditions(
        &self,
        shared: &State,
        after: &Frame,
        result: Value,
        object_regs: &[Name],
        events: &[Name; 2],
    ) -> Result<Vec<(&'static str, Term)>, String> {
        let mut checks = vec![("return value", eq(term(&result)?, self.result.clone()))];
        for (&register, expected) in object_regs.iter().zip(&self.memory) {
            let actual = reg(after, register).ok_or("missing post-access byte array")?;
            checks.push((
                "whole memory update",
                eq(Exp::Var(symbol(actual)?), expected.clone()),
            ));
        }
        for (slot, values) in events.iter().zip(&self.events) {
            let Some(Val::Struct(actual)) = reg(after, *slot) else {
                return Err("missing post-access observation".into());
            };
            if actual.len() != FIELDS.len() {
                return Err("unexpected fields in post-access observation".into());
            }
            for ((member, _), expected) in FIELDS.iter().zip(values) {
                let value = actual
                    .get(&name(shared, member)?)
                    .ok_or("missing observation field")?;
                checks.push(("ordered observation", eq(term(value)?, expected.clone())));
            }
        }
        Ok(checks)
    }

    fn new(
        case: Case,
        memory: &[Value; 3],
        offset: Term,
        input: Term,
        len: Term,
        layout: &Layout<'_>,
    ) -> Result<Self, String> {
        let mut memory = [term(&memory[0])?, term(&memory[1])?, term(&memory[2])?];
        let object = &mut memory[case.object as usize];
        let mut result = bits64(0, 64);
        let header = Exp::Concat(
            Box::new(slice(
                add(bits64(layout.binding.packet_base, 64), len),
                0,
                32,
            )),
            Box::new(bits64(layout.binding.packet_base, 32)),
        );
        if case.write {
            for i in 0..case.width {
                let index =
                    Exp::ZeroExtend(64, Box::new(add(offset.clone(), bits64(u64::from(i), 64))));
                *object = Exp::Store(
                    Box::new(object.clone()),
                    Box::new(index),
                    Box::new(slice(input.clone(), i * 8, 8)),
                );
            }
        } else {
            let bytes = (0..case.width)
                .map(|i| {
                    let index = add(offset.clone(), bits64(u64::from(i), 64));
                    let data = Exp::Select(
                        Box::new(object.clone()),
                        Box::new(Exp::ZeroExtend(64, Box::new(index.clone()))),
                    );
                    if matches!(case.object, Object::Context) {
                        let shift = Exp::Bvshl(Box::new(index.clone()), Box::new(bits64(3, 64)));
                        let header_byte =
                            slice(Exp::Bvlshr(Box::new(header.clone()), Box::new(shift)), 0, 8);
                        Exp::Ite(
                            Box::new(Exp::Bvult(Box::new(index), Box::new(bits64(8, 64)))),
                            Box::new(header_byte),
                            Box::new(data),
                        )
                    } else {
                        data
                    }
                })
                .reduce(|low, high| Exp::Concat(Box::new(high), Box::new(low)))
                .ok_or("empty access")?;
            result = zext(bytes, case.width * 8);
        }
        let mut events = [(); 2].map(|_| FIELDS.map(|(_, width)| bits64(0, width)));
        let kind = match (case.write, case.object) {
            (true, Object::Packet) => 2,
            (true, Object::Context) => 3,
            _ => 0,
        };
        if kind != 0 {
            events[0][0] = bits64(kind, 8);
            events[0][1] = offset;
            events[0][2] = bits64(u64::from(case.width), 8);
            events[0][3] = zext(slice(input, 0, case.width * 8), case.width * 8);
        }
        Ok(Self {
            result,
            memory,
            events,
            emits: kind != 0,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::BPF_STACK;
    use super::*;
    use crate::whole_model::Isa;

    const IR: &str = include_str!("../../../model/xdp.ir");

    #[test]
    fn original_packet_access_matches_summary() {
        let binding = Binding::new(Isa::Ebpf, "test".into());
        let layout = Layout {
            label: "test",
            binding: &binding,
            extent: 4096,
            stack: binding.stack_top - BPF_STACK..binding.stack_top,
        };
        let case = Case {
            object: Object::Packet,
            width: 4,
            write: true,
        };
        let proof = check_cases(IR, "access", [(&layout, case)]).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(proof.queries.len(), 2);
    }

    #[test]
    fn original_access_matches_summary_at_each_width_and_object() {
        let left = Binding::new(Isa::Ebpf, "test".into());
        let mut right = Binding::new(Isa::Rv32, "test".into());
        right.stack_top = 0x8000;
        let relocation = StackRelocation::new(left.stack_top, right.stack_top).unwrap();
        let proof = check(IR, &left, &right, 4096, &relocation).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(
            proof
                .queries
                .iter()
                .filter(|q| q.purpose.ends_with(" coverage"))
                .count(),
            48
        );
        assert!(proof.queries.iter().all(|q| q.result == "unsat"));
        eprintln!(
            "Checked 48 access premises, {} successor and coverage queries",
            proof.queries.len()
        );
    }

    #[test]
    fn upstream_access_matches_summary_in_both_jib_models() {
        let models = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("model");
        let ebpf = std::fs::read_to_string(models.join("ebpf-xdp.ir")).unwrap();
        let rv32 = std::fs::read_to_string(models.join("rv32-xdp.ir")).unwrap();
        let mut left = Binding::new(Isa::Ebpf, "test".into());
        left.packet_base = 0x20000;
        left.ctx_base = 0x30000;
        left.stack_top = 0x40000;
        let right = Binding {
            isa: Isa::Rv32,
            ..left.clone()
        };
        let relocation = StackRelocation::new(left.stack_top, right.stack_top).unwrap();
        let proof = check_upstream((&ebpf, &left), (&rv32, &right), 8258, &relocation)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(
            proof
                .queries
                .iter()
                .filter(|q| q.purpose.ends_with(" coverage"))
                .count(),
            48
        );
        assert!(proof.queries.iter().all(|q| q.result == "unsat"));

        let (prefix, rest) = rv32.split_once("fn zxdp_access(").unwrap();
        let (body, suffix) = rest.split_once("\n}\n").unwrap();
        assert_eq!(body.matches("zxdp_emit(0x02,").count(), 1);
        let mutated = format!(
            "{prefix}fn zxdp_access({}\n}}\n{suffix}",
            body.replace("zxdp_emit(0x02,", "zxdp_emit(0x03,")
        );
        let layout = Layout {
            label: "RV32",
            binding: &right,
            extent: 8258,
            stack: relocation.native_data.start..right.stack_top,
        };
        let case = Case {
            object: Object::Packet,
            width: 4,
            write: true,
        };
        let error = check_cases(&mutated, "xdp_access", [(&layout, case)])
            .err()
            .expect("the altered native packet observation must fail");
        assert!(
            error.contains("countermodel to local ordered observation"),
            "{error}"
        );
    }

    #[test]
    fn actual_jib_effect_mutations_fail_the_access_lemma() {
        let binding = Binding::new(Isa::Ebpf, "test".into());
        let layout = Layout {
            label: "mutation",
            binding: &binding,
            extent: 4096,
            stack: binding.stack_top - BPF_STACK..binding.stack_top,
        };
        let case = Case {
            object: Object::Packet,
            width: 4,
            write: true,
        };
        let (prefix, tail) = IR.split_once("fn zaccess(").unwrap();
        let (body, rest) = tail.split_once("\n}\n").unwrap();
        assert_eq!(body.matches("zemit(0x02,").count(), 1);
        let bad_emit = body.replace("zemit(0x02,", "zemit(0x03,");
        let bad_return = rewrite_lines(body, |line| {
            line.trim_start()
                .starts_with("return = ")
                .then_some("  return = 0x0000000000000001;".into())
        });
        let bad_store = rewrite_lines(body, |line| {
            if line.contains("= zplain_vector_updatezIB8zK(") {
                let (call, _) = line.split_once(')').unwrap();
                let (args, _) = call.rsplit_once(',').unwrap();
                Some(format!("{args}, 0xff);"))
            } else {
                None
            }
        });
        let bad_bounds = rewrite_lines(body, |line| {
            line.trim_end_matches(';')
                .split(" `")
                .next()
                .is_some_and(|code| code.trim_end().ends_with(" = zxdp_len"))
                .then(|| line.replacen(" = zxdp_len", " = 0x0000000000000000", 1))
        });
        let bad_successor = rewrite_lines(body, |line| {
            line.trim_start()
                .starts_with("return = ")
                .then_some("  exit zexit;".into())
        });
        for (changed, expected) in [
            (bad_emit, "countermodel to local ordered observation"),
            (bad_return, "countermodel to local return value"),
            (bad_store, "countermodel to local whole memory update"),
            (bad_bounds, "countermodel to local whole memory update"),
            (bad_successor, "feasible Sail access did not return"),
        ] {
            let mutated = format!("{prefix}fn zaccess({changed}\n}}\n{rest}");
            assert_ne!(mutated, IR);
            let error = check_cases(&mutated, "access", [(&layout, case)])
                .err()
                .expect("semantic mutation must fail");
            assert!(error.contains(expected), "{error}");
            eprintln!("{error}");
        }
        let (prefix, tail) = IR.split_once("fn zemit(").unwrap();
        let (body, rest) = tail.split_once("\n}\n").unwrap();
        assert_eq!(body.matches("zxdp_event = ").count(), 1);
        let changed_slot = body.replace("zxdp_event = ", "zxdp_event2 = ");
        let mutated = format!("{prefix}fn zemit({changed_slot}\n}}\n{rest}");
        let error = check_cases(&mutated, "access", [(&layout, case)])
            .err()
            .expect("reordered observation must fail");
        assert!(
            error.contains("unexpected number or order of Sail observations"),
            "{error}"
        );
        eprintln!("{error}");
    }

    fn rewrite_lines(body: &str, rewrite: impl Fn(&str) -> Option<String>) -> String {
        body.lines()
            .map(|line| rewrite(line).unwrap_or_else(|| line.into()))
            .collect::<Vec<_>>()
            .join("\n")
    }
}
