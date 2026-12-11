use super::*;
use crate::whole_model::{
    Binding, InitialMode, Isa, MAX_PACKET_LENGTH, image::Instruction, with_initial,
};
use isla_lib::primop_util::smt_value;
use isla_lib::smt::{
    Event, Sym,
    smtlib::{Exp, Ty, bits64},
};

struct LoopBody {
    isa: Isa,
    code: &'static [u8],
    start: u64,
    branch: u64,
    exit: u64,
}

const EBPF: LoopBody = LoopBody {
    isa: Isa::Ebpf,
    code: include_bytes!("../../tests/fixtures/upstream_xdp/noop-loop.ebpf.bin"),
    start: 1368,
    branch: 1520,
    exit: 1528,
};

const RV32: LoopBody = LoopBody {
    isa: Isa::Rv32,
    code: include_bytes!("../../tests/fixtures/upstream_xdp/noop-loop.rv32.bin"),
    start: 3024,
    branch: 3352,
    exit: 3364,
};

impl LoopBody {
    fn image(&self, stall: bool) -> Image {
        let width = if matches!(self.isa, Isa::Ebpf) { 8 } else { 4 };
        let instructions = self
            .code
            .chunks_exact(width)
            .enumerate()
            .map(|(i, bytes)| {
                let pc = self.start + (i * width) as u64;
                let mut word = [0; 8];
                word[..width].copy_from_slice(bytes);
                if stall {
                    assert!(matches!(self.isa, Isa::Rv32));
                    if pc == 3316 {
                        // addi t2, t2, 1 -> addi t2, t2, 0
                        assert_eq!(word[2], 0x13);
                        word[2] = 0x03;
                    }
                }
                (
                    pc,
                    Instruction {
                        word: u64::from_le_bytes(word),
                        extra: if matches!(self.isa, Isa::Rv32) { 4 } else { 0 },
                        file_offset: pc,
                        unresolved: None,
                        read_only_offset: None,
                    },
                )
            })
            .collect();
        Image {
            entry: self.start,
            instructions,
            regions: Default::default(),
            rodata: None,
            jit_frame: false,
            zero_helper_calls: Default::default(),
        }
    }
}

fn variable(sym: Sym) -> Box<Exp<Sym>> {
    Box::new(Exp::Var(sym))
}

fn literal(value: u64, width: u32) -> Box<Exp<Sym>> {
    Box::new(bits64(value, width))
}

fn seed<'a>(
    shared: &State<'a>,
    mut state: MachineState<'a>,
    inputs: &Inputs,
    binding: &Binding,
    limits: std::ops::RangeInclusive<u64>,
    counter: Option<u64>,
) -> (MachineState<'a>, Sym, Sym) {
    let loc = SourceLoc::unknown();
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, state.checkpoint.clone());

    let n = solver.declare_const(Ty::BitVec(32), loc);
    let i = solver.declare_const(Ty::BitVec(32), loc);
    let hash = solver.declare_const(Ty::BitVec(32), loc);
    solver.assert(Exp::Bvuge(variable(n), literal(*limits.start(), 32)));
    solver.assert(Exp::Bvule(variable(n), literal(*limits.end(), 32)));
    solver.assert(Exp::Bvult(variable(i), variable(n)));
    if let Some(counter) = counter {
        solver.assert_eq(Exp::Var(i), bits64(counter, 32));
    }
    solver.assert_eq(Exp::Var(inputs["packet_length"]), bits64(8258, 64));

    let packet = name(shared, "xdp_packet").unwrap();
    let Some(Value::Symbolic(array)) = reg(&state.frame, packet) else {
        panic!("missing symbolic packet array");
    };
    for index in 12..16 {
        solver.assert_eq(
            Exp::Select(variable(*array), literal(index, 128)),
            bits64(0, 8),
        );
    }

    let mirror = name(shared, "xdp_regs").unwrap();
    let Some(Value::Vector(mut values)) = reg(&state.frame, mirror).cloned() else {
        panic!("missing mirrored GPRs");
    };
    if matches!(binding.isa, Isa::Ebpf) {
        values[2] = bv(binding.packet_base, 64);
        values[5] = Value::Symbolic(solver.define_const(Exp::ZeroExtend(32, variable(n)), loc));
        values[6] = Value::Symbolic(solver.define_const(Exp::ZeroExtend(32, variable(i)), loc));
        values[8] = Value::Symbolic(solver.define_const(Exp::ZeroExtend(32, variable(hash)), loc));
        for i in [2, 5, 6, 8] {
            state.frame.regs_mut().assign(
                name(shared, &format!("r{i}")).unwrap(),
                values[i].clone(),
                shared,
            );
        }
    } else {
        let top = binding.stack_top;
        for (i, value, exported) in [
            (2, bv(top - 592, 32), bv(top - 592, 64)),
            (8, bv(top, 32), bv(top, 64)),
            (12, bv(binding.packet_base, 32), bv(binding.packet_base, 64)),
            (
                19,
                Value::Symbolic(n),
                Value::Symbolic(solver.define_const(Exp::ZeroExtend(32, variable(n)), loc)),
            ),
        ] {
            values[i] = exported;
            state
                .frame
                .regs_mut()
                .assign(name(shared, &format!("x{i}")).unwrap(), value, shared);
        }
        let stack_reg = name(shared, "xdp_stack").unwrap();
        let Some(Value::Vector(mut stack)) = reg(&state.frame, stack_reg).cloned() else {
            panic!("missing XDP stack");
        };
        let last = stack.len();
        for (offset, value) in [(44, i), (60, hash)] {
            for byte in 0..4 {
                let lo = 8 * byte as u32;
                stack[last - offset + byte] = Value::Symbolic(
                    solver.define_const(Exp::Extract(lo + 7, lo, variable(value)), loc),
                );
            }
        }
        state
            .frame
            .regs_mut()
            .assign(stack_reg, Value::Vector(stack), shared);
    }
    state
        .frame
        .regs_mut()
        .assign(mirror, Value::Vector(values), shared);
    (
        MachineState::new(state.frame, smt::checkpoint(&mut solver)),
        i,
        n,
    )
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LoopEdge {
    Back,
    Exit,
}

fn paths<'a>(
    body: &LoopBody,
    evaluator: &mut Evaluator<'a, '_>,
    initial: MachineState<'a>,
) -> Vec<(LoopEdge, MachineState<'a>)> {
    let mut pending = vec![(body.start, initial)];
    let mut edges = Vec::new();
    while let Some((pc, state)) = pending.pop() {
        assert!(
            evaluator.image.instructions.contains_key(&pc),
            "unexpected PC {pc}"
        );
        let input = LocalInput {
            state,
            remaining_steps: 100,
        };
        let mut branch_forks = Vec::new();
        let steps = evaluator
            .instruction_observed(pc, input, |prior, solver| {
                if pc == body.branch {
                    let before = prior.checkpoint().trace().as_ref().unwrap().to_vec().len();
                    let trace = solver.trace().to_vec();
                    branch_forks.push(
                        trace[..trace.len() - before]
                            .iter()
                            .any(|event| matches!(event, Event::Fork(..))),
                    );
                }
                Ok(())
            })
            .unwrap();
        assert!(!steps.is_empty(), "live path lost at PC {pc}");
        if pc == body.branch {
            assert!(
                !branch_forks.is_empty(),
                "Isla did not resolve the loop branch at {pc}"
            );
            eprintln!(
                "{:?} branch PC {pc} produced {} feasible paths, solver fork {branch_forks:?}",
                body.isa,
                branch_forks.len()
            );
            assert_eq!(
                branch_forks.iter().any(|&forked| forked),
                branch_forks.len() > 1
            );
        }
        for step in steps {
            assert!(step.observations.is_empty(), "unexpected loop observation");
            match step.transfer {
                Transfer::Continue {
                    state,
                    target: Some(target),
                } if target == body.start => {
                    edges.push((LoopEdge::Back, *state));
                }
                Transfer::Continue {
                    state,
                    target: Some(target),
                } if target == body.exit => {
                    edges.push((LoopEdge::Exit, *state));
                }
                Transfer::Continue {
                    state,
                    target: Some(target),
                } => {
                    pending.push((target, *state));
                }
                Transfer::Unresolved { detail, .. } => {
                    panic!("unresolved Sail step at {pc}: {detail}")
                }
                _ => panic!("missing actual Sail successor at {pc}"),
            }
        }
    }
    edges.sort_by(|a, b| a.0.cmp(&b.0));
    edges
}

fn rank_violation(
    shared: &State,
    state: &MachineState,
    isa: Isa,
    old_counter: Sym,
    old_limit: Sym,
) -> SmtResult {
    let loc = SourceLoc::unknown();
    let read = |register| {
        smt_value(
            reg(&state.frame, name(shared, register).unwrap()).unwrap(),
            loc,
        )
        .unwrap()
    };
    let (counter, limit) = match isa {
        Isa::Ebpf => (
            Exp::Extract(31, 0, Box::new(read("r6"))),
            Exp::Extract(31, 0, Box::new(read("r5"))),
        ),
        Isa::Rv32 => {
            let Some(Value::Vector(stack)) = reg(&state.frame, name(shared, "xdp_stack").unwrap())
            else {
                panic!("missing target stack");
            };
            let offset = stack.len() - 44;
            let counter = stack[offset..offset + 4]
                .iter()
                .rev()
                .map(|byte| smt_value(byte, loc).unwrap())
                .reduce(|high, low| Exp::Concat(Box::new(high), Box::new(low)))
                .unwrap();
            (counter, read("x19"))
        }
    };
    let invariant = Exp::And(
        Box::new(Exp::Eq(Box::new(limit.clone()), variable(old_limit))),
        Box::new(Exp::Bvult(
            Box::new(counter.clone()),
            Box::new(limit.clone()),
        )),
    );
    let rank_decreases = Exp::Bvult(
        Box::new(Exp::Bvsub(Box::new(limit), Box::new(counter))),
        Box::new(Exp::Bvsub(variable(old_limit), variable(old_counter))),
    );
    let violation = Exp::Not(Box::new(Exp::And(
        Box::new(invariant),
        Box::new(rank_decreases),
    )));
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::from_checkpoint(&ctx, state.checkpoint.clone());
    assert_eq!(solver.check_sat(loc), SmtResult::Sat);
    let result = solver.check_sat_with(&violation, loc);
    eprintln!("{isa:?} accepted backedge: Z3 rank violation {result:?}");
    result
}

fn check(
    body: &LoopBody,
    stall: bool,
    limits_n: std::ops::RangeInclusive<u64>,
    counter: Option<u64>,
    expected: &[&[LoopEdge]],
) {
    let image = body.image(stall);
    let mut binding = Binding::new(body.isa, body.start.to_string());
    binding.packet_base = 0x20000;
    let limits = Limits {
        packet_capacity: MAX_PACKET_LENGTH,
        ..Limits::default()
    };
    let model = match body.isa {
        Isa::Ebpf => "ebpf-xdp.ir",
        Isa::Rv32 => "rv32-xdp.ir",
    };
    let model = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("model")
            .join(model),
    )
    .unwrap();
    with_initial(
        &model,
        &image,
        &binding,
        &limits,
        None,
        InitialMode::Ranked,
        |shared, inputs, isa, pc, init| {
            let mut evaluator = Evaluator {
                shared,
                image: &image,
                pc,
                isa,
                packet: None,
                inference_interface: None,
                events: [name(shared, "xdp_event")?, name(shared, "xdp_event2")?],
                task: TaskState::new().with_zero_announce_exit(false),
                remaining_expansions: 200,
            };
            let (initial, i, n) = seed(shared, init, inputs, &binding, limits_n, counter);
            let mut next = Some(initial);
            for want in expected {
                let report = paths(body, &mut evaluator, next.take().unwrap());
                assert!(
                    report.iter().map(|(edge, _)| edge).eq(want.iter()),
                    "{:?}: expected {want:?}, got {:?}",
                    body.isa,
                    report.iter().map(|(edge, _)| edge).collect::<Vec<_>>()
                );
                if counter.is_none() || stall {
                    for (edge, state) in &report {
                        if *edge == LoopEdge::Back {
                            let expected = if stall {
                                SmtResult::Sat
                            } else {
                                SmtResult::Unsat
                            };
                            assert_eq!(rank_violation(shared, state, body.isa, i, n), expected);
                        }
                    }
                }
                next = report
                    .into_iter()
                    .find_map(|(edge, state)| (edge == LoopEdge::Back).then_some(state));
            }
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn noop_symbolic_loop_exit_uses_islas_live_path() {
    for body in [&EBPF, &RV32] {
        check(
            body,
            false,
            65535..=65536,
            Some(65534),
            &[&[LoopEdge::Back, LoopEdge::Exit], &[LoopEdge::Exit]],
        );
        check(
            body,
            false,
            1..=65536,
            None,
            &[&[LoopEdge::Back, LoopEdge::Exit]],
        );
    }
}

#[test]
fn noop_loop_rejects_a_stalled_counter() {
    check(
        &RV32,
        true,
        65535..=65536,
        Some(65534),
        &[&[LoopEdge::Back]],
    );
}
