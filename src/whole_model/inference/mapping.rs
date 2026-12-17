//! Small XDP objects with independent expectations for symbolic bindings.
use super::super::*;
use crate::relation::value_smt;
use crate::whole_model::local_relation::LocalRelation;
use Exp::*;
use isla_lib::{
    bitvector::b129::B129,
    smt::{
        self, Event, Solver,
        smtlib::{Def, Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
};
use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};

fn elf(words: &[u64]) -> Vec<u8> {
    let mut object = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = object.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let code: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    object.append_section_data(text, &code, 8);
    object.write().unwrap()
}

fn run(words: &[u64], pins: &[(&str, u64)]) -> Forest {
    let pins = pins.iter().map(|&(key, n)| (key.to_owned(), n)).collect();
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    analyze_xdp(&elf(words), &limits, Some(&pins))
        .unwrap()
        .forest
}

#[test]
fn project_respects_the_last_executed_instruction() {
    // Each object has a single straight-line segment. The constant write
    // is a legal factor, but can only follow a successfully retired load.
    for (label, load, disposition) in [
        ("uninitialized r2", 0x20bf, 0x11),
        ("context byte", 0x0008_1071, 0),
        ("past context", 0x0010_1071, 0x23),
        ("uninitialized frame", 0xffff_a071, 10),
    ] {
        let f = run(&[load, 0x0002_0000_00b7, 0x95], &[]);
        let src = &f.program.sources[&0];
        let [node] = f.instances.as_slice() else {
            panic!("{label}: expected one result")
        };
        let first = node.factors[0];
        let prefix = src.project(&[first]).unwrap();
        assert_eq!(prefix.p[0].native.disposition, Some(disposition), "{label}");
        if disposition != 0 {
            assert!(
                node.output.updates.is_empty(),
                "{label} wrong prefix writes {:?}",
                node.output.updates.keys()
            );
            assert!(
                prefix.o.is_empty(),
                "{label} uncommitted outputs {:?}",
                prefix.o
            );
        }
        let mov = &src.factors[1].relation.as_ref().unwrap().cases[&0];
        let exit = mov
            .exits
            .iter()
            .position(|e| e.disposition == Some(0) && e.origin.parent == Some(first));
        assert_eq!(
            exit.is_some(),
            disposition == 0,
            "{label} continued past a stop"
        );
        let exit = exit.unwrap_or_else(|| {
            mov.exits
                .iter()
                .position(|e| e.disposition == Some(0))
                .unwrap()
        });
        let next = FactorChoice {
            pc: 8,
            case: 0,
            exit,
        };
        assert_eq!(
            src.project(&[first, next]).is_some(),
            disposition == 0,
            "{label}"
        );
    }
}

const OVERLAP: &[u64] = &[
    0xa9bf,           //  0 r9 = r10
    0x0008_1671,      //  1 r6 = X = ctx[8]
    0x67bf,           //  2 r7 = X
    0xfff8_6a63,      //  3 *(u32 *)(r10 - 8) = X
    0x05,             //  4 jump to slot 5
    0x0001_0000_0607, //  5 r6 = X + 1
    0x000a_76bd,      //  6 if r6 <= r7 goto 17 (impossible for a byte)
    0x0003_0000_07a5, //  7 if r7 < 3 goto 8 (both arms have the same target)
    0x78bf,           //  8 r8 = X
    0x0001_0000_0857, //  9 r8 &= 1
    0x890f,           // 10 r9 += r8
    0xfff8_6973,      // 11 *(u8 *)(r9 - 8) = low8(X + 1)
    0x0003_0001_0735, // 12 if r7 >= 3 goto 14
    0x005a_fffb_0a72, // 13 *(u8 *)(r10 - 5) = 0x5a
    0xfff8_a061,      // 14 r0 = *(u32 *)(r10 - 8)
    0x700f,           // 15 r0 += r7
    0x95,             // 16 exit
    0xdead_0000_00b7, // 17 unreachable
    0x95,
];

fn term(value: &Value) -> Expression {
    value_smt(value).unwrap()
}

fn equals(a: Expression, b: Expression) -> Expression {
    Eq(a.into(), b.into())
}

fn u(n: u64) -> Expression {
    bits64(n, 64)
}

fn byte(n: u64) -> Expression {
    bits64(n, 8)
}

fn add(a: Expression, b: Expression) -> Expression {
    Bvadd(a.into(), b.into())
}

fn both(a: Expression, b: Expression) -> Expression {
    And(a.into(), b.into())
}

fn assert_equal(solver: &mut Solver<B129>, label: &str, a: Expression, b: Expression) {
    let diff = Neq(a.into(), b.into());
    assert_eq!(
        solver.check_sat_with(&diff, SourceLoc::unknown()),
        SmtResult::Unsat,
        "{label}: {diff:?}"
    );
}

// Load only definitions into a fresh solver. Check both implications of
// the expected domain before assuming it for any value or origin checks.
fn check_relation(
    g: &GlobalRelation,
    domain: Expression,
    checks: Vec<(&str, Expression, Expression)>,
) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    let mut guards = vec![];
    for event in g
        .checkpoint()
        .trace()
        .as_ref()
        .unwrap()
        .to_vec()
        .into_iter()
        .rev()
    {
        if let Event::Smt(def, ..) = event {
            match def {
                Def::Assert(guard) => guards.push(guard.clone()),
                _ => solver.add(def.clone()),
            }
        }
    }
    assert_equal(
        &mut solver,
        "path domain",
        guards.into_iter().fold(Bool(true), both),
        domain.clone(),
    );
    solver.assert(domain);
    assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
    for (label, actual, expected) in checks {
        assert_equal(&mut solver, label, actual, expected);
    }
}

#[test]
fn compose_includes_symbolic_fault_fields() {
    // r6 = packet + ctx[8]. With one live byte the only successful
    // offset is zero. A failed read or write has no committed access.
    for (label, request, kind) in [
        ("load", 0x6071, "packet_read"),
        ("store", 0x7673, "packet_write"),
    ] {
        let f = run(
            &[0x1661, 0x0008_1771, 0x760f, request, 0x70bf, 0x95],
            &[("packet_length", 1)],
        );
        assert!(f.pending.is_empty(), "{label}");
        assert_eq!(f.instances.len(), 2, "{label}");
        let x = term(&f.entry.as_ref().unwrap().original["ctx_8"]);
        for failed in [true, false] {
            let node = f
                .instances
                .iter()
                .find(|n| n.fault.is_some() == failed)
                .unwrap();
            assert!(node.terminated);
            let mut checks = vec![];
            let ok = equals(x.clone(), byte(0));
            let domain = if let Some(fault) = &node.fault {
                assert_eq!(fault.kind, "runtime_packet_bounds");
                assert_eq!(node.accesses.len(), 2, "{label} spurious access");
                let offset = &fault.fields["offset"];
                let Value::Symbolic(id) = offset else {
                    panic!("{label} fixed fault offset")
                };
                assert!(node.output.o.contains(id), "{label} missing offset {id:?}");
                let expected = ZeroExtend(56, x.clone().into());
                checks.push((
                    "fault expression",
                    node.output.p[id].clone(),
                    expected.clone(),
                ));
                checks.push(("fault offset", term(offset), expected));
                checks.push(("fault width", term(&fault.fields["width"]), byte(1)));
                Not(ok.into())
            } else {
                assert_eq!(node.accesses.len(), 3, "{label}");
                ok
            };
            let expected = if failed {
                vec!["context_read", "context_read"]
            } else {
                vec!["context_read", "context_read", kind, "finish"]
            };
            assert_eq!(
                node.observations
                    .iter()
                    .map(|o| o.event.kind)
                    .collect::<Vec<_>>(),
                expected,
                "{label}"
            );
            check_relation(&node.output.global, domain, checks);
        }
    }
}

// Resolve the expected ABI directly against the pinned Jib, independently
// of the case's read/write and entity tables.
struct Abi {
    regs: isla_lib::ir::Name,
    dirty: Slot,
    stack: Slot,
    initialized: Slot,
}

impl Abi {
    fn get() -> Self {
        use isla_lib::{ir::Symtab, ir_lexer::new_ir_lexer, ir_parser::IrParser, zencode};
        let mut symbols = Symtab::new();
        let mut declarations = IrParser::new()
            .parse::<B129, _, _>(&mut symbols, new_ir_lexer(ebpf::IR))
            .unwrap();
        // The typed runtime owns the stack declarations outside the ISA.
        assert!(symbols.get(&zencode::encode("xdp_stack")).is_none());
        crate::whole_model::xdp::isla::declare(&mut declarations, &mut symbols, true).unwrap();
        let id = |entity| symbols.get(&zencode::encode(entity)).unwrap();
        let slot = |label, width, array| Slot {
            register: id(label),
            index: None,
            width,
            array,
        };
        Self {
            regs: id("xdp_regs"),
            dirty: slot("ebpf_dirty_gprs", 16, false),
            stack: slot("xdp_stack", 8, true),
            initialized: slot("xdp_stack_initialized", 1, true),
        }
    }

    fn r(&self, index: usize) -> Slot {
        Slot {
            register: self.regs,
            index: Some(index),
            width: 64,
            array: false,
        }
    }
}

fn select(guard: Expression, yes: Expression, no: Expression) -> Expression {
    Ite(guard.into(), yes.into(), no.into())
}

fn operand(input: &InputRelation, slot: Slot) -> &Value {
    input
        .operand_value(InputOperand::Frame(slot))
        .unwrap_or_else(|| panic!("missing {slot:?}"))
}

#[test]
fn operand_value_preserves_joint_successor_inputs() {
    use Arm::*;
    let abi = Abi::get();
    let f = run(OVERLAP, &[("packet_length", 1)]);
    assert!(f.pending.is_empty());
    assert_eq!(f.instances.len(), 7);
    assert_eq!(
        f.query("finish")
            .expect("confirmed observation")
            .leaves
            .len(),
        2
    );
    assert!(
        f.instances
            .iter()
            .all(|n| n.source != 17 * 8 && n.fault.is_none())
    );
    let x = term(&f.entry.as_ref().unwrap().original["ctx_8"]);
    let wide = ZeroExtend(56, x.clone().into());
    let plus = add(wide.clone(), u(1));
    let small = Bvult(x.clone().into(), byte(3).into());
    let even = equals(Bvand(x.clone().into(), byte(1).into()), byte(0));
    let low = add(x.clone(), byte(1));
    let rows = [
        (Taken, Fallthrough, Sequential, small.clone(), 0x5a),
        (Fallthrough, Taken, Taken, Not(small.into()), 0),
    ];
    for (arm, branch, last, domain, high) in rows {
        let (id, node) = f
            .instances
            .iter()
            .enumerate()
            .find(|(_, n)| n.source == 14 * 8 && n.predecessor.as_ref().unwrap().edge.arm == last)
            .unwrap();
        let [finish] = node.observations.as_slice() else {
            panic!("unexpected private load event")
        };
        assert_eq!(finish.event.kind, "finish");
        let path = f.migration_history(finish.reference).unwrap();
        let mut expected = vec![(4, Jump), (6, Fallthrough), (7, arm), (12, branch)];
        if last == Sequential {
            expected.push((13, Sequential));
        }
        assert_eq!(
            path.iter()
                .map(|s| (s.edge.source / 8, s.edge.arm))
                .collect::<Vec<_>>(),
            expected
        );
        // R7 is absent from the ADD's write set. The compare reads both
        // the untouched original and the updated R6 on the same witness.
        let cmp = path[1];
        let input = |i| term(operand(&cmp.input, abi.r(i)));
        check_relation(
            &cmp.input.global,
            Bool(true),
            vec![
                ("cmp R6", input(6), plus.clone()),
                ("cmp R7", input(7), wide.clone()),
            ],
        );
        let step = path[2];
        assert_eq!(step.edge.target, Some(8 * 8));
        check_relation(
            &step.output.global,
            domain.clone(),
            vec![(
                "equal-target branch R7",
                term(operand(&step.input, abi.r(7))),
                wide.clone(),
            )],
        );
        let Value::Vector(stack) = operand(&node.input, abi.stack) else {
            panic!("missing frame")
        };
        let Value::Vector(initialized) = operand(&node.input, abi.initialized) else {
            panic!("missing stack validity")
        };
        let history = f.access_history(f.instance_ref(id).unwrap(), 0).unwrap();
        assert_eq!(history.key.object, ebpf::LogicalObject::Stack);
        assert_eq!(history.key.width, 4);
        assert_eq!(history.key.start, bv((-8i64) as u64, 64));
        let bytes = [
            select(even.clone(), low.clone(), x.clone()),
            select(even.clone(), byte(0), low.clone()),
            byte(0),
            byte(high),
        ];
        let mut checks = vec![(
            "inherited R7",
            term(operand(&node.input, abi.r(7))),
            wide.clone(),
        )];
        for (index, value) in bytes.iter().enumerate() {
            checks.push(("stack byte", term(&stack[1024 - 8 + index]), value.clone()));
            checks.push((
                "committed byte",
                term(&initialized[1024 - 8 + index]),
                bits64(1, 1),
            ));
        }
        check_relation(&node.input.global, domain.clone(), checks);
        let word = bytes
            .into_iter()
            .reduce(|lo, hi| Concat(hi.into(), lo.into()))
            .unwrap();
        let action = add(ZeroExtend(32, word.clone().into()), wide.clone());
        let mut checks = vec![
            ("load", term(history.value), word),
            ("return", term(&finish.event.fields["action"]), action),
        ];
        // Identify the actual writer and its byte even for equal values.
        // PCs are 8-byte aligned, so PC + byte uniquely labels each source.
        let source = [
            select(even.clone(), u(11 * 8), u(3 * 8)),
            select(even.clone(), u(3 * 8 + 1), u(11 * 8)),
            u(3 * 8 + 2),
            u(if high == 0 { 3 * 8 + 3 } else { 13 * 8 }),
        ];
        for (i, expected) in source.into_iter().enumerate() {
            let mut writer = u(u64::MAX);
            for candidate in history.byte_sources(i as u8).unwrap().into_iter().rev() {
                if let ByteSource::Write {
                    instance,
                    access,
                    byte,
                    matches,
                } = candidate
                {
                    // This example has no loop. Each write PC occurs
                    // exactly once in the selected predecessor chain.
                    // A structurally equal copy of the access is legal.
                    let (owner, recorded) = std::iter::successors(Some(id), |&at| {
                        f.instances[at].predecessor.as_ref().map(|p| p.predecessor)
                    })
                    .find_map(|at| {
                        f.instances[at]
                            .accesses
                            .iter()
                            .find(|op| op.instruction == access.instruction)
                            .map(|op| (at, op))
                    })
                    .expect("write not in this history");
                    assert_eq!(instance, owner, "wrong writer instance for byte {i}");
                    assert_eq!(access.rule, recorded.rule);
                    assert_eq!(access.direction, ebpf::Direction::Write);
                    assert_eq!(access.memory_key(), recorded.memory_key());
                    assert_eq!(access.data, recorded.data);
                    assert!(byte < access.width);
                    assert!(matches!(
                        access.origin.as_ref(),
                        ebpf::PointerOrigin::EntryRegister(10)
                    ));
                    writer = select(matches, u(access.instruction + u64::from(byte)), writer);
                }
            }
            checks.push(("last writer", writer, expected));
        }
        check_relation(&node.output.global, domain, checks);
    }
}

// Put the independently chosen register slots into the reference formula.
// Only the final alpha-renaming uses the actual factor's local Isla names.
fn bind(exit: &NativeExit, reference: &Exp<Slot>) -> (Expression, BTreeSet<Slot>) {
    let mut deps = BTreeSet::new();
    let term = reference
        .map_var(&mut |slot| {
            deps.insert(*slot);
            Ok::<_, ()>(Var(exit.reads[slot]))
        })
        .unwrap();
    (term, deps)
}

#[test]
fn free_inputs_and_values_on_every_normal_alu_branch() {
    let abi = Abi::get();
    let (r6, r7, r8) = (abi.r(6), abi.r(7), abi.r(8));
    let d = abi.dirty;
    let zero = Eq(Var(r6).into(), bits64(0, 64).into());
    let sum = Bvadd(Var(r6).into(), Var(r7).into());
    let low = Extract(31, 0, sum.clone().into());
    // Sail divides the two nonnegative mathematical integers and takes
    // the low 64 bits. Isla represents those integers as signed BV128.
    let unsigned = |reg| ZeroExtend(64, Var(reg).into());
    let quotient = Bvsdiv(unsigned(r7).into(), unsigned(r6).into());
    let single = |e| vec![(Bool(true), e)];
    // The denominator controls the branch even when the quotient is
    // constant. On the other arm both original GPRs must remain free.
    let rows = [
        (
            "constant",
            0xffff_ffff_0000_06b7,
            vec![],
            r6,
            single(bits64(u64::MAX, 64)),
        ),
        ("copy", 0x67bf, vec![r6], r7, single(Var(r6))),
        ("self-copy", 0x66bf, vec![r6], r6, single(Var(r6))),
        ("add64", 0x670f, vec![r6, r7], r7, single(sum)),
        (
            "add32",
            0x670c,
            vec![r6, r7],
            r7,
            single(ZeroExtend(32, low.into())),
        ),
        (
            "div64",
            0x673f,
            vec![r6, r7],
            r7,
            vec![
                (zero.clone(), bits64(0, 64)),
                (Not(zero.into()), Extract(63, 0, quotient.into())),
            ],
        ),
        (
            "movsx8",
            0x0008_68bf,
            vec![r6],
            r8,
            single(SignExtend(56, Extract(7, 0, Var(r6).into()).into())),
        ),
    ];
    for (label, word, regs, dst, mut expected) in rows {
        // Each equation quantifies over independently free source operands.
        // A preceding constant write would specialize the denominator and
        // eliminate one of the two division guards.
        let program = with_xdp_sources(
            &elf(&[word, 0x95]),
            &Limits {
                packet_capacity: 1,
                ..Default::default()
            },
            None,
            |mut src| {
                src.compile_all();
                Ok(src.into_parts().1)
            },
        )
        .unwrap();
        let step = &program.sources[&0].factors[0];
        assert_eq!(step.instruction.word, word);
        let case = &step.relation.as_ref().unwrap().cases[&0];
        let mask = regs
            .iter()
            .fold(0, |m, slot| m | (1 << slot.index.unwrap()));
        let clean = Eq(
            Bvand(Var(d).into(), bits64(mask, 16).into()).into(),
            bits64(0, 16).into(),
        );
        let clear = Bvand(
            Var(d).into(),
            bits64(0xffff ^ (1 << dst.index.unwrap()), 16).into(),
        );
        let inputs: BTreeSet<_> = regs.into_iter().chain([d]).collect();
        for e in case
            .exits
            .iter()
            .filter(|e| e.disposition == Some(0) && e.fault.is_none())
        {
            assert_eq!(
                e.reads.keys().copied().collect::<BTreeSet<_>>(),
                inputs,
                "{label} inputs"
            );
            assert_eq!(
                e.writes.keys().copied().collect::<BTreeSet<_>>(),
                BTreeSet::from([dst, d]),
                "{label} outputs"
            );
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::<B129>::new(&ctx);
            for slot in &inputs {
                solver.add(Def::DeclareConst(e.reads[slot], Ty::BitVec(slot.width)));
            }
            let mut guard = Bool(true);
            for def in &e.definitions {
                match def {
                    Def::Assert(g) => guard = both(guard, g.clone()),
                    _ => solver.add(def.clone()),
                }
            }
            let loc = SourceLoc::unknown();
            let index = expected
                .iter()
                .position(|(branch, _)| {
                    let reference = both(bind(e, &clean).0, bind(e, branch).0);
                    solver.check_sat_with(&Neq(guard.clone().into(), reference.into()), loc)
                        == SmtResult::Unsat
                })
                .unwrap_or_else(|| panic!("{label} unexpected or duplicate guard {guard:?}"));
            let (branch, result) = expected.remove(index);
            let mut guard_deps = bind(e, &branch).1;
            if mask != 0 {
                guard_deps.insert(d);
            }
            assert_eq!(e.free_inputs(&guard), Some(guard_deps), "{label} guard");
            solver.assert(guard);
            assert_eq!(solver.check_sat(loc), SmtResult::Sat, "{label}");
            for (slot, formula) in [(dst, result), (d, clear.clone())] {
                let expr = e.output_expression(slot).unwrap();
                let (want, deps) = bind(e, &formula);
                assert_eq!(e.free_inputs(&expr), Some(deps), "{label} {slot:?}");
                assert_equal(&mut solver, label, expr, want);
            }
        }
        assert!(expected.is_empty(), "{label} missing branch {expected:?}");
    }
}
