use isla_lib::source_loc::SourceLoc;

use super::*;
use crate::whole_model::{
    Binding, Limits, Rv32Format,
    assembly::assemble,
    local_relation::{self, LocalRelation},
};
use crate::whole_model::{bv, local_relation::Slot, name};
use isla_lib::smt::smtlib::bits64;
use isla_lib::{
    bitvector::b129::B129,
    executor::{freeze_frame, unfreeze_frame},
    smt::{
        self, Solver, Sym,
        smtlib::{Def, Exp},
    },
};

// Add the original declarations and definitions to a fresh solver.
// Never constrain the operands by the values at the program entry.
fn prove(exit: &NativeExit, claim: Exp<Sym>) {
    let ctx = smt::Context::new(smt::Config::new());
    let mut q = Solver::<B129>::new(&ctx);
    for def in exit.origin.definitions() {
        if let Def::DefineEnum(id, size) = def {
            q.get_enum(*id, *size);
        } else {
            q.add(def.clone());
        }
    }
    let loc = SourceLoc::unknown();
    assert_eq!(q.check_sat(loc), SmtResult::Sat);
    assert_eq!(
        q.check_sat_with(&Exp::Not(claim.into()), loc),
        SmtResult::Unsat
    );
}

#[test]
fn arithmetic_and_complementary_directions_hold_for_all_local_operands() {
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let code = assemble(
        ".option norvc\naddi a0,a2,1\nsub a1,a2,t3\nbeq a1,a2,done\njal t0,done\ndone: .option rvc\nc.jr ra",
    );
    let binding = crate::returns::leaf(&binding, &limits, &code, &[16]);
    with_sources(&code, None, &binding, &limits, None, |mut sources| {
        sources.compile_all();
        let shared = sources.execution.evaluator.shared;
        let base = sources.execution.initial.frame;
        let graph = sources.nodes;
        let mut program = sources.program;
        let mut compiled = BTreeMap::new();
        for i in graph
            .sources
            .values()
            .flat_map(|s| s.ir.iter())
            .chain(graph.migrations.values().map(|m| &m.instruction))
        {
            if !(i.pc - graph.entry).is_multiple_of(4) || i.pc >= graph.entry + 16 {
                continue;
            }
            let mut relation = program
                .migrations
                .values_mut()
                .chain(program.sources.values_mut().flat_map(|s| &mut s.factors))
                .find(|step| step.instruction.pc == i.pc)
                .unwrap()
                .relation
                .take()
                .unwrap();
            let case = Arc::get_mut(&mut relation)
                .unwrap()
                .cases
                .remove(&0)
                .unwrap();
            compiled.insert(i.pc, case.exits);
        }
        let slot = |id: &str, width| Slot {
            register: name(shared, id).unwrap(),
            index: None,
            width,
            array: false,
        };
        let gpr = |i: u8| slot(&format!("x{i}"), 32);
        let eq = |a: Exp<Sym>, b: Exp<Sym>| Exp::Eq(a.into(), b.into());
        let input = |e: &NativeExit, s| Exp::Var(e.origin.formal_inputs()[&s]);
        let check = |e: &NativeExit, dst, expected, operands: &[Slot]| {
            let result = e.output_expression(dst).unwrap();
            assert_eq!(
                e.free_inputs(&result),
                Some(operands.iter().copied().collect())
            );
            prove(e, eq(result, expected));
        };
        let mut covered = BTreeSet::new();
        for (&pc, arms) in &compiled {
            if !(pc - graph.entry).is_multiple_of(4) || pc >= graph.entry + 16 {
                continue;
            }
            for arm in arms {
                // Invalid sources also occur in the full local domain.
                // Their native guards must demand at least one dirty operand.
                let dirty = slot("rv32_dirty_gprs", 32);
                let reads = match pc - graph.entry {
                    0 => 1 << 12,
                    4 => (1 << 12) | (1 << 28),
                    8 => (1 << 11) | (1 << 12),
                    12 => 0,
                    _ => unreachable!(),
                };
                if reads != 0 {
                    let clean = eq(
                        Exp::Bvand(input(arm, dirty).into(), bits64(reads, 32).into()),
                        bits64(0, 32),
                    );
                    if arm.disposition != Some(0) {
                        assert_eq!(arm.disposition, Some(5));
                        prove(arm, Exp::Not(clean.into()));
                        continue;
                    }
                    prove(arm, clean);
                }
                let counter = slot("minstret", 64);
                check(
                    arm,
                    counter,
                    Exp::Bvadd(
                        input(arm, counter).into(),
                        bits64(if pc == graph.entry + 4 { 2 } else { 1 }, 64).into(),
                    ),
                    &[counter],
                );
                match pc - graph.entry {
                    0 => check(
                        arm,
                        gpr(10),
                        Exp::Bvadd(input(arm, gpr(12)).into(), bits64(1, 32).into()),
                        &[gpr(12)],
                    ),
                    4 => check(
                        arm,
                        gpr(11),
                        Exp::Bvsub(input(arm, gpr(12)).into(), input(arm, gpr(28)).into()),
                        &[gpr(12), gpr(28)],
                    ),
                    8 => {
                        let same = eq(input(arm, gpr(11)), input(arm, gpr(12)));
                        prove(
                            arm,
                            if arm.taken.unwrap() {
                                same
                            } else {
                                Exp::Not(same.into())
                            },
                        );
                        assert_eq!(
                            arm.target.unwrap(),
                            if arm.taken.unwrap() { 0x8010 } else { 0x800c }
                        );
                    }
                    12 => check(arm, gpr(5), bits64(0x8010, 32), &[]),
                    _ => unreachable!(),
                }
                let direction = &arm.frame_writes[&name(shared, "xdp_redirected")?];
                covered.insert((pc, *direction == Value::Bool(true)));
            }
        }
        assert_eq!(
            covered,
            BTreeSet::from([
                (0x8000, false),
                (0x8004, false),
                (0x8008, true),
                (0x8008, false),
                (0x800c, true)
            ]),
        );
        let first = &compiled[&graph.entry][0];
        assert!(first.accepts(&base, &base));
        let mut dirty = unfreeze_frame(&freeze_frame(&base));
        dirty
            .regs_mut()
            .assign(name(shared, "rv32_dirty_gprs")?, bv(1 << 12, 32), shared);
        assert!(
            first.accepts(&base, &dirty),
            "a clobbered source has its own guarded exit"
        );
        let mut displaced = unfreeze_frame(&freeze_frame(&base));
        displaced
            .regs_mut()
            .assign(name(shared, "xdp_pc")?, bv(graph.entry + 4, 64), shared);
        assert!(
            !first.accepts(&base, &displaced),
            "PC specialization is a precondition"
        );
        // Mutate only the test's view. The case owns its normalized guards.
        struct Arm<'a> {
            inputs: BTreeMap<Slot, Sym>,
            outputs: &'a BTreeMap<Slot, Value>,
            defs: Vec<&'a Def>,
        }
        impl LocalRelation for Arm<'_> {
            fn inputs(&self) -> &BTreeMap<Slot, Sym> {
                &self.inputs
            }
            fn outputs(&self) -> &BTreeMap<Slot, Value> {
                self.outputs
            }
            fn definitions(&self) -> impl DoubleEndedIterator<Item = &Def> {
                self.defs.iter().copied()
            }
        }
        let original = &compiled[&0x8008];
        let mut arms = original
            .iter()
            .map(|arm| Arm {
                inputs: arm.reads.clone(),
                outputs: &arm.writes,
                defs: arm.definitions().collect(),
            })
            .collect::<Vec<_>>();
        assert!(local_relation::check_partition(&arms).is_ok());
        assert!(local_relation::check_partition(&arms[..1]).is_err());
        // A raw symbol number cannot stand for two distinct
        // architectural operands. Move just the second arm's source.
        let normal = original.iter().position(|a| a.taken == Some(true)).unwrap();
        let x = arms[normal].inputs.remove(&gpr(11)).unwrap();
        arms[normal].inputs.insert(gpr(7), x);
        assert!(local_relation::check_partition(&arms).is_err());
        arms[normal].inputs = original[normal].reads.clone();
        assert!(local_relation::check_partition(&arms).is_ok());
        // Without one guard the other arm still exists, and the
        // disjunction covers every input. It is no longer disjoint.
        arms[0].defs.retain(|d| !matches!(d, Def::Assert(_)));
        assert!(local_relation::check_partition(&arms).is_err());
        assert!(local_relation::check_partition(original).is_ok());
        Ok(())
    })
    .unwrap();
}
