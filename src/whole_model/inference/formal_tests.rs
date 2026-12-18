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
        let mut arms = compiled.remove(&0x8008).unwrap();
        assert!(local_relation::check_partition(&arms).is_ok());
        assert!(local_relation::check_partition(&arms[..1]).is_err());
        // A raw symbol number cannot stand for two distinct
        // architectural operands. Move just the second arm's source.
        let normal = arms.iter().position(|a| a.taken == Some(true)).unwrap();
        let x = arms[normal].reads.remove(&gpr(11)).unwrap();
        arms[normal].reads.insert(gpr(7), x);
        assert!(local_relation::check_partition(&arms).is_err());
        arms[normal].reads.remove(&gpr(7));
        arms[normal].reads.insert(gpr(11), x);
        assert!(local_relation::check_partition(&arms).is_ok());
        let guard = |def: &Def| matches!(def, Def::Assert(_));
        // Without one guard the other arm still exists, and the
        // disjunction covers every input. It is no longer disjoint.
        arms[0].definitions.retain(|ev| !guard(ev));
        assert!(local_relation::check_partition(&arms).is_err());
        Ok(())
    })
    .unwrap();
}

#[test]
fn reduction_profile_rejects_changed_hardware_and_lets() -> Result<(), String> {
    use crate::whole_model::{Value, reg};
    use isla_lib::{
        ir::UVal,
        smt::{EnumId, EnumMember, Event},
    };
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let code = [0x00052583u32, 0x0000006f].map(u32::to_le_bytes).concat();
    with_sources(
        &code,
        None,
        &binding,
        &Limits::default(),
        None,
        |mut sources| {
            sources.compile_all();
            let eval = &sources.execution.evaluator;
            let s = eval.shared;
            let base = &sources.execution.initial.frame;
            let relation = sources
                .program
                .migrations
                .values()
                .chain(
                    sources
                        .program
                        .sources
                        .values()
                        .flat_map(|src| &src.factors),
                )
                .find(|step| step.instruction.pc == 0)
                .unwrap()
                .relation
                .as_ref()
                .unwrap();
            let keys = ["cur_privilege", "mstatus", "pmpcfg_n", "pma_regions"]
                .map(|k| name(s, k).unwrap());
            let markers = [
                "sailspan_bare_split",
                "sailspan_off_pmp",
                "sailspan_first_pma",
            ]
            .map(|k| name(s, k).unwrap());
            let exit = relation
                .cases
                .values()
                .flat_map(|case| &case.exits)
                .find(|e| {
                    e.origin.parent.is_none()
                        && markers.iter().all(|m| {
                            e.origin
                                .operations()
                                .any(|ev| matches!(ev,Event::Abstract{name,..} if name==m))
                        })
                })
                .expect("one path must use all three reductions");
            assert!(eval.abi.accepts(relation, base, None));
            for key in keys {
                assert!(
                    exit.origin
                        .operations()
                        .any(|ev| matches!(ev,Event::ReadReg(n,..) if *n==key)),
                    "no read of {}",
                    s.symtab.to_str(key)
                );
                assert!(
                    exit.profile.initialized.contains(&key)
                        || exit.profile.required.contains_key(&key),
                    "missing {}",
                    s.symtab.to_str(key)
                );
                let mut changed = unfreeze_frame(&freeze_frame(base));
                let mut value = reg(base, key).unwrap().clone();
                match &mut value {
                    Value::Enum(_) => {
                        value = Value::Enum(EnumMember {
                            enum_id: EnumId::from_name(name(s, "Privilege")?),
                            member: s.enum_member(name(s, "User")?).unwrap(),
                        })
                    }
                    Value::Struct(status) => {
                        status.insert(name(s, "bits")?, bv(1 << 17, 64));
                    }
                    Value::Vector(entries) => {
                        let Value::Struct(cfg) = &mut entries[0] else {
                            unreachable!()
                        };
                        cfg.insert(name(s, "bits")?, bv(8, 8));
                    }
                    Value::List(entries) => {
                        let Value::Struct(region) = entries.last_mut().unwrap() else {
                            unreachable!()
                        };
                        region.insert(name(s, "base")?, bv(1, 64));
                    }
                    _ => unreachable!(),
                }
                changed.regs_mut().assign(key, value, s);
                assert!(!exit.accepts(base, &changed));
                assert!(
                    !eval.abi.accepts(relation, &changed, None),
                    "reused despite changed {}",
                    s.symtab.to_str(key)
                );
            }
            let mut changed = unfreeze_frame(&freeze_frame(base));
            let count = name(s, "sys_pmp_count")?;
            assert!(matches!(
                changed.lets_mut().insert(count, UVal::Init(Value::I64(0))),
                Some(UVal::Init(Value::I64(16)))
            ));
            assert!(exit.accepts(base, &changed));
            assert!(
                !eval.abi.accepts(relation, &changed, None),
                "same_lets must reject the changed count"
            );
            Ok(())
        },
    )
}

#[test]
fn specialized_block_falls_back_on_misaligned_sp() -> Result<(), String> {
    use crate::whole_model::{TrustedOuterExits, ExitSubject};
    struct Cert;
    impl TrustedOuterExits for Cert {
        fn certify(&self, _: &ExitSubject<'_>) -> Result<BTreeMap<u64, String>, String> {
            Ok(BTreeMap::from([(20, "test outer exit".into())]))
        }
    }
    for (sp_delta_insn, expect_aligned_finish) in [
        (0xff010113u32, true),  // addi x2, x2, -16 (4-byte aligned)
        (0xff310113u32, false), // addi x2, x2, -13 (misaligned -> triggers lazy fallback)
    ] {
        // 0x00: addi x2, x2, delta
        // 0x04: jal x0, 4          (starts a new Source block at 0x08)
        // 0x08: sw x10, 0(x2)      (4-byte store on x2)
        // 0x0c: lw x10, 0(x2)      (4-byte load on x2 -> triggers aligned_regs={x2})
        // 0x10: addi x10, x0, 1
        // 0x14: jalr x0, 0(x1)     (ret)
        let code = [
            sp_delta_insn,
            0x0040006f,
            0x00a12023,
            0x00012503,
            0x00100513,
            0x00008067,
        ]
        .map(u32::to_le_bytes)
        .concat();
        let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
        let limits = Limits::default();
        binding.bind_outer_exits(&code, None, &limits, &Cert)?;
        // Confirm block 0x08 compiled with aligned_regs={x2} and non-zero clean_dirty_mask.
        with_sources(&code, None, &binding, &limits, None, |mut src| {
            let x2 = name(src.execution.evaluator.shared, "x2")?;
            src.compile_all();
            let rel = src.program.sources[&8].factors[0]
                .relation
                .as_ref()
                .expect("compiled block at 0x08");
            assert!(rel.aligned_regs.contains(&x2));
            assert_ne!(rel.clean_dirty_mask, 0);
            Ok(())
        })?;
        let inf = infer(&code, None, &binding, &limits, &BTreeMap::new())?;
        assert!(
            inf.pending.is_empty(),
            "unexpected pending on sp_delta={sp_delta_insn:#x}: {:?}",
            inf.forest
                .pending
                .iter()
                .map(|p| &p.detail)
                .collect::<Vec<_>>()
        );
        if expect_aligned_finish {
            assert!(inf.faults.is_empty());
            assert!(!inf.trees.is_empty());
        }
    }
    Ok(())
}
