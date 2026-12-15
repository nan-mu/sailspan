//! The same initialized model handles more than one program. Compiled
//! operations must reference the instance that prepared their storage.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use isla_lib::{
    bitvector::b129::B129,
    ir::Ty,
    primop_util::smt_value,
    smt::{
        self, SmtResult, Solver,
        smtlib::{Def, Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    self, Binding, GprWrite, Isa, Limits, Rv32Format, Transport, ebpf::xdp_binding,
    with_architecture,
};
use std::sync::Arc;

#[test]
fn same_load_reuses_every_checked_slot_and_physical_copies_preserve_their_input()
-> Result<(), String> {
    for isa in [Isa::Ebpf, Isa::Rv32] {
        let first = with_architecture(isa, |a| {
            let d = a.declarations();
            let id = d.model();
            let table = d.access(id).unwrap();
            assert_eq!(table.digest, isa.model_sha256());
            let count = if isa == Isa::Ebpf { 11 } else { 32 };
            assert_eq!(table.gprs().len(), count);
            assert!(table.gpr(count).is_none());
            let mut roots = std::collections::BTreeSet::new();
            for slot in table.gprs() {
                assert_eq!(slot.model, id);
                if let Some(root) = slot.root {
                    assert!(roots.insert(root));
                    assert_eq!(table.gpr_at(id, root), Some(slot));
                    assert!(matches!(d.register(id,root),Some(Ty::Bits(n)) if *n==slot.width));
                } else {
                    assert_eq!(
                        (isa, slot.index, slot.write, slot.transfer),
                        (Isa::Rv32, 0, GprWrite::Ignored, None)
                    );
                }
            }
            assert_eq!(roots.len(), if isa == Isa::Ebpf { 11 } else { 31 });
            if isa == Isa::Ebpf {
                assert_eq!(
                    table.gpr(10).unwrap().write,
                    GprWrite::ReadOnlyDuringExecution
                );
                assert_eq!(table.gpr(6).unwrap().transfer, Some(Transport::LoadSave));
            }
            let limits = Limits {
                packet_capacity: 1,
                ..Default::default()
            };
            for (dst, src) in [(5, 2), (6, 3)] {
                let (code, binding) = match isa {
                    Isa::Rv32 => {
                        let code =
                            assembly::assemble(&format!("addi x{dst},x{src},0\nli a0,2\nret"));
                        let b = returns::leaf(
                            &Binding::rv32_raw("0".into(), Rv32Format::Im),
                            &limits,
                            &code,
                            &[8],
                        );
                        (code, b)
                    }
                    Isa::Ebpf => {
                        let code = assembly::xdp(&format!("r{dst} = r{src}\nr0=2\nexit"));
                        let (b, _) = xdp_binding(&code)?;
                        (code, b)
                    }
                };
                a.with_sources(&code, None, &binding, &limits, None, |s| {
                    assert!(Arc::ptr_eq(&s.nodes().decode.declarations, d));
                    let plan = s.build_graph();
                    plan.program().require_prepared()?;
                    let source = plan.program().sources.values().next().unwrap();
                    let first = &source.factors[0];
                    let arms = first
                        .relation
                        .as_ref()
                        .unwrap()
                        .cases
                        .values()
                        .flat_map(|case| &case.exits);
                    let mut confirmed = 0;
                    for e in arms.filter(|e| e.disposition == Some(0)) {
                        assert!(Arc::ptr_eq(&e.origin.declarations, d));
                        let uses = e.register_uses().collect::<Vec<_>>();
                        let get = |i, write| {
                            uses.iter()
                                .find(|u| {
                                    table.gpr(i).unwrap().root == Some(u.access.root)
                                        && u.access.write == write
                                })
                                .unwrap()
                        };
                        let read = get(src, false);
                        let write = get(dst, true);
                        assert!(write.committed && write.access.at > read.access.at);
                        assert!(
                            uses.iter()
                                .filter(|u| u.access.write && u.committed)
                                .all(|u| u.access.root == write.access.root)
                        );
                        let loc = SourceLoc::unknown();
                        let ctx = smt::Context::new(smt::Config::new());
                        let mut q = Solver::<B129>::new(&ctx);
                        for def in e.origin.definitions() {
                            match def {
                                Def::DefineEnum(tag, n) => {
                                    q.get_enum(*tag, *n);
                                }
                                _ => q.add(def.clone()),
                            }
                        }
                        let value = smt_value(write.access.value, loc).unwrap();
                        let entry = |i| Exp::Var(e.origin.formal_inputs()[&i]);
                        assert_eq!(q.check_sat(loc), SmtResult::Sat);
                        assert_eq!(
                            q.check_sat_with(
                                &Exp::Neq(value.clone().into(), entry(read.slot).into()),
                                loc
                            ),
                            SmtResult::Unsat
                        );
                        if src == 2 {
                            // Interchanging 2 and 3 preserves the inventory,
                            // but predicts 9 instead of the model's 7.
                            let mut wrong = read.slot;
                            if isa == Isa::Ebpf {
                                wrong.index = Some(3);
                            } else {
                                wrong.register = table.gpr(3).unwrap().root.unwrap();
                            }
                            q.assert(Exp::Eq(
                                entry(read.slot).into(),
                                bits64(7, read.slot.width).into(),
                            ));
                            q.assert(Exp::Eq(entry(wrong).into(), bits64(9, wrong.width).into()));
                            assert_eq!(q.check_sat(loc), SmtResult::Sat);
                            assert_eq!(
                                q.check_sat_with(
                                    &Exp::Eq(value.clone().into(), entry(wrong).into()),
                                    loc
                                ),
                                SmtResult::Unsat
                            );
                        }
                        assert_eq!(
                            q.check_sat_with(
                                &Exp::Neq(value.into(), entry(write.slot).into()),
                                loc
                            ),
                            SmtResult::Sat
                        );
                        confirmed += 1;
                    }
                    assert_ne!(confirmed, 0);
                    Ok(())
                })?;
            }
            let (code, binding) = match isa {
                Isa::Rv32 => {
                    let raw = assembly::assemble("addi x0,x2,0\nli a0,2\nret");
                    let b = returns::leaf(
                        &Binding::rv32_raw("0".into(), Rv32Format::Im),
                        &limits,
                        &raw,
                        &[8],
                    );
                    (raw, b)
                }
                Isa::Ebpf => {
                    let raw = assembly::xdp("r10=r2\nr0=2\nexit");
                    let (b, _) = xdp_binding(&raw)?;
                    (raw, b)
                }
            };
            a.with_sources(&code, None, &binding, &limits, None, |s| {
                let p = s.build_graph();
                p.program().require_prepared()?;
                let first = &p.program().sources.values().next().unwrap().factors[0];
                let mut seen = false;
                for e in first
                    .relation
                    .as_ref()
                    .unwrap()
                    .cases
                    .values()
                    .flat_map(|c| &c.exits)
                {
                    assert!(e.register_uses().all(|u| !u.access.write || !u.committed));
                    let status = if isa == Isa::Rv32 { 0 } else { 0x12 };
                    if e.disposition == Some(status) {
                        seen = true;
                        assert!(e.register_uses().any(|u| !u.access.write
                            && table.gpr(2).unwrap().root == Some(u.access.root)));
                    }
                }
                assert!(seen);
                Ok(())
            })?;
            eprintln!(
                "{isa:?} declarations={} slots={} digest={}",
                d.registers().len(),
                count,
                table.fingerprint()
            );
            Ok(d.clone())
        })?;
        with_architecture(isa, |other| {
            let d = other.declarations();
            assert_ne!(first.model(), d.model());
            assert!(first.access(d.model()).is_none());
            assert!(d.access(first.model()).is_none());
            let old = first.access(first.model()).unwrap();
            let new = d.access(d.model()).unwrap();
            for reg in old.gprs() {
                if let Some(root) = reg.root {
                    assert_eq!(old.gpr_at(reg.model, root), Some(reg));
                    assert_eq!(new.gpr_at(reg.model, root), None);
                }
            }
            assert_eq!(
                first.access(first.model()).unwrap().fingerprint(),
                d.access(d.model()).unwrap().fingerprint()
            );
            Ok(())
        })?;
    }
    Ok(())
}
