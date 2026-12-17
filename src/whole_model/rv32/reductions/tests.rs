//! Invoke the wrappers in Isla, not just the Rust predicates.
use super::*;
use crate::whole_model::reg;

use crate::whole_model::{
    Binding, Limits, Rv32Format, State, bv, checked_image, fresh_domains, with_initial,
};
use isla_lib::{
    executor::TaskState,
    smt::{Checkpoint, EnumId, EnumMember},
};

fn run(
    check: impl for<'a> FnOnce(&State<'a>, &mut Frame<'a>, &Checkpoint<B129>) -> Result<(), String>,
) -> Result<(), String> {
    let b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits::default();
    let image = checked_image(&0x6fu32.to_le_bytes(), &b, &limits, None)?;
    with_initial(&image, &b, &limits, None, |s, _, _, _, mut initial, _| {
        let cp = initial.checkpoint().clone();
        check(s, &mut initial.frame, &cp)
    })
}
fn id(s: &State, k: &str) -> Name {
    s.symtab.get(k).unwrap_or_else(|| panic!("missing {k}"))
}
fn enumeration(s: &State, ty: &str, key: &str) -> V {
    V::Enum(EnumMember {
        enum_id: EnumId::from_name(id(s, ty)),
        member: s.enum_member(id(s, key)).unwrap(),
    })
}
fn load(s: &State) -> V {
    V::Ctor(
        id(s, "zLoadzIEmem_payloadz5zK"),
        Box::new(enumeration(s, "zmem_payload", "zData")),
    )
}
fn compare<'a>(
    s: &State<'a>,
    f: &Frame<'a>,
    cp: &Checkpoint<B129>,
    rule: usize,
    args: &[V],
    hit: bool,
) -> Result<V, String> {
    let (target, wrapper) = RULES[rule];
    let invoke = |label: &str, values: &[V]| -> Result<(V, bool), String> {
        let mut paths =
            crate::model::call_model(s, f, &TaskState::new(), cp.clone(), &label[1..], values)?;
        assert_eq!(paths.len(), 1, "{label}");
        let (result, end) = paths.pop().unwrap();
        let (v, after) = result?;
        let count = id(s, "zsys_pmp_count");
        assert!(
            matches!((f.lets().get(&count),after.lets().get(&count)),(Some(UVal::Init(a)),Some(UVal::Init(b))) if a==b)
        );
        let markers = fresh_domains::sat_prefix(&end)
            .into_iter()
            .filter(|e| matches!(e,Event::Abstract{name,..} if *name==id(s,wrapper)))
            .count();
        assert!(markers <= 1);
        Ok((v, markers == 1))
    };
    let (actual, used) = invoke(wrapper, args)?;
    assert_eq!(used, hit, "{wrapper} {args:?}");
    // A crossing Bare access may have a different intermediate pair. Its
    // effective low and high widths are checked at the caller instead.
    if rule != 0 || !hit {
        let (expected, used) = invoke(target, if rule == 0 { &args[..2] } else { args })?;
        assert!(!used);
        assert_eq!(actual, expected, "{label}", label = wrapper);
    }
    Ok(actual)
}
fn region(p: u64, w: i64, hit: bool) -> Result<(), String> {
    run(|s, f, cp| {
        let regions = reg(f, id(s, "zpma_regions")).unwrap().clone();
        let v = compare(s, f, cp, 2, &[regions, bv(p, 34), V::I64(w)], hit)?;
        assert!(
            matches!(v,V::Ctor(tag,_) if tag==id(s,if hit{"zSomezIRPMA_RegionzK"}else{"zNonezIRPMA_RegionzK"}))
        );
        Ok(())
    })
}
#[test]
fn high_physical_byte_falls_back() -> Result<(), String> {
    region(1 << 32, 1, false)
}
#[test]
fn word_across_top_falls_back() -> Result<(), String> {
    region((1 << 32) - 1, 4, false)
}
#[test]
fn last_byte_is_covered() -> Result<(), String> {
    region((1 << 32) - 1, 1, true)
}
#[test]
fn bare_wraps_across_top_falls_back() -> Result<(), String> {
    run(|s, f, cp| {
        let machine = enumeration(s, "zPrivilege", "zMachine");
        f.regs_mut()
            .assign(id(s, "zcur_privilege"), machine.clone(), s);
        f.regs_mut().assign(
            id(s, "zmstatus"),
            V::Struct([(id(s, "zbits"), bv(0, 64))].into_iter().collect()),
            s,
        );
        // vaddr = 0xffffffff, w = 2 wraps 32-bit address space and must fall back.
        let wrapped = compare(
            s,
            f,
            cp,
            0,
            &[bv((1 << 32) - 1, 32), V::I64(2), machine.clone()],
            false,
        )?;
        assert_eq!(
            field(&wrapped, id(s, "ztuplez3z5i64_z5i640")),
            Some(&V::I64(1))
        );
        assert_eq!(
            field(&wrapped, id(s, "ztuplez3z5i64_z5i641")),
            Some(&V::I64(1))
        );
        // vaddr = 0xffffffff, w = 1 does not wrap and takes the fast path.
        let top_byte = compare(s, f, cp, 0, &[bv((1 << 32) - 1, 32), V::I64(1), machine], true)?;
        assert_eq!(
            field(&top_byte, id(s, "ztuplez3z5i64_z5i640")),
            Some(&V::I64(1))
        );
        assert_eq!(
            field(&top_byte, id(s, "ztuplez3z5i64_z5i641")),
            Some(&V::I64(0))
        );
        Ok(())
    })
}
#[test]
fn bare_requires_machine_and_clear_mprv() -> Result<(), String> {
    run(|s, f, cp| {
        let machine = enumeration(s, "zPrivilege", "zMachine");
        for (privilege, mprv, hit) in [
            (machine.clone(), 1, false),
            (enumeration(s, "zPrivilege", "zVirtualSupervisor"), 0, false),
            (machine.clone(), 0, true),
        ] {
            f.regs_mut()
                .assign(id(s, "zcur_privilege"), machine.clone(), s);
            f.regs_mut().assign(
                id(s, "zmstatus"),
                V::Struct([(id(s, "zbits"), bv(mprv << 17, 64))].into_iter().collect()),
                s,
            );
            let pair = compare(s, f, cp, 0, &[bv(4095, 32), V::I64(4), privilege], hit)?;
            assert_eq!(
                field(&pair, id(s, "ztuplez3z5i64_z5i640")),
                Some(&V::I64(if hit { 4 } else { 1 }))
            );
            assert_eq!(
                field(&pair, id(s, "ztuplez3z5i64_z5i641")),
                Some(&V::I64(if hit { 0 } else { 3 }))
            );
        }
        Ok(())
    })
}
#[test]
fn pmp_falls_back_for_tor_or_lower_privilege() -> Result<(), String> {
    run(|s, f, cp| {
        let count = id(s, "zsys_pmp_count");
        assert!(matches!(f.lets().get(&count), Some(UVal::Init(V::I64(16)))));
        f.regs_mut().assign(
            id(s, "zpmpaddr_n"),
            V::Vector(
                (0..64)
                    .map(|i| bv(if i == 15 { 1024 } else { 0 }, 32))
                    .collect(),
            ),
            s,
        );
        for (mode, privilege, hit) in [
            (8, "zMachine", false),
            (0, "zUser", false),
            (0, "zMachine", true),
        ] {
            let entries = (0..64)
                .map(|i| {
                    V::Struct(
                        [(id(s, "zbits"), bv(if i == 15 { mode } else { 0 }, 8))]
                            .into_iter()
                            .collect(),
                    )
                })
                .collect();
            f.regs_mut()
                .assign(id(s, "zpmpcfg_n"), V::Vector(entries), s);
            compare(
                s,
                f,
                cp,
                1,
                &[
                    bv(128, 34),
                    V::I64(4),
                    load(s),
                    enumeration(s, "zPrivilege", privilege),
                ],
                hit,
            )?;
        }
        Ok(())
    })
}
#[test]
fn unaligned_word_preserves_mag_policy() -> Result<(), String> {
    run(|s, f, cp| {
        let pma = field(
            first(reg(f, id(s, "zpma_regions")).unwrap()).unwrap(),
            id(s, "zattributes"),
        )
        .unwrap();
        for (address, n, hit) in [(1, 4, false), (4, 4, true), (1, 1, true)] {
            compare(
                s,
                f,
                cp,
                3,
                &[pma.clone(), load(s), bv(address, 34), V::I64(n)],
                hit,
            )?;
            compare(s, f, cp, 4, &[bv(address, 32), V::I128(n as i128)], hit)?;
        }
        Ok(())
    })
}

#[test]
fn generic_search_preserves_bit_34() -> Result<(), String> {
    run(|s, f, cp| {
        let list = reg(f, id(s, "zpma_regions")).unwrap().clone();
        let mut paths = crate::model::call_model(
            s,
            f,
            &TaskState::new(),
            cp.clone(),
            "matching_pma_region_bits_range",
            &[list, bv(1 << 34, 64), bv(1, 64)],
        )?;
        assert_eq!(paths.len(), 1);
        let (result, end) = paths.pop().unwrap();
        assert!(matches!(result?.0,V::Ctor(tag,_) if tag==id(s,"zNonezIRPMA_RegionzK")));
        assert!(
            !fresh_domains::sat_prefix(&end)
                .iter()
                .any(|e| matches!(e, Event::Abstract{name,..} if *name==id(s,RULES[2].1)))
        );
        Ok(())
    })
}

// A normalized read payload stands for the very same arbitrary 32 bits as
// its ReadMem. Prove this equality before comparing independent solvers.
#[derive(Debug, PartialEq)]
struct Access {
    memory: Vec<(bool, u64, u32, Option<u64>)>,
    result: V,
    prefix: Vec<(String, V)>,
}
fn crossing(reduced: bool) -> Result<Vec<Access>, String> {
    use crate::whole_model::{Isa, architecture::load_architecture};
    let b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits::default();
    let image = checked_image(&0x6fu32.to_le_bytes(), &b, &limits, None)?;
    load_architecture(Isa::Rv32, reduced, |arch| {
        arch.with_image(&image, &b, &limits, None, |s, _, _, _, initial, _| {
            crossing_cases(s, &initial, reduced)
        })
    })
}

fn crossing_cases<'a>(
    s: &State<'a>,
    initial: &crate::whole_model::local::MachineState<'a>,
    reduced: bool,
) -> Result<Vec<Access>, String> {
    use isla_lib::{
        executor::{freeze_frame, unfreeze_frame},
        primop_util::smt_value,
        smt,
    };
    let machine = enumeration(s, "zPrivilege", "zMachine");
    let info = V::Struct(
        [
            (id(s, "zas_guest"), V::Bool(false)),
            (id(s, "zeff_privilege"), machine.clone()),
            (id(s, "zpmlen"), V::I64(0)),
        ]
        .into_iter()
        .collect(),
    );
    let mut cases = vec![];
    for denied in [false, true] {
        for store in [false, true] {
            let mut frame = unfreeze_frame(&freeze_frame(&initial.frame));
            assert_eq!(reg(&frame, id(s, "zcur_privilege")), Some(&machine));
            let ctx = smt::Context::new(smt::Config::new());
            let mut q = Solver::from_checkpoint(&ctx, initial.checkpoint().clone());
            let status = reg(&frame, id(s, "zmstatus")).unwrap();
            assert!(zero(
                field(status, id(s, "zbits")).unwrap(),
                17,
                17,
                &mut q,
                SourceLoc::unknown()
            ));
            if denied {
                let key = id(s, "zpma_regions");
                let Some(V::List(mut regions)) = reg(&frame, key).cloned() else {
                    unreachable!()
                };
                let V::Struct(region) = regions.last_mut().unwrap() else {
                    unreachable!()
                };
                let V::Struct(attrs) = region.get_mut(&id(s, "zattributes")).unwrap() else {
                    unreachable!()
                };
                for k in ["zreadable", "zwritable"] {
                    attrs.insert(id(s, k), V::Bool(false));
                }
                frame.regs_mut().assign(key, V::List(regions), s);
            }
            crate::model::memory::install_flat(&mut frame, id(s, "zsailspan_flat_version"), &mut q);
            let cp = smt::checkpoint(&mut q);
            let mut args = vec![bv(4095, 32), V::I64(4)];
            let op = if store {
                args.push(bv(0x89abcdef, 32));
                args.push(V::Ctor(
                    id(s, "zStorezIEmem_payloadz5zK"),
                    Box::new(enumeration(s, "zmem_payload", "zData")),
                ));
                "vmem_write_addr"
            } else {
                args.push(load(s));
                "vmem_read_addr"
            };
            args.extend([info.clone(), V::Bool(false), V::Bool(false), V::Bool(false)]);
            let paths =
                crate::model::call_model(s, &frame, &TaskState::new(), cp.clone(), op, &args)?;
            let mut live = vec![];
            for (outcome, end) in paths {
                let c = smt::Context::new(smt::Config::new());
                let mut solver = Solver::from_checkpoint(&c, end.clone());
                let loc = SourceLoc::unknown();
                match solver.check_sat(loc) {
                    SmtResult::Unsat => continue,
                    SmtResult::Sat => (),
                    _ => return Err("undecided access".into()),
                }
                let (mut result, _) = outcome?;
                let mut memory = vec![];
                let mut prefix = vec![];
                let mut hits = 0;
                let mut commit = None;
                for event in fresh_domains::suffix(&cp, &end)?.into_iter().rev() {
                    match event {
                        Event::Abstract { name, .. } if s.symtab.to_str(*name) == RULES[0].1 => {
                            hits += 1
                        }
                        Event::ReadMem {
                            address,
                            bytes,
                            value,
                            read_kind,
                            opts,
                            region,
                            tag_value,
                        } => {
                            assert!(tag_value.is_none());
                            prefix.push((format!("read {region} {opts:?}"), read_kind.clone()));
                            let V::Ctor(tag, data) = &mut result else {
                                unreachable!()
                            };
                            assert_eq!(*tag, id(s, "zOkzIbzCUExecutionResultzK"));
                            let unequal = E::Not(Box::new(E::Eq(
                                Box::new(smt_value(value, loc).unwrap()),
                                Box::new(smt_value(data, loc).unwrap()),
                            )));
                            assert_eq!(solver.check_sat_with(&unequal, loc), SmtResult::Unsat);
                            **data = V::Unit;
                            memory.push((false, as_u64(address).unwrap(), *bytes, None));
                        }
                        Event::WriteMem {
                            value,
                            address,
                            bytes,
                            data,
                            write_kind,
                            opts,
                            region,
                            tag_value,
                        } => {
                            assert!(tag_value.is_none());
                            prefix.push((format!("write {region} {opts:?}"), write_kind.clone()));
                            assert!(commit.replace(*value).is_none());
                            memory.push((
                                true,
                                as_u64(address).unwrap(),
                                *bytes,
                                Some(as_u64(data).unwrap()),
                            ));
                        }
                        Event::WriteReg(n, _, v) if s.symtab.to_str(*n) == "zrv32_write_commit" => {
                            // The flat callback returns a fresh Boolean. Check both valuations
                            // and preserve its identity relative to this trace's WriteMem.
                            let sym = commit.take().expect("commit without a preceding write");
                            assert_eq!(v, &V::Symbolic(sym));
                            for guard in [E::Var(sym), E::Not(Box::new(E::Var(sym)))] {
                                assert_eq!(solver.check_sat_with(&guard, loc), SmtResult::Sat);
                            }
                            prefix.push(("zrv32_write_commit".into(), V::Unit));
                        }
                        Event::WriteReg(n, _, v)
                            if matches!(
                                s.symtab.to_str(*n),
                                "zrv32_request_kind_reg"
                                    | "zrv32_request_mask"
                                    | "zrv32_data_seen"
                                    | "zxdp_status"
                                    | "zmcause"
                                    | "zmtval"
                                    | "zmepc"
                            ) =>
                        {
                            prefix.push((s.symtab.to_str(*n).to_string(), v.clone()))
                        }
                        _ => (),
                    }
                }
                assert!(commit.is_none());
                assert_eq!(hits, usize::from(reduced));
                if denied {
                    assert!(memory.is_empty());
                    assert!(
                        matches!(&result,V::Ctor(tag,_) if s.symtab.to_str(*tag).starts_with("zErr")),
                        "{result:?}"
                    );
                } else {
                    assert_eq!(memory, vec![(store, 4095, 4, store.then_some(0x89abcdef))]);
                    if store {
                        assert_eq!(
                            result,
                            V::Ctor(id(s, "zOkzIozCUExecutionResultzK"), Box::new(V::Bool(true)))
                        );
                    }
                }
                live.push(Access {
                    memory,
                    result,
                    prefix,
                });
            }
            assert_eq!(live.len(), 1);
            cases.extend(live);
        }
    }
    Ok(cases)
}
#[test]
fn zero_fragment_matches_upstream() -> Result<(), String> {
    run(|s, f, cp| {
        let mask_reg = id(s, "zrv32_request_mask");
        let (_, wrapper) = RULES[5];
        let (target, _) = RULES[5];
        for (req_addr, req_w, req_mask, addr, w, hit) in [
            (0x1000u64, 4i64, 0u64, 0x1000u64, 4i128, true),
            (0x1000, 4, 0, 0x1000, 1, true),
            (0x1000, 8, 0, 0x1000, 8, true),
            (0x1000, 4, 0, 0x1001, 1, false),
            (0x1000, 4, 1, 0x1000, 1, false),
            (0x1000, 4, 0, 0x1000, 8, false),
        ] {
            f.regs_mut()
                .assign(id(s, "zrv32_request_address"), bv(req_addr, 64), s);
            f.regs_mut()
                .assign(id(s, "zrv32_request_width"), V::I64(req_w), s);
            f.regs_mut().assign(mask_reg, bv(req_mask, 8), s);
            let args = [bv(addr, 64), V::I128(w)];
            compare(s, f, cp, 5, &args, hit)?;
            let run_one = |label: &str| -> Result<(V, Option<V>), String> {
                let mut paths =
                    crate::model::call_model(s, f, &TaskState::new(), cp.clone(), &label[1..], &args)?;
                assert_eq!(paths.len(), 1, "{label}");
                let (v, after) = paths.pop().unwrap().0?;
                Ok((v, reg(&after, mask_reg).cloned()))
            };
            let (actual_v, actual_mask) = run_one(wrapper)?;
            let (expected_v, expected_mask) = run_one(target)?;
            assert_eq!(actual_v, expected_v);
            assert_eq!(actual_mask, expected_mask, "post-write mask mismatch for w={w}");
            if hit {
                let expected_bits = ((1u64 << w) - 1) & 0xff;
                assert_eq!(actual_mask, Some(bv(expected_bits, 8)));
            }
        }
        Ok(())
    })
}
#[test]
fn crossing_bare_reads_writes_and_faults_match_upstream() -> Result<(), String> {
    assert_eq!(crossing(false)?, crossing(true)?);
    Ok(())
}
