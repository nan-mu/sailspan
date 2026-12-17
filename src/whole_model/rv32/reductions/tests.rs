//! Invoke the wrappers in Isla, not just the Rust predicates.
use super::*;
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
            compare(s, f, cp, 4, &[bv(address, 32), V::I128(n as i128)], n == 1)?;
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
