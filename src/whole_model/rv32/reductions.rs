//! Guards on the upstream RV32 memory path. Only callers with the required
//! context are redirected. Each slow arm calls the original Sail function.
use super::super::{Frame, Value as V, as_u64};
use isla_lib::{
    bitvector::{BV, b129::B129},
    error::ExecError,
    ir::{Def, Exp, Instr, Loc, Name, RETURN, Symtab, Ty, UVal},
    smt::{
        Event, SmtResult, Solver,
        smtlib::{Exp as E, bits64},
    },
    source_loc::SourceLoc,
};
type ResultV = Result<V, ExecError>;
const RULES: [(&str, &str); 6] = [
    ("zsplit_on_page_boundary", "zsailspan_bare_split"),
    ("zpmpCheck", "zsailspan_off_pmp"),
    ("zmatching_pma_region", "zsailspan_first_pma"),
    ("zmag_pma_check", "zsailspan_aligned_mag"),
    ("zis_aligned_vaddr", "zsailspan_byte_aligned"),
    ("zrv32_record_fragment", "zsailspan_first_fragment"),
];
pub(in crate::whole_model) fn evidence(sym: &Symtab, n: Name) -> bool {
    RULES.iter().any(|&(_, key)| sym.get(key) == Some(n))
}
fn field(x: &V, k: Name) -> Option<&V> {
    if let V::Struct(m) = x {
        m.get(&k)
    } else {
        None
    }
}
fn reference(x: &V) -> Name {
    let V::Ref(n) = x else {
        unreachable!("static wrapper operand")
    };
    *n
}
fn width(x: &V) -> Option<u64> {
    match x {
        V::I64(n) => u64::try_from(*n).ok(),
        V::I128(n) => u64::try_from(*n).ok(),
        _ => None,
    }
}
// Only the named field has to be constant. Reserved bits may be symbolic.
fn zero(x: &V, hi: u32, lo: u32, s: &mut Solver<B129>, info: SourceLoc) -> bool {
    let width = hi - lo + 1;
    match x {
        V::Bits(b) if b.len() > hi && b.len() <= 64 => {
            (b.lower_u64() >> lo) & ((1 << width) - 1) == 0
        }
        V::Symbolic(v) if s.length(*v).is_some_and(|n| n > hi) => {
            let eq = E::Eq(
                Box::new(E::Extract(hi, lo, Box::new(E::Var(*v)))),
                Box::new(bits64(0, width)),
            );
            s.check_sat_with(&E::Not(Box::new(eq)), info) == SmtResult::Unsat
        }
        _ => false,
    }
}
fn bare(a: &[V], s: &mut Solver<B129>, info: SourceLoc) -> bool {
    let [addr, w, eff, machine, cur, status, bits] = a else {
        return false;
    };
    let Some(n @ 1..=8) = width(w) else {
        return false;
    };
    if eff != machine
        || cur != machine
        || !field(status, reference(bits)).is_some_and(|v| zero(v, 17, 17, s, info))
    {
        return false;
    }
    // Require 32-bit non-wraparound so an unsplit access never diverges from a
    // page-crossing 32-bit virtual split (e.g. vaddr = 0xffffffff, w = 2).
    let limit = (1u64 << 32) - n;
    match addr {
        V::Bits(b) => b.len() == 32 && b.lower_u64() <= limit,
        V::Symbolic(v) if s.length(*v) == Some(32) => {
            let bad = E::Bvugt(Box::new(E::Var(*v)), Box::new(bits64(limit, 32)));
            s.check_sat_with(&bad, info) == SmtResult::Unsat
        }
        _ => false,
    }
}
fn disabled(a: &[V], f: &Frame, s: &mut Solver<B129>, info: SourceLoc) -> bool {
    let [_, _, _, privilege, machine, count, cfg, bits] = a else {
        return false;
    };
    let Some(UVal::Init(V::I64(n))) = f.lets().get(&reference(count)) else {
        return false;
    };
    if *n == 0 {
        return true;
    }
    if privilege != machine || *n < 0 {
        return false;
    }
    let V::Vector(entries) = cfg else {
        return false;
    };
    let Some(active) = entries.get(..*n as usize) else {
        return false;
    };
    // A single counterexample query covers every configured A field.
    let mut any = None;
    for entry in active {
        match field(entry, reference(bits)) {
            Some(V::Bits(b)) if b.len() == 8 && (b.lower_u64() & 0x18) == 0 => (),
            Some(V::Symbolic(v)) if s.length(*v) == Some(8) => {
                let test = E::Not(Box::new(E::Eq(
                    Box::new(E::Extract(4, 3, Box::new(E::Var(*v)))),
                    Box::new(bits64(0, 2)),
                )));
                any = Some(match any {
                    None => test,
                    Some(prev) => E::Or(Box::new(prev), Box::new(test)),
                });
            }
            _ => return false,
        }
    }
    any.is_none_or(|bad| s.check_sat_with(&bad, info) == SmtResult::Unsat)
}
fn first(list: &V) -> Option<&V> {
    // Isla cons pushes onto the back of the vector.
    if let V::List(xs) = list {
        xs.last()
    } else {
        None
    }
}
fn covered(a: &[V], s: &mut Solver<B129>, info: SourceLoc) -> bool {
    let [list, p, w, base, size] = a else {
        return false;
    };
    let (Some(r), Some(n @ 1..=8)) = (first(list), width(w)) else {
        return false;
    };
    if field(r, reference(base)).and_then(as_u64) != Some(0)
        || field(r, reference(size)).and_then(as_u64) != Some(1 << 32)
    {
        return false;
    }
    // Compare with a subtracted bound to avoid wrapping the exclusive end.
    let limit = (1u64 << 32) - n;
    match p {
        V::Bits(b) => b.len() == 34 && b.lower_u64() <= limit,
        V::Symbolic(v) if s.length(*v) == Some(34) => {
            let bad = E::Bvugt(Box::new(E::Var(*v)), Box::new(bits64(limit, 34)));
            s.check_sat_with(&bad, info) == SmtResult::Unsat
        }
        _ => false,
    }
}
fn aligned(p: &V, w: &V, s: &mut Solver<B129>, info: SourceLoc) -> bool {
    match width(w) {
        Some(1) => true,
        Some(2) => zero(p, 0, 0, s, info),
        Some(4) => zero(p, 1, 0, s, info),
        Some(8) => zero(p, 2, 0, s, info),
        _ => false,
    }
}
fn same_bits(x: &V, y: &V, s: &mut Solver<B129>, info: SourceLoc) -> bool {
    if x == y {
        return true;
    }
    let mut exp = |v: &V| match v {
        V::Bits(b) if b.len() == 64 => Some(bits64(b.lower_u64(), 64)),
        V::Symbolic(id) if s.length(*id) == Some(64) => Some(E::Var(*id)),
        _ => None,
    };
    let (Some(a), Some(b)) = (exp(x), exp(y)) else {
        return false;
    };
    s.check_sat_with(&E::Not(Box::new(E::Eq(Box::new(a), Box::new(b)))), info) == SmtResult::Unsat
}
fn zero_fragment(a: &[V], s: &mut Solver<B129>, info: SourceLoc) -> bool {
    let [addr, w, req_addr, req_w, mask] = a else {
        return false;
    };
    let (Some(w @ 1..=8), Some(rw @ 1..=8)) = (width(w), width(req_w)) else {
        return false;
    };
    w <= rw && as_u64(mask) == Some(0) && same_bits(addr, req_addr, s, info)
}
fn guard<const K: usize>(
    mut a: Vec<V>,
    s: &mut Solver<B129>,
    f: &mut Frame,
    info: SourceLoc,
) -> ResultV {
    let marker = reference(&a.pop().unwrap());
    let ok = match K {
        0 => bare(&a, s, info),
        1 => disabled(&a, f, s, info),
        2 => covered(&a, s, info),
        3 => aligned(&a[2], &a[3], s, info),
        4 => aligned(&a[0], &a[1], s, info),
        5 => zero_fragment(&a, s, info),
        _ => unreachable!(),
    };
    if ok {
        // The rule name identifies the precondition. Preserve its operands
        // before the call-local PMP count is narrowed.
        let args = match K {
            0 => vec![a[0].clone(), a[1].clone(), a[2].clone(), V::Bool(false)],
            1 => {
                let Some(UVal::Init(n)) = f.lets().get(&reference(&a[5])) else {
                    unreachable!()
                };
                vec![a[3].clone(), n.clone(), V::Bool(true)]
            }
            2 => vec![a[1].clone(), a[2].clone(), V::I64(0), V::I64(1 << 32)],
            3 => a[2..].to_vec(),
            5 => vec![a[0].clone(), a[1].clone(), a[3].clone()],
            _ => a,
        };
        s.add_event(Event::Abstract {
            name: marker,
            primitive: true,
            args,
            return_value: V::Bool(true),
        });
    }
    Ok(V::Bool(ok))
}
fn fragment_mask(a: Vec<V>, _: &mut Solver<B129>, _: &mut Frame, _: SourceLoc) -> ResultV {
    let w = width(&a[0]).unwrap();
    Ok(V::Bits(B129::new(((1u64 << w) - 1) & 0xff, 8)))
}
fn result<const K: usize>(a: Vec<V>, _: &mut Solver<B129>, _: &mut Frame, _: SourceLoc) -> ResultV {
    Ok(match K {
        0 => V::Struct(
            [
                (reference(&a[0]), a[2].clone()),
                (reference(&a[1]), V::I64(0)),
            ]
            .into_iter()
            .collect(),
        ),
        2 => V::Ctor(reference(&a[0]), Box::new(first(&a[1]).unwrap().clone())),
        3 => V::Ctor(
            reference(&a[0]),
            Box::new(V::Struct(
                [
                    (reference(&a[1]), a[3].clone()),
                    (reference(&a[2]), V::I128(0)),
                ]
                .into_iter()
                .collect(),
            )),
        ),
        4 => V::Bool(true),
        5 => V::Ctor(reference(&a[0]), Box::new(V::I128(0))),
        _ => unreachable!(),
    })
}
// Limit the let override to the proved call. Other consumers (including
// CSR reads) and every fallback see the actual platform count.
fn replace_count(a: Vec<V>, _: &mut Solver<B129>, f: &mut Frame, _: SourceLoc) -> ResultV {
    let Some(UVal::Init(old)) = f
        .lets_mut()
        .insert(reference(&a[0]), UVal::Init(a[1].clone()))
    else {
        unreachable!()
    };
    Ok(old)
}
pub(in crate::whole_model) fn install<'a>(
    defs: &mut Vec<Def<Name, B129>>,
    sym: &mut Symtab<'a>,
) -> Result<(), String> {
    use Exp::{Id, Ref};
    use Instr::*;
    let flag = sym.intern("zsailspan_guard");
    let saved = sym.intern("zsailspan_original_count");
    let info = SourceLoc::unknown();
    for (k, (target, label)) in RULES.into_iter().enumerate() {
        let wrapper = sym.intern(label);
        let id = |key: &str| {
            sym.get(key)
                .ok_or_else(|| format!("missing RV32 symbol {key}"))
        };
        let original = id(target)?;
        let (mut params, ret) = defs
            .iter()
            .find_map(|d| match d {
                Def::Val(n, p, r) if *n == original => Some((p.clone(), r.clone())),
                _ => None,
            })
            .ok_or("missing upstream signature")?;
        let mut names = defs
            .iter()
            .find_map(|d| match d {
                Def::Fn(n, p, _) if *n == original => Some(p.clone()),
                _ => None,
            })
            .ok_or("missing upstream body")?;
        let plain: Vec<_> = names.iter().copied().map(Id).collect();
        let mut args = plain.clone();
        let mut hits = 0;
        for d in defs.iter_mut() {
            let Def::Fn(owner, _, body) = d else { continue };
            if *owner == original
                || (k == 0 && *owner != id("zvmem_read_addr")? && *owner != id("zvmem_write_addr")?)
            {
                continue;
            }
            for ins in body {
                if let Call(_, false, n, actual, _) = ins
                    && *n == original
                {
                    if k == 0 {
                        actual.push(Exp::Field(
                            Box::new(Id(id("zaccess_info")?)),
                            id("zeff_privilege")?,
                        ));
                    }
                    *n = wrapper;
                    hits += 1;
                }
            }
        }
        if hits == 0 || (k == 0 && hits != 2) {
            return Err(format!("unexpected call sites for {target}: {hits}"));
        }
        let count = id("zsys_pmp_count")?;
        // Guard inputs must be Isla reads. Only names used as field keys,
        // tuple constructors or let bindings may travel by reference.
        let output = match k {
            0 => {
                let eff = id("zeff_privilege")?;
                params.push(Ty::Enum(id("zPrivilege")?));
                names.push(eff);
                args.extend([
                    Id(eff),
                    Id(id("zMachine")?),
                    Id(id("zcur_privilege")?),
                    Id(id("zmstatus")?),
                    Ref(id("zbits")?),
                ]);
                vec![
                    Ref(id("ztuplez3z5i64_z5i640")?),
                    Ref(id("ztuplez3z5i64_z5i641")?),
                    plain[1].clone(),
                ]
            }
            1 => {
                args.extend([
                    Id(id("zMachine")?),
                    Ref(count),
                    Id(id("zpmpcfg_n")?),
                    Ref(id("zbits")?),
                ]);
                vec![]
            }
            2 => {
                args.extend([Ref(id("zbase")?), Ref(id("zsizze")?)]);
                vec![Ref(id("zSomezIRPMA_RegionzK")?), plain[0].clone()]
            }
            3 => vec![
                Ref(id(
                    "zOkzIz8ESplittabilityz5zCiz9zCEmisaligned_exceptionz5zK",
                )?),
                Ref(id("ztuplez3z5enumz0zzSplittability_z5i0")?),
                Ref(id("ztuplez3z5enumz0zzSplittability_z5i1")?),
                Id(id("zCannotSplit")?),
            ],
            4 => vec![],
            5 => {
                args.extend([
                    Id(id("zrv32_request_address")?),
                    Id(id("zrv32_request_width")?),
                    Id(id("zrv32_request_mask")?),
                ]);
                vec![Ref(id("zSomezIizK")?)]
            }
            _ => unreachable!(),
        };
        args.push(Ref(wrapper));
        let slow = Call(Loc::Id(RETURN), false, original, plain.clone(), info);
        let mut body = vec![
            Decl(flag, Ty::Bool, info),
            PrimopVariadic(
                Loc::Id(flag),
                [
                    guard::<0>,
                    guard::<1>,
                    guard::<2>,
                    guard::<3>,
                    guard::<4>,
                    guard::<5>,
                ][k],
                args,
                info,
            ),
            Jump(Id(flag), 5, info),
            slow.clone(),
            End,
        ];
        if k == 1 {
            body.extend([
                Decl(saved, Ty::I64, info),
                PrimopVariadic(
                    Loc::Id(saved),
                    replace_count,
                    vec![Ref(count), Exp::I64(0)],
                    info,
                ),
                slow,
                PrimopVariadic(
                    Loc::Id(saved),
                    replace_count,
                    vec![Ref(count), Id(saved)],
                    info,
                ),
                End,
            ]);
        } else if k == 5 {
            body.extend([
                PrimopVariadic(
                    Loc::Id(id("zrv32_request_mask")?),
                    fragment_mask,
                    vec![plain[1].clone()],
                    info,
                ),
                PrimopVariadic(Loc::Id(RETURN), result::<5>, output, info),
                End,
            ]);
        } else {
            body.extend([
                PrimopVariadic(
                    Loc::Id(RETURN),
                    [
                        result::<0>,
                        result::<1>,
                        result::<2>,
                        result::<3>,
                        result::<4>,
                        result::<5>,
                    ][k],
                    output,
                    info,
                ),
                End,
            ]);
        }
        defs.push(Def::Val(wrapper, params, ret));
        defs.push(Def::Fn(wrapper, names, body));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
