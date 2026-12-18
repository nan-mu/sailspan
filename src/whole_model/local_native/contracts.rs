//! Typed proof projections. The native execution remains a single flat
//! request. These formulas expose preconditions, failure cuts and possible
//! result directions to the static consumers, without executing the request.
use super::*;
use crate::relation::value_smt as term;
use isla_lib::smt::smtlib::{Exp, bits64};
type E = Exp<Sym>;
type Parents = BTreeMap<FactorChoice, Vec<FactorChoice>>;
fn c(v: u64) -> E {
    bits64(v, 64)
}
fn add(a: E, b: E) -> E {
    E::Bvadd(a.into(), b.into())
}
fn sub(a: E, b: E) -> E {
    E::Bvsub(a.into(), b.into())
}
fn eq(a: E, b: E) -> E {
    E::Eq(a.into(), b.into())
}
fn le(a: E, b: E) -> E {
    E::Bvule(a.into(), b.into())
}
fn and(a: E, b: E) -> E {
    E::And(a.into(), b.into())
}
fn not(a: E) -> E {
    E::Not(a.into())
}

pub(super) fn project(
    eval: &Evaluator,
    pc: u64,
    tag: u64,
    exits: &mut Vec<NativeExit>,
    prior: &Parents,
    next: &mut Parents,
) -> Result<(), String> {
    let mut expanded = Vec::new();
    for (old, mut e) in std::mem::take(exits).into_iter().enumerate() {
        let result = name(eval.shared, "ebpf_helper_result")?;
        e.operands.retain(|s, _| s.register != result);
        e.reads.retain(|s, _| s.register != result);
        // The helper frame limit is fixed by the read-only r10 ABI.
        // Non-stack requests have no variable dependence on that bound.
        if tag != 3 && e.candidates.iter().any(|x| x.kind == "helper_call") {
            let bank = name(eval.shared, "xdp_regs")?;
            e.operands
                .retain(|s, _| s.register != bank || s.index != Some(10));
        }
        let parents = e
            .origin
            .parent
            .and_then(|p| prior.get(&p))
            .map(|v| v.iter().copied().map(Some).collect())
            .unwrap_or_else(|| vec![e.origin.parent]);
        let key = FactorChoice {
            pc,
            case: tag,
            exit: old,
        };
        let alternatives = describe(eval, tag, &mut e)?;
        for (i, parent) in parents.into_iter().enumerate() {
            let index = expanded.len();
            let mut base = e.clone();
            if i > 0 {
                base.scope = inference::fresh_scope()?;
            }
            base.origin.parent = parent;
            next.entry(key)
                .or_default()
                .push(FactorChoice { exit: index, ..key });
            expanded.push(base);
            for alternative in &alternatives {
                let mut derived = alternative.clone();
                derived.scope = inference::fresh_scope()?;
                derived.origin.parent = parent;
                derived.projection = Some(index);
                if derived.disposition == Some(0) {
                    next.entry(key).or_default().push(FactorChoice {
                        exit: expanded.len(),
                        ..key
                    });
                }
                expanded.push(derived);
            }
        }
    }
    *exits = expanded;
    Ok(())
}

fn describe(eval: &Evaluator, tag: u64, e: &mut NativeExit) -> Result<Vec<NativeExit>, String> {
    let mut extras = vec![];
    if e.disposition != Some(0) {
        return Ok(extras);
    }
    let Some(m) = e.memory.clone() else {
        return Ok(extras);
    };
    let shared = eval.shared;
    let slot =
        |label: &str, index: Option<usize>, width: u32, array: bool| -> Result<Slot, String> {
            Ok(Slot {
                register: name(shared, label)?,
                index,
                width,
                array,
            })
        };
    let formal = |s: Slot| -> Result<Value, String> {
        e.origin
            .formal_inputs()
            .get(&s)
            .copied()
            .map(Value::Symbolic)
            .ok_or_else(|| format!("missing typed input {s:?}"))
    };
    let get = |label, width| slot(label, None, width, false);
    let n = u64::from(m.key.width);
    let addr = term(&m.address)?;
    let off = term(&m.key.start)?;
    let helper = m.direction == Direction::LookupKey;
    let writing = m.direction == Direction::Write;
    let mut checks = Vec::new();
    let code;
    let mut fault = None;
    let mut stack_update = None;
    match tag {
        1 => {
            let len = term(&formal(get("xdp_len", 64)?)?)?;
            let extent = eval.limits.packet_extent();
            checks.push(le(off.clone(), c(extent - n)));
            let end = le(add(off.clone(), c(n)), len);
            if !helper {
                fault = Some((4, end));
            } else {
                checks.push(end);
            }
            code = 0x22;
        }
        2 => {
            checks.push(le(off.clone(), c(16 - n)));
            if writing {
                checks.push(le(c(8), off.clone()));
            }
            code = 0x23;
        }
        3 => {
            let top = eval.binding.stack_top;
            let fp = slot("xdp_regs", Some(10), 64, false)?;
            let frame = formal(fp)?;
            checks.push(eq(term(&frame)?, c(top)));
            e.operands.insert(fp, frame);
            checks.push(le(c(top - 512), addr.clone()));
            checks.push(le(addr.clone(), c(top - n)));
            code = 0x24;
            let init = slot("xdp_stack_initialized", None, 1, true)?;
            let mut bitmap = term(&formal(init)?)?;
            let mut readable = E::Bool(true);
            for j in 0..n {
                let i = E::ZeroExtend(64, add(sub(addr.clone(), c(top - 1024)), c(j)).into());
                if writing {
                    bitmap = E::Store(bitmap.into(), i.into(), bits64(1, 1).into())
                } else {
                    readable = and(
                        readable,
                        eq(E::Select(bitmap.clone().into(), i.into()), bits64(1, 1)),
                    )
                }
            }
            if writing {
                stack_update = Some((init, bitmap))
            } else {
                fault = Some((10, readable))
            }
        }
        4 if writing => {
            e.disposition = Some(0x25);
            e.target = None;
            e.writes.clear();
            e.memory = None;
            return Ok(extras);
        }
        4 => {
            let len = eval
                .image
                .rodata
                .as_ref()
                .map_or(0, |(_, data)| data.len() as u64);
            checks.push(if len >= n {
                le(off.clone(), c(len - n))
            } else {
                E::Bool(false)
            });
            code = 0x25;
        }
        5 => {
            let ptr = get("xdp_ebpf_map_pointer", 64)?;
            let value = formal(ptr)?;
            let base = term(&value)?;
            e.operands.insert(ptr, value);
            if let (Some(binding), Some(map)) = (&eval.binding.map, &eval.limits.map) {
                let diff = sub(base.clone(), c(binding.values_base));
                checks.push(eq(E::Bvand(diff.clone().into(), c(7).into()), c(0)));
                checks.push(E::Bvult(diff.into(), c(8 * map.entries as u64).into()));
                checks.push(if n <= map.value_bytes as u64 {
                    le(sub(addr.clone(), base), c(map.value_bytes as u64 - n))
                } else {
                    E::Bool(false)
                });
            } else {
                checks.push(E::Bool(false));
            }
            code = 0x26;
        }
        _ => return Ok(extras),
    }
    if helper {
        let handle = slot("xdp_regs", Some(1), 64, false)?;
        let arg = e.operands.get(&handle).ok_or("missing helper handle")?;
        checks.push(eq(
            term(arg)?,
            c(eval.binding.map.as_ref().map_or(0, |m| m.handle)),
        ));
    }
    let valid = checks.into_iter().reduce(and).unwrap_or(E::Bool(true));
    let stopped = |status: u8, guard: E| {
        let mut stop = e.clone();
        stop.disposition = Some(status);
        stop.target = None;
        stop.taken = None;
        stop.writes.clear();
        stop.memory = None;
        stop.candidates.retain(|c| c.kind == "helper_call");
        stop.markers.retain(|m| m.observation == Some(0) && helper);
        stop.definitions.push(Def::Assert(guard));
        stop
    };
    extras.push(stopped(code, not(valid.clone())));
    if let Some((status, guard)) = &fault {
        extras.push(stopped(*status, and(valid.clone(), not(guard.clone()))))
    }
    e.definitions.push(Def::Assert(valid));
    if let Some((_, guard)) = fault {
        e.definitions.push(Def::Assert(guard))
    }
    if writing {
        if let Some(request) = e.origin.memory_requests().next() {
            if let Some((&s, _)) = e
                .origin
                .formal_inputs()
                .iter()
                .find(|(s, _)| s.register == request.register)
            {
                e.writes.insert(s, Value::Symbolic(request.version));
            }
        }
        if let Some((s, expr)) = stack_update {
            e.writes.insert(s, formal(s)?);
            e.effects.insert(s, expr);
        }
    }
    if helper && let (Some(map), Some(binding)) = (&eval.limits.map, &eval.binding.map) {
        let key = term(&m.value)?;
        let mut hits = vec![];
        for i in 0..map.entries {
            let condition = match map.kind {
                crate::whole_model::MapKind::Array => eq(key.clone(), bits64(i as u64, 32)),
                crate::whole_model::MapKind::Hash => {
                    let present = term(&formal(slot("xdp_map_present", Some(i), 1, false)?)?)?;
                    let k = term(&formal(slot("xdp_map_keys", Some(i), 32, false)?)?)?;
                    and(eq(present, bits64(1, 1)), eq(k, key.clone()))
                }
            };
            hits.push(condition);
        }
        let exists = hits
            .iter()
            .cloned()
            .reduce(|a, b| E::Or(a.into(), b.into()))
            .unwrap_or(E::Bool(false));
        let key_slot = get("xdp_last_map_key", 32)?;
        let hit_slot = get("xdp_last_map_hit", 1)?;
        let ptr_slot = get("xdp_last_map_ptr", 64)?;
        let ret = slot("xdp_regs", Some(0), 64, false)?;
        let witness = get("ebpf_helper_result", 64)?;
        e.operands.remove(&witness);
        e.reads.remove(&witness);
        let result_witness = formal(witness)?;
        let mut success = e.clone();
        for (arm, hit) in [(&mut success, true), (e, false)] {
            let ptr = if !hit {
                bv(0, 64)
            } else if hits.len() == 1 {
                bv(binding.values_base, 64)
            } else {
                result_witness.clone()
            };
            let guard = if !hit {
                not(exists.clone())
            } else if hits.len() == 1 {
                exists.clone()
            } else {
                let result = term(&ptr)?;
                hits.iter()
                    .cloned()
                    .enumerate()
                    .map(|(i, h)| and(h, eq(result.clone(), c(binding.values_base + i as u64 * 8))))
                    .reduce(|a, b| E::Or(a.into(), b.into()))
                    .unwrap_or(E::Bool(false))
            };
            arm.definitions.push(Def::Assert(guard));
            for (s, v) in [
                (key_slot, m.value.clone()),
                (hit_slot, Value::Bool(hit)),
                (ptr_slot, ptr.clone()),
            ] {
                arm.effects.insert(s, term(&v)?);
                arm.writes.insert(s, v);
            }
            arm.effects.insert(ret, term(&ptr)?);
            let end = arm.definitions.len();
            if let Some(candidate) = arm.candidates.iter_mut().find(|c| c.kind == "map_lookup") {
                candidate.prefix_definitions = end;
                candidate.hit = Some(hit);
                candidate.marker = Some(ptr_slot.register);
                candidate.payload = ptr;
            }
        }
        extras.push(success);
    }
    Ok(extras)
}
