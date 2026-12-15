//! Compare a factor with the T01 equation over fresh formal operands. In
//! particular, no successor assumption can make a reversed arm pass.
use super::*;
use crate::whole_model::local_relation::LocalRelation;
use Exp::*;

fn b(t: Expression) -> Box<Expression> {
    Box::new(t)
}
fn u(n: u64) -> Expression {
    bits64(n, 64)
}
fn add(x: Expression, n: u64) -> Expression {
    Bvadd(b(x), b(u(n)))
}
fn sub(x: Expression, n: u64) -> Expression {
    Bvsub(b(x), b(u(n)))
}
fn mask(x: Expression, n: u64) -> Expression {
    Bvand(b(x), b(u(n)))
}
fn low(width: u32, x: Expression) -> Expression {
    Extract(width - 1, 0, b(x))
}
fn eq(x: Expression, y: Expression) -> Expression {
    Eq(b(x), b(y))
}
fn index(offset: Expression) -> Expression {
    ZeroExtend(64, b(offset))
}
fn all(guards: Vec<Expression>) -> Expression {
    guards
        .into_iter()
        .reduce(|x, y| And(b(x), b(y)))
        .unwrap_or(Bool(true))
}

fn has_type(t: &Ty, field: Field) -> bool {
    match t {
        Ty::Array(index, value) if field.3 => {
            matches!((&**index,&**value),(Ty::BitVec(128),Ty::BitVec(width)) if *width==field.2)
        }
        Ty::BitVec(width) => !field.3 && *width == field.2,
        _ => false,
    }
}

fn equivalent(
    solver: &mut Solver<B129>,
    label: &str,
    value: &str,
    actual: Expression,
    expected: Expression,
) {
    let diff = Neq(b(actual.clone()), b(expected.clone()));
    match solver.check_sat_with(&diff, SourceLoc::unknown()) {
        SmtResult::Unsat => (),
        SmtResult::Sat => panic!(
            "{label} {value} expected {expected:?}, got {actual:?}, witness {:?}",
            smt::Model::new(solver)
        ),
        SmtResult::Unknown => panic!("{label} {value} indeterminate {diff:?}"),
    }
}

pub(super) fn verify(issue: &str, row: Row, slots: &Slots, exit: &NativeExit) {
    let label = format!(
        "{issue} slot {} tag {} target {:?} taken {:?}",
        row.slot, row.tag, exit.target, exit.taken
    );
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    let mut actual = vec![];
    for def in exit.origin.inherited() {
        solver.add(def.clone());
    }
    for &field in row.reads {
        let symbol = exit.origin.formal_inputs()[&slots[&field]];
        assert!(
            exit.origin.inherited().any(
                |def| matches!(def, Def::DeclareConst(n,t) if *n==symbol && has_type(t,field))
            ),
            "{label} undeclared {field:?}"
        );
    }
    for def in exit.definitions() {
        match def {
            Def::Assert(guard) => actual.push(guard.clone()),
            _ => solver.add(def.clone()),
        }
    }
    let input = |field| value_smt(&exit.operands[&slots[&field]]).unwrap();
    let g = |i| input(r(i));
    // Map keys and presence flags also carry indices. Only the named
    // architectural vector participates in the GPR validity mask.
    let gpr = |f: &Field| match f {
        Field("xdp_regs", Some(i), 64, false) => Some(*i),
        _ => None,
    };
    // R10 in the stack range check is a raw frame field.
    let read_mask = match row.slot {
        15 => 1 << 9,
        _ => row
            .reads
            .iter()
            .filter_map(gpr)
            .fold(0, |mask, i| mask | (1 << i)),
    };
    let mut guards = vec![];
    if read_mask != 0 {
        guards.push(eq(
            Bvand(b(input(D)), b(bits64(read_mask, 16))),
            bits64(0, 16),
        ));
    }
    let condition = match row.slot {
        3 => Some(Bvult(b(g(7)), b(u(16)))),
        9 => Some(eq(g(8), u(0))),
        17 => Some(Bvuge(b(g(9)), b(g(7)))),
        20 => Some(Bvult(b(g(9)), b(g(7)))),
        27 => Some(eq(g(0), u(0))),
        _ => None,
    };
    if let Some(condition) = condition {
        guards.push(if exit.taken.unwrap() {
            condition
        } else {
            Not(b(condition))
        });
    } else {
        assert_eq!(exit.taken, None, "{label}");
    }

    let mut expected = BTreeMap::new();
    let mut before_lookup = None;
    let mut data = None;
    let mut memory_checks = vec![];
    if let Some(rule) = row.access() {
        let memory = exit
            .memory
            .as_ref()
            .unwrap_or_else(|| panic!("{label} missing memory"));
        assert_eq!(memory.rule, Some(rule), "{label}");
        if row.tag != 3 {
            let ordinal = usize::from(row.slot == 26);
            let candidate = &exit.candidates[ordinal];
            let key = candidate.key.as_ref().expect("access observation");
            assert_eq!(
                (&key.object, key.width),
                (&memory.key.object, memory.key.width),
                "{label} observation interval"
            );
            memory_checks.push((
                "observation start",
                value_smt(&key.start).unwrap(),
                value_smt(&memory.key.start).unwrap(),
            ));
            memory_checks.push((
                "observation value",
                value_smt(&candidate.payload).unwrap(),
                value_smt(&memory.value).unwrap(),
            ));
        }
        assert_eq!(memory.key.width, rule.width, "{label}");
        assert_eq!(memory.lookup_map, (row.slot == 26).then_some(1), "{label}");
        let addr = add(g(rule.base_register), rule.displacement as u64);
        let (object, offset, array, at) = match row.tag {
            1 => {
                let off = sub(addr.clone(), 0x10000);
                guards.push(Bvule(b(off.clone()), b(u(4096 - u64::from(rule.width)))));
                guards.push(Bvule(
                    b(add(off.clone(), u64::from(rule.width))),
                    b(input(L)),
                ));
                (LogicalObject::Packet, off.clone(), P, off)
            }
            2 => {
                let off = sub(addr.clone(), 0x2000);
                guards.push(Bvule(b(off.clone()), b(u(12))));
                (LogicalObject::Context, off.clone(), CTX, off)
            }
            3 => {
                guards.push(eq(g(10), u(0x4000)));
                guards.push(Bvuge(b(addr.clone()), b(u(0x3e00))));
                guards.push(Bvult(b(addr.clone()), b(u(0x4000))));
                (
                    LogicalObject::Stack,
                    sub(addr.clone(), 0x4000),
                    STACK,
                    sub(addr.clone(), 0x3c00),
                )
            }
            5 => {
                // Single map slot, four-byte element, exactly one legal start.
                guards.push(eq(input(RESULT), u(0x9000)));
                guards.push(eq(addr.clone(), u(0x9000)));
                let key = exit.operands[&slots[&BUSINESS]].clone();
                let lane = Bvlshr(b(sub(addr.clone(), 0x9000)), b(u(3)));
                (
                    LogicalObject::MapValue {
                        id: 1,
                        business_key: key,
                    },
                    Bvsub(b(addr.clone()), b(input(RESULT))),
                    VALUES,
                    lane,
                )
            }
            _ => unreachable!(),
        };
        assert_eq!(memory.key.object, object, "{label}");
        memory_checks.push(("address", value_smt(&memory.address).unwrap(), addr));
        memory_checks.push((
            "logical offset",
            value_smt(&memory.key.start).unwrap(),
            offset,
        ));
        let cell = |i| Select(b(input(array)), b(index(add(at.clone(), i))));
        let value = match row.slot {
            8 => bits64(0x33, 8),
            15 => bits64(7, 8),
            18 => low(8, g(9)),
            28 => low(32, cell(0)),
            30 => low(32, g(1)),
            _ => (0..u64::from(rule.width))
                .map(cell)
                .reduce(|l, h| Concat(b(h), b(l)))
                .unwrap(),
        };
        memory_checks.push(("data", value_smt(&memory.value).unwrap(), value.clone()));
        if rule.direction == Direction::Write {
            let write = if array == VALUES {
                Concat(b(Extract(63, 32, b(cell(0)))), b(value.clone()))
            } else {
                value.clone()
            };
            expected.insert(
                array,
                Store(b(input(array)), b(index(at.clone())), b(write)),
            );
            if array == STACK {
                expected.insert(INIT, Store(b(input(INIT)), b(index(at)), b(bits64(1, 1))));
                assert!(exit.candidates.is_empty(), "{label} private stack exposed");
            }
        }
        data = Some(value);
    } else {
        assert!(exit.memory.is_none(), "{label} spurious memory action");
    }
    if let Some(dst) = row.writes.iter().find_map(gpr) {
        let clear = bits64(0xffff ^ (1 << dst), 16);
        let dirty = if row.slot == 26 {
            Bvor(
                b(Bvand(b(input(D)), b(bits64(0x3c0, 16)))),
                b(bits64(0x3e, 16)),
            )
        } else {
            Bvand(b(input(D)), b(clear))
        };
        expected.insert(D, dirty);
        let result = match row.slot {
            0 | 1 | 28 => ZeroExtend(32, b(data.unwrap())),
            2 => Bvsub(b(g(7)), b(g(6))),
            4 | 5 | 22 => ZeroExtend(56, b(data.unwrap())),
            6 => mask(g(7), 3),
            7 => mask(g(8), 1),
            10 | 23 => g(6),
            11 => add(g(9), 2),
            13 => g(10),
            14 => sub(g(9), 1),
            16 => u(0),
            19 => add(g(9), 1),
            21 => Bvadd(b(g(8)), b(g(6))),
            24 => u(0x8000),
            26 => {
                guards.push(eq(g(1), u(0x8000)));
                let key = data.unwrap();
                // The ELF declares one hash slot. This equation is over
                // the logical entry, independent of any implementation index.
                let present = eq(input(PRESENT), bits64(1, 1));
                let matches = eq(input(SLOT_KEY), key.clone());
                let ptr = Ite(b(And(b(present), b(matches))), b(u(0x9000)), b(u(0)));
                let hit = exit.candidates.last().unwrap().hit.unwrap();
                before_lookup = Some(all(guards.clone()));
                guards.push(eq(Neq(b(ptr.clone()), b(u(0))), Bool(hit)));
                let result = if hit { ptr } else { u(0) };
                expected.insert(KEY, key);
                expected.insert(HIT, Bool(hit));
                memory_checks.push((
                    "helper ID",
                    value_smt(&exit.candidates[0].payload).unwrap(),
                    u(1),
                ));
                memory_checks.push((
                    "lookup pointer",
                    value_smt(&exit.candidates[2].payload).unwrap(),
                    result.clone(),
                ));
                expected.insert(PTR, result.clone());
                result
            }
            29 => ZeroExtend(32, b(low(32, add(g(1), 1)))),
            31 => g(8),
            32 => mask(g(0), 1),
            33 => add(g(0), 2),
            35 => u(2),
            _ => unreachable!("{label}"),
        };
        expected.insert(r(dst), result);
    }
    let guard = all(guards);
    equivalent(&mut solver, &label, "guard", all(actual), guard.clone());
    if let Some(valid) = before_lookup {
        // Both legal outcomes must still be possible at the request and
        // the key read. Only membership commits the lookup direction.
        for candidate in &exit.candidates {
            let prefix = all(exit
                .definition_prefix(candidate.prefix_definitions)
                .unwrap()
                .filter_map(|def| match def {
                    Def::Assert(condition) => Some(condition.clone()),
                    _ => None,
                })
                .collect());
            let want = if candidate.hit.is_some() {
                &guard
            } else {
                &valid
            };
            equivalent(
                &mut solver,
                &label,
                candidate.kind,
                And(b(valid.clone()), b(prefix)),
                want.clone(),
            );
        }
    }
    solver.assert(guard);
    assert_eq!(
        solver.check_sat(SourceLoc::unknown()),
        SmtResult::Sat,
        "{label} unreachable"
    );
    for (what, actual, expected) in memory_checks {
        equivalent(&mut solver, &label, what, actual, expected);
    }
    if row.slot == 36 {
        let finish = &exit.candidates[0];
        equivalent(
            &mut solver,
            &label,
            "finish",
            value_smt(&finish.payload).unwrap(),
            ZeroExtend(32, b(low(32, g(0)))),
        );
    }
    for &field in row.writes {
        let expr = exit
            .output_expression(slots[&field])
            .unwrap_or_else(|| panic!("{label} missing {field:?}"));
        let want = expected.remove(&field).unwrap();
        // The actual expression may have folded a path-constant operand,
        // or mention a cancelling term. Check its own free names against the
        // formal interface independently of the hand calculation's syntax.
        let mut work = expr.variables().into_iter().collect::<Vec<_>>();
        let mut seen = std::collections::HashSet::new();
        let mut inputs = BTreeSet::new();
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some((&slot, _)) = exit
                .origin
                .formal_inputs()
                .iter()
                .find(|(_, sym)| **sym == id)
            {
                inputs.insert(slot);
            } else {
                let rhs = exit.origin.definitions()
                    .find_map(|def| match def {
                        Def::DefineConst(name, term) if *name == id => Some(term),
                        Def::Assert(Eq(lhs,rhs)) if **lhs==Var(id) && exit.origin.prefix().any(|ev|matches!(ev, isla_lib::smt::Event::ReadMem{value:Value::Symbolic(name),..} if *name==id))=>Some(&**rhs),
                        _ => None,
                    })
                    .unwrap_or_else(|| panic!("{label} independent input {id}"));
                work.extend(rhs.variables());
            }
        }
        assert_eq!(
            exit.free_inputs(&expr),
            Some(inputs),
            "{label} {field:?} free inputs"
        );
        equivalent(&mut solver, &label, field.0, expr, want);
    }
    assert!(expected.is_empty(), "{label} missing outputs {expected:?}");
}
