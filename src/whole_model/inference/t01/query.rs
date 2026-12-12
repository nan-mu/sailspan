//! #68. A hand-built projection of T01 onto the data used by the query API.
//! No LocalProgram, instruction evaluator or stage-three traversal is involved.
use super::super::t01::oracle::same_global;
use super::super::{
    Arm, Arrival, ArrivalCase, ByteSource, Edge, Forest, HelperKeyProjection, HelperRead,
    HelperSnapshot, Incoming, Instance, MemoryKey, MigrationStep, ObservationRef, ObservationTree,
    Occurrence, bv,
    ebpf::{AccessRule, Direction, LogicalObject, ObjectId, OffsetTerm, Pointer, Register},
    t01::common::{elf, pc},
};
use super::*;
use crate::relation::value_smt;
use isla_lib::smt::{
    Model,
    smtlib::{Ty, bits64},
};
use object::{Object, ObjectSection};
use std::collections::BTreeSet;

#[test]
fn stage4_query_existing_forest() {
    let ctx = smt::Context::new(smt::Config::new());
    let (forest, mut independent) = fixture(&ctx);
    let query = |slot, kind| {
        let selected = forest.query_where(|_, o| o.pc == pc(slot) && o.event.kind == kind);
        for &r in &selected.leaves {
            let o = forest.occurrence(r).unwrap();
            assert_eq!((o.pc, o.event.kind), (pc(slot), kind), "#68 {r:?}");
        }
        selected
    };
    let x = query(36, "finish");
    let a = query(8, "packet_write");
    // Query order and the choice of a representative within a leaf do
    // not change the set of actual occurrences belonging to that leaf.
    let groups = |tree: &ObservationTree| {
        assert_eq!(tree.leaves.len(), tree.cases.len());
        let mut groups = tree
            .leaves
            .iter()
            .map(|&leaf| {
                let mut cases = tree.matching_cases(leaf).unwrap().to_vec();
                assert!(cases.contains(&leaf));
                cases.sort();
                cases
            })
            .collect::<Vec<_>>();
        groups.sort();
        (
            groups,
            tree.arrivals.clone(),
            tree.instances.clone(),
            tree.pending.clone(),
        )
    };
    assert_eq!(
        groups(&a),
        groups(&query(8, "packet_write")),
        "#68 A after X"
    );
    assert_eq!(groups(&x), groups(&query(36, "finish")), "#68 X after A");
    assert_eq!(groups(&forest.query("finish")), groups(&x));
    assert_eq!(
        groups(&forest.query("map_lookup")),
        groups(&query(26, "map_lookup"))
    );
    assert_eq!(
        groups(&forest.query("helper_call")),
        groups(&query(26, "helper_call"))
    );
    assert_eq!(forest.query("packet_write").leaves.len(), 8);
    for (slot, tree, count) in [
        (36, x, 17),
        (8, a, 1),
        (15, query(15, "packet_write"), 1),
        (18, query(18, "packet_write"), 6),
        (22, query(22, "packet_read"), 8),
        (26, query(26, "helper_call"), 8),
        (26, query(26, "packet_read"), 8),
        (26, query(26, "map_lookup"), 8),
        (28, query(28, "map_read"), 8),
        (30, query(30, "map_write"), 8),
    ] {
        assert_eq!(tree.leaves.len(), count, "#68 slot {slot}");
        check_tree(&forest, &mut independent, slot, &tree);
    }
}

// Control histories in source slots, independent of the fixture's arrival IDs.
fn histories(slot: usize) -> BTreeSet<Vec<usize>> {
    let mut paths = BTreeSet::new();
    if slot == 36 {
        paths.insert(vec![0, 35, 36]);
    }
    for b in [13, 10] {
        for n in 0..=3 {
            for hit in [false, true] {
                let mut path = vec![0, 4, b, 15];
                path.extend(std::iter::repeat_n(18, n));
                path.push(21);
                if hit {
                    path.push(28);
                }
                path.extend([31, 36]);
                match slot {
                    8 => path.truncate(2),
                    15 if b == 10 => path.truncate(4),
                    18 if n > 0 => path.truncate(4 + n),
                    22 | 26 => path.truncate(5 + n),
                    28 | 30 if hit => path.truncate(6 + n),
                    36 => (),
                    _ => continue,
                }
                paths.insert(path);
            }
        }
    }
    paths
}

fn edge(from: usize, to: usize) -> Edge {
    use Arm::*;
    let (at, arm) = match (from, to) {
        (0, 35) => (3, Taken),
        (0, 4) => (3, Fallthrough),
        (4, 13) => (9, Taken),
        (4, 10) => (9, Fallthrough),
        (10, 15) => (12, Jump),
        (13, 15) => (13, Sequential),
        (15, 21) => (17, Taken),
        (15, 18) => (17, Fallthrough),
        (18, 18) => (20, Taken),
        (18, 21) => (20, Fallthrough),
        (21, 31) => (27, Taken),
        (21, 28) => (27, Fallthrough),
        (28, 31) => (28, Sequential),
        (31, 36) => (34, Jump),
        (35, 36) => (35, Sequential),
        _ => panic!("#68 {from} -> {to}"),
    };
    Edge {
        source: pc(at),
        arm,
        target: Some(pc(to)),
    }
}

fn check_tree(f: &Forest, solver: &mut Solver<B129>, slot: usize, tree: &ObservationTree) {
    let mut expected = histories(slot);
    let mut instances = BTreeSet::new();
    let mut arrivals = BTreeSet::new();
    assert!(tree.pending.is_empty());
    assert_eq!(tree.cases.len(), tree.leaves.len());
    for &leaf in &tree.leaves {
        let kind = f.occurrence(leaf).unwrap().event.kind;
        let mut path = vec![0];
        path.extend(
            f.migration_history(leaf)
                .unwrap()
                .iter()
                .map(|m| (m.edge.target.unwrap() / 8) as usize),
        );
        assert!(
            expected.remove(&path),
            "#68 slot {slot} unexpected/duplicate {path:?}"
        );
        let cases = tree.matching_cases(leaf).unwrap();
        assert!(cases.contains(&leaf));
        let mut outcomes = BTreeSet::new();
        for &case in cases {
            let o = f.occurrence(case).unwrap();
            assert_eq!(o.reference, case);
            assert_eq!((o.pc, o.event.kind), (pc(slot), kind), "#68 {path:?}");
            assert_eq!(
                f.instances[case.instance].arrival,
                f.instances[leaf.instance].arrival
            );
            let mut id = case.instance;
            let mut chain = Vec::new();
            loop {
                let node = &f.instances[id];
                instances.insert(id);
                arrivals.insert(node.arrival);
                chain.push(id);
                let Some(incoming) = &node.predecessor else {
                    break;
                };
                id = incoming.predecessor;
            }
            chain.reverse();
            assert_eq!(
                chain
                    .iter()
                    .map(|&i| f.instances[i].source)
                    .collect::<Vec<_>>(),
                path.iter().copied().map(pc).collect::<Vec<_>>()
            );
            let migrations = f.migration_history(case).unwrap();
            assert_eq!(
                migrations.iter().map(|m| m.edge).collect::<Vec<_>>(),
                path.windows(2)
                    .map(|p| edge(p[0], p[1]))
                    .collect::<Vec<_>>(),
                "#68 {path:?}"
            );
            for (m, p) in migrations.iter().zip(chain.windows(2)) {
                same_global(
                    &m.input.global,
                    &f.instances[p[0]].output.global,
                    "#68 predecessor",
                );
                same_global(
                    &m.output.global,
                    &f.instances[p[1]].input.global,
                    "#68 successor",
                );
            }
            let hit = match kind {
                "map_lookup" => Some(o.event.fields["hit"] == bv(1, 8)),
                _ if path.contains(&31) => Some(path.contains(&28)),
                "map_read" | "map_write" => Some(true),
                _ => None,
            };
            assert!(outcomes.insert(hit), "#68 duplicate {path:?} {hit:?}");
            check_case(f, solver, &path, &chain, case, hit);
        }
        assert_eq!(
            cases.len(),
            if kind == "map_lookup" { 2 } else { 1 },
            "#68 {path:?} {kind}"
        );
    }
    assert!(expected.is_empty(), "#68 missing {expected:?}");
    assert_eq!(tree.instances, instances, "#68 slot {slot}");
    assert_eq!(tree.arrivals, arrivals, "#68 slot {slot}");
}

fn expr(value: &Value) -> Expression {
    value_smt(value).unwrap()
}
fn eq(a: Expression, b: Expression) -> Expression {
    Exp::Eq(a.into(), b.into())
}
fn and(a: Expression, b: Expression) -> Expression {
    Exp::And(a.into(), b.into())
}
fn add(a: Expression, b: Expression) -> Expression {
    Exp::Bvadd(a.into(), b.into())
}
fn mask(a: Expression, b: u64) -> Expression {
    Exp::Bvand(a.into(), bits64(b, 8).into())
}
fn le32(bytes: [Expression; 4]) -> Expression {
    bytes
        .into_iter()
        .rev()
        .reduce(|a, b| Exp::Concat(a.into(), b.into()))
        .unwrap()
}

fn impossible(solver: &mut Solver<B129>, bad: Expression, path: &[usize], slot: usize) {
    match solver.check_sat_with(&bad, SourceLoc::unknown()) {
        SmtResult::Unsat => (),
        SmtResult::Unknown => panic!("#68 {path:?} slot {slot} unknown {bad:?}"),
        SmtResult::Sat => panic!(
            "#68 {path:?} slot {slot} mismatch {bad:?} witness {:?}",
            Model::new(solver)
        ),
    }
}

fn check_case(
    f: &Forest,
    solver: &mut Solver<B129>,
    path: &[usize],
    chain: &[usize],
    case: ObservationRef,
    hit: Option<bool>,
) {
    let o = f.occurrence(case).unwrap();
    let slot = o.pc as usize / 8;
    let kind = o.event.kind;
    let original = &f.entry.as_ref().unwrap().original;
    let x = |i: usize| expr(&original[&format!("packet_{i}")]);
    let l = expr(&original["packet_length"]);
    let short = path.contains(&35);
    let b = usize::from(path.contains(&10));
    let n = path.iter().filter(|&&s| s == 18).count();
    let bytes = [
        x(0),
        x(1),
        if b == 1 { bits64(7, 8) } else { x(2) },
        if n == 0 {
            x(3)
        } else {
            bits64(n as u64 - 1, 8)
        },
    ];
    let key = le32(bytes.clone());
    let mut condition = if short {
        Exp::Bvult(l.into(), bits64(16, 64).into())
    } else {
        Exp::Bvuge(l.into(), bits64(16, 64).into())
    };
    if slot != 8 && !short {
        condition = and(condition, eq(mask(x(1), 1), bits64(b as u64, 8)));
        if slot == 18 {
            condition = and(
                condition,
                Exp::Bvuge(mask(x(0), 3).into(), bits64(n as u64, 8).into()),
            );
        } else if slot != 15 {
            condition = and(condition, eq(mask(x(0), 3), bits64(n as u64, 8)));
        }
        if let Some(hit) = hit {
            let found = and(
                eq(expr(&original["map_present_0"]), bits64(1, 1)),
                eq(expr(&original["map_key_0"]), key.clone()),
            );
            condition = and(condition, eq(found, Exp::Bool(hit)));
        }
    }
    let actual = o
        .relation
        .global
        .constraints()
        .cloned()
        .fold(Exp::Bool(true), and);
    impossible(
        solver,
        Exp::Neq(actual.into(), condition.clone().into()),
        path,
        slot,
    );
    assert!(
        solver.check_sat_with(&condition, SourceLoc::unknown()) == SmtResult::Sat,
        "#68 {path:?} unreachable"
    );
    let value = |v: &Value, expected| eq(expr(v), expected);
    let mut checks = Vec::new();
    let mut order = vec![(0, 0, "context_read"), (1, 0, "context_read")];
    if !short {
        order.extend([
            (4, 0, "packet_read"),
            (5, 0, "packet_read"),
            (8, 0, "packet_write"),
        ]);
        if b == 1 {
            order.push((15, 0, "packet_write"));
        }
        order.extend(std::iter::repeat_n((18, 0, "packet_write"), n));
        if path.contains(&21) {
            order.push((22, 0, "packet_read"));
            if slot != 22 {
                order.push((26, 0, "helper_call"));
                if kind != "helper_call" {
                    order.push((26, 1, "packet_read"));
                    if kind != "packet_read" {
                        order.push((26, 2, "map_lookup"));
                    }
                }
            }
        }
        if path.contains(&28) {
            order.push((28, 0, "map_read"));
            if slot != 28 {
                order.push((30, 0, "map_write"));
            }
        }
    }
    if slot == 36 {
        order.push((36, 0, "finish"));
    }
    let history = f.history(case).unwrap();
    // A request and its key read are common to both lookup results. Match
    // their original references even on a hit, not just the same PC/value.
    let own_refs: Vec<_> = chain
        .iter()
        .flat_map(|&id| f.instances[id].observations.iter().map(|e| e.reference))
        .take(order.len())
        .collect();
    assert_eq!(history, own_refs, "#68 references on {path:?}");
    let sites = history
        .iter()
        .map(|&r| {
            let e = f.occurrence(r).unwrap();
            (e.pc as usize / 8, e.ordinal, e.event.kind)
        })
        .collect::<Vec<_>>();
    assert_eq!(sites, order, "#68 {path:?}");
    assert_eq!(history.last(), Some(&case));
    let mut iteration = 0;
    for r in history {
        let e = f.occurrence(r).unwrap();
        let fields = &e.event.fields;
        let at = e.pc as usize / 8;
        match at {
            0 => checks.push(value(&fields["value"], bits64(0x10000, 32))),
            1 => checks.push(value(
                &fields["value"],
                add(
                    bits64(0x10000, 32),
                    Exp::Extract(31, 0, expr(&original["packet_length"]).into()),
                ),
            )),
            4 | 5 | 22 => checks.push(value(
                &fields["value"],
                x(if at == 22 { 8 + b } else { at - 4 }),
            )),
            8 | 15 | 18 => {
                let (start, byte) = match at {
                    8 => (4, 0x33),
                    15 => (2, 7),
                    _ => {
                        iteration += 1;
                        assert_eq!(r.instance, chain[3 + iteration]);
                        let before = &e.relation.global.state;
                        let after = &f.instances[r.instance].output.global.state;
                        assert_eq!(vector(before, "xdp_regs")[9], bv(iteration as u64 - 1, 64));
                        assert_eq!(vector(after, "xdp_regs")[9], bv(iteration as u64, 64));
                        (3, iteration as u64 - 1)
                    }
                };
                assert_eq!(
                    e.key,
                    Some(MemoryKey {
                        object: LogicalObject::Packet,
                        start: bv(start, 64),
                        width: 1
                    })
                );
                checks.push(value(&fields["value"], bits64(byte, 8)));
            }
            26 => {
                let reads = f.read_history(r).unwrap();
                let [read] = reads.as_slice() else {
                    panic!("#68 {path:?} expected one key read")
                };
                checks.push(value(read.value, key.clone()));
                assert_eq!(
                    read.key,
                    MemoryKey {
                        object: LogicalObject::Packet,
                        start: bv(0, 64),
                        width: 4
                    }
                );
                same_global(read.entry, f.entry.as_deref().unwrap(), "#68 read entry");
                for (i, expected) in bytes.iter().enumerate() {
                    let low = i as u32 * 8;
                    checks.push(eq(
                        Exp::Extract(low + 7, low, expr(read.value).into()),
                        expected.clone(),
                    ));
                }
                if e.event.kind == "helper_call" {
                    let helper = e.helper.as_ref().unwrap();
                    assert_eq!(helper.id, 1);
                    assert_eq!(helper.frame_bytes[511], bv(if b == 0 { 7 } else { 0 }, 8));
                    assert_eq!(
                        e.relation.global.stack_frame_initialized().unwrap()[511],
                        bv((b == 0) as u64, 1)
                    );
                    assert_eq!(helper.arguments[1], bv(0x10000, 64));
                    let [projection] = f.helper_key_projections(r) else {
                        panic!("#68 {path:?} key projection")
                    };
                    assert_eq!(projection.map_id, bv(1, 64));
                    let domain =
                        |g: &GlobalRelation| g.constraints().cloned().fold(Exp::Bool(true), and);
                    impossible(
                        solver,
                        Exp::Neq(
                            domain(&projection.relation.global).into(),
                            domain(&e.relation.global).into(),
                        ),
                        path,
                        at,
                    );
                } else if e.event.kind == "map_lookup" {
                    assert_eq!(fields["hit"], bv(hit.unwrap() as u64, 8));
                    assert_eq!(fields["map_id"], bv(1, 64));
                    checks.push(value(&fields["key"], key.clone()));
                } else {
                    checks.push(value(&fields["value"], key.clone()));
                }
                for index in 0..4 {
                    let expected = match index {
                        2 if b == 1 => Some((chain[3], pc(15))),
                        3 if n > 0 => Some((chain[3 + n], pc(18))),
                        _ => None,
                    };
                    let sources = read.byte_sources(index).unwrap();
                    let mut matched = false;
                    for source in sources {
                        match source {
                            ByteSource::Write {
                                instance,
                                access,
                                byte,
                                matches,
                            } => {
                                let selected =
                                    expected == Some((instance, access.instruction)) && byte == 0;
                                checks.push(eq(matches, Exp::Bool(selected)));
                                if selected {
                                    matched = true;
                                    break;
                                }
                            }
                            ByteSource::Entry => {
                                matched = expected.is_none();
                                break;
                            }
                        }
                    }
                    assert!(
                        matched,
                        "#68 {path:?} missing source {expected:?} key byte {index}"
                    );
                }
            }
            28 | 30 => {
                let v = expr(&original["map_value_0"]);
                assert_eq!(
                    e.key,
                    Some(MemoryKey {
                        object: LogicalObject::MapValue {
                            id: 1,
                            business_key: fields["key"].clone()
                        },
                        start: bv(0, 64),
                        width: 4
                    })
                );
                checks.push(value(&fields["key"], key.clone()));
                checks.push(value(
                    &fields["value"],
                    if at == 28 { v } else { add(v, bits64(1, 32)) },
                ));
            }
            36 => checks.push(value(
                &fields["action"],
                if short {
                    bits64(2, 64)
                } else {
                    add(bits64(2, 64), Exp::ZeroExtend(56, mask(x(8 + b), 1).into()))
                },
            )),
            _ => panic!("#68 slot {at}"),
        }
    }
    impossible(
        solver,
        and(
            condition,
            Exp::Not(checks.into_iter().reduce(and).unwrap().into()),
        ),
        path,
        slot,
    );
}

type StateView = BTreeMap<&'static str, Arc<Value>>;

// Named expressions have no path restrictions. All checks above use the
// declaration/definition context plus L <= 32, never a result checkpoint.
struct Data {
    base: u64,
    end: Value,
    n: Value,
    b: Value,
    z: [Value; 2],
    key: [[Value; 4]; 2],
    next: Value,
    action: [Value; 2],
}

fn fixture(ctx: &smt::Context) -> (Forest, Solver<'_, B129>) {
    use Arm::*;
    let bytes = elf();
    let file = object::File::parse(bytes.as_slice()).unwrap();
    let base = file.section_by_name("xdp").unwrap().file_range().unwrap().0;
    let mut solver = Solver::<B129>::new(ctx);
    let mut original = BTreeMap::new();
    for (name, width) in [
        ("packet_length", 64),
        ("map_value_0", 32),
        ("map_key_0", 32),
        ("map_present_0", 1),
    ]
    .map(|(k, w)| (k.to_owned(), w))
    .into_iter()
    .chain((0..32).map(|i| (format!("packet_{i}"), 8)))
    .chain((8..16).map(|i| (format!("ctx_{i}"), 8)))
    {
        original.insert(
            name,
            Value::Symbolic(solver.declare_const(Ty::BitVec(width), SourceLoc::unknown())),
        );
    }
    let packet: Vec<_> = (0..32)
        .map(|i| original[&format!("packet_{i}")].clone())
        .collect();
    let l = expr(&original["packet_length"]);
    let mut define = |e| Value::Symbolic(solver.define_const(e, SourceLoc::unknown()));
    let x = |i: usize| expr(&packet[i]);
    let data = Data {
        base,
        end: define(Exp::Extract(
            31,
            0,
            add(l.clone(), bits64(0x10000, 64)).into(),
        )),
        n: define(Exp::ZeroExtend(62, Exp::Extract(1, 0, x(0).into()).into())),
        b: define(Exp::ZeroExtend(63, Exp::Extract(0, 0, x(1).into()).into())),
        z: [8, 9].map(|i| define(Exp::ZeroExtend(56, x(i).into()))),
        key: [0, 1].map(|b| {
            [0, 1, 2, 3].map(|n| {
                define(le32([
                    x(0),
                    x(1),
                    if b == 0 { x(2) } else { bits64(7, 8) },
                    if n == 0 { x(3) } else { bits64(n - 1, 8) },
                ]))
            })
        }),
        next: define(add(expr(&original["map_value_0"]), bits64(1, 32))),
        action: [8, 9].map(|i| {
            define(Exp::Ite(
                eq(Exp::Extract(0, 0, x(i).into()), bits64(1, 1)).into(),
                bits64(3, 64).into(),
                bits64(2, 64).into(),
            ))
        }),
    };
    solver.assert(Exp::Bvule(l.into(), bits64(32, 64).into()));
    let checkpoint = smt::checkpoint(&mut solver);
    let symbols = fresh_domains::sat_prefix(&checkpoint)
        .into_iter()
        .filter_map(symbol)
        .map(|native| (native, GlobalSymbol { scope: 0, native }))
        .collect();
    let mut regs = vec![bv(0, 64); 32];
    regs[1] = bv(0x2000, 64);
    regs[10] = bv(0x4000, 64);
    let state = BTreeMap::from([
        ("xdp_pc", Arc::new(bv(0, 64))),
        ("xdp_regs", Arc::new(Value::Vector(regs))),
        ("xdp_packet", Arc::new(Value::Vector(packet))),
        ("xdp_stack", Arc::new(Value::Vector(vec![bv(0, 8); 512]))),
        (
            "xdp_stack_initialized",
            Arc::new(Value::Vector(vec![bv(0, 1); 512])),
        ),
        ("xdp_len", Arc::new(original["packet_length"].clone())),
        ("xdp_map_id", Arc::new(bv(1, 64))),
    ]);
    let entry = Arc::new(GlobalRelation {
        original: Arc::new(original),
        symbols,
        state,
        provenance: None,
        checkpoint,
    });
    let mut build = Builder {
        ctx,
        data,
        forest: Forest {
            entry: Some(entry),
            ..Forest::default()
        },
    };
    let e = build.root();
    let s = build.step(e, 3, Taken, 35, 0, 0);
    build.step(s, 35, Sequential, 36, 0, 0);
    let a = build.step(e, 3, Fallthrough, 4, 0, 0);
    for (b, branch, target, at, arm) in [
        (0, Taken, 13, 13, Sequential),
        (1, Fallthrough, 10, 12, Jump),
    ] {
        let p = build.step(a, 9, branch, target, b, 0);
        let mut predecessor = build.step(p, at, arm, 15, b, 0);
        for n in 0..=3 {
            let (jump, stop, again) = if n == 0 {
                (17, Taken, Fallthrough)
            } else {
                (20, Fallthrough, Taken)
            };
            let h = build.step(predecessor, jump, stop, 21, b, n);
            let miss = build.step(h, 27, Taken, 31, b, n);
            build.step(miss, 34, Jump, 36, b, n);
            let v = build.step(h + 1, 27, Fallthrough, 28, b, n);
            let hit = build.step(v, 28, Sequential, 31, b, n);
            build.step(hit, 34, Jump, 36, b, n);
            if n < 3 {
                predecessor = build.step(predecessor, jump, again, 18, b, n);
            }
        }
    }
    (build.forest, solver)
}

fn vector<'a>(state: &'a StateView, key: &str) -> &'a [Value] {
    let Value::Vector(xs) = state[key].as_ref() else {
        unreachable!()
    };
    xs
}

fn set(state: &mut StateView, key: &'static str, index: usize, value: Value) {
    let Value::Vector(xs) = Arc::make_mut(state.get_mut(key).unwrap()) else {
        unreachable!()
    };
    xs[index] = value;
}

fn output(
    ctx: &smt::Context,
    input: &InputRelation,
    state: &StateView,
    guard: Option<Expression>,
) -> OutputRelation {
    let mut solver = Solver::from_checkpoint(ctx, input.global.checkpoint.clone());
    if let Some(g) = guard {
        solver.assert(g);
    }
    OutputRelation::compose(
        0,
        &mut Definitions::default(),
        input,
        &smt::checkpoint(&mut solver),
        state.iter().map(|(&k, v)| (k, Arc::clone(v))),
        None,
        [],
        &[],
    )
    .unwrap()
}

struct Builder<'a> {
    ctx: &'a smt::Context,
    data: Data,
    forest: Forest,
}

impl Builder<'_> {
    fn root(&mut self) -> usize {
        let input = InputRelation::bind(self.forest.entry.clone().unwrap());
        self.forest.first_arrivals.insert(0);
        self.segment(input, None, 0, 0, 0)
    }

    fn step(&mut self, prev: usize, at: usize, arm: Arm, to: usize, b: usize, n: usize) -> usize {
        let input = InputRelation::bind(self.forest.instances[prev].output.global.clone());
        let mut state = input.global.state.clone();
        let r = |i: usize| expr(&vector(&state, "xdp_regs")[i]);
        let test = match at {
            3 => Some(Exp::Bvult(r(7).into(), bits64(16, 64).into())),
            9 => Some(eq(r(8), bits64(0, 64))),
            17 => Some(Exp::Bvuge(r(9).into(), r(7).into())),
            20 => Some(Exp::Bvult(r(9).into(), r(7).into())),
            27 => Some(eq(r(0), bits64(0, 64))),
            _ => None,
        };
        let guard = test.map(|test| {
            if arm == Arm::Taken {
                test
            } else {
                Exp::Not(test.into())
            }
        });
        state.insert("xdp_pc", Arc::new(bv(pc(to), 64)));
        let output = Arc::new(output(self.ctx, &input, &state, guard));
        let next = InputRelation::bind(output.global.clone());
        let incoming = Incoming {
            predecessor: prev,
            edge: Edge {
                source: pc(at),
                arm,
                target: Some(pc(to)),
            },
            input,
            output,
        };
        self.segment(next, Some(incoming), to, b, n)
    }

    fn segment(
        &mut self,
        input: Arc<InputRelation>,
        incoming: Option<Incoming>,
        slot: usize,
        b: usize,
        n: usize,
    ) -> usize {
        let f = &mut self.forest;
        let id = f.instances.len();
        let arrival = f.arrivals.len();
        let predecessor = incoming.as_ref().map(|p| p.predecessor);
        let migrations = incoming.as_ref().map(|i| {
            Arc::new(MigrationStep {
                previous: f.instances[i.predecessor].migrations.clone(),
                edge: i.edge,
                relation: None,
                factor: None,
                input: i.input.clone(),
                output: i.output.clone(),
            })
        });
        let prior = predecessor.map(|p| f.instances[p].arrival);
        if let Some(a) = prior {
            f.arrivals[a].successors.insert(arrival);
        }
        f.arrivals.push(Arrival {
            source: pc(slot),
            predecessor: prior,
            successors: BTreeSet::new(),
            cases: vec![ArrivalCase {
                input: input.clone(),
                predecessor,
                migrations: migrations.clone(),
                results: vec![],
            }],
        });
        let mut s = Segment {
            ctx: self.ctx,
            data: &self.data,
            input: &input,
            state: input.global.state.clone(),
            id,
            accesses: vec![],
            observations: vec![],
        };
        let next = s.populate(slot, b, n);
        let shared = s.observations.len();
        let mut lookup = None;
        if slot == 21 {
            let request = s.observations[1].reference;
            let key = &s.observations[2];
            let read = key.helper_read.clone().unwrap();
            f.helper_keys.insert(
                request,
                vec![HelperKeyProjection {
                    map_id: bv(1, 64),
                    read: read.clone(),
                    relation: key.relation.clone(),
                }],
            );
            lookup = Some(read);
        }
        for result in 0..=usize::from(slot == 21) {
            let current = f.instances.len();
            let mut guard = None;
            if let Some(read) = &lookup {
                let hit = result == 1;
                let args = &input.global.original;
                let found = and(
                    eq(expr(&args["map_key_0"]), expr(&read.value)),
                    eq(expr(&args["map_present_0"]), bits64(1, 1)),
                );
                guard = Some(if hit { found } else { Exp::Not(found.into()) });
                s.observations.truncate(shared);
                s.id = current;
                s.state.insert("xdp_pc", Arc::new(bv(pc(26), 64)));
                s.state
                    .insert("xdp_last_map_key", Arc::new(read.value.clone()));
                s.state
                    .insert("xdp_last_map_hit", Arc::new(Value::Bool(hit)));
                let ptr = bv(if hit { 0x9000 } else { 0 }, 64);
                s.state.insert("xdp_last_map_ptr", Arc::new(ptr.clone()));
                set(&mut s.state, "xdp_regs", 0, ptr);
                s.emit(
                    26,
                    2,
                    "map_lookup",
                    [
                        ("map_id", bv(1, 64)),
                        ("key", read.value.clone()),
                        ("hit", bv(hit as u64, 8)),
                    ],
                    None,
                    None,
                    Some(read.clone()),
                    guard.clone(),
                );
            }
            s.state.insert("xdp_pc", Arc::new(bv(pc(next), 64)));
            let output = output(self.ctx, &input, &s.state, guard);
            f.arrivals[arrival].cases[0].results.push(current);
            if let Some(p) = predecessor {
                f.instances[p].successors.push(current);
            }
            f.instances.push(Instance {
                arrival,
                arrival_case: 0,
                source: pc(slot),
                input: input.clone(),
                output,
                predecessor: incoming.as_ref().map(super::super::clone_inlet),
                migrations: migrations.clone(),
                accesses: s.accesses.clone(),
                factors: vec![],
                observations: s.observations.clone(),
                successors: vec![],
                terminated: slot == 36,
                fault: None,
            });
        }
        id
    }
}

struct Segment<'a> {
    ctx: &'a smt::Context,
    data: &'a Data,
    input: &'a InputRelation,
    state: StateView,
    id: usize,
    accesses: Vec<BoundAccess>,
    observations: Vec<Arc<Occurrence>>,
}

impl Segment<'_> {
    fn populate(&mut self, slot: usize, b: usize, n: usize) -> usize {
        let d = self.data;
        let input = self.input;
        let args = &input.global.original;
        let packet = |i: usize| args[&format!("packet_{i}")].clone();
        match slot {
            0 => {
                self.memory(0, 0, bv(0x10000, 32));
                self.reg(6, bv(0x10000, 64));
                self.memory(1, 4, d.end.clone());
                self.reg(7, args["packet_length"].clone());
                3
            }
            4 => {
                self.memory(4, 0, packet(0));
                self.memory(5, 1, packet(1));
                self.reg(7, d.n.clone());
                self.reg(8, d.b.clone());
                self.memory(8, 4, bv(0x33, 8));
                9
            }
            10 => {
                self.reg(9, bv(0x10002, 64));
                12
            }
            13 => {
                self.reg(9, bv(0x3fff, 64));
                15
            }
            15 => {
                self.memory(15, if b == 1 { 2 } else { -1 }, bv(7, 8));
                self.reg(9, bv(0, 64));
                17
            }
            18 => {
                self.memory(18, 3, bv(n as u64, 8));
                self.reg(9, bv(n as u64 + 1, 64));
                20
            }
            21 => {
                self.reg(8, bv(0x10000 + b as u64, 64));
                self.memory(22, 8 + b as i64, packet(8 + b));
                self.reg(8, d.z[b].clone());
                self.reg(2, bv(0x10000, 64));
                self.reg(1, bv(0x8000, 64));
                let pointer = |object, origin| {
                    Register::Pointer(Pointer {
                        object,
                        origin: Arc::new(origin),
                        constant: 0,
                        terms: vec![],
                        packet_end: false,
                    })
                };
                let unused = Register::Scalar(None);
                let site = HelperSnapshot {
                    id: 1,
                    arg_width: 64,
                    arguments: std::array::from_fn(|i| {
                        vector(&self.state, "xdp_regs")[i + 1].clone()
                    }),
                    frame_base: 0x3e00,
                    frame_top: 0x4000,
                    frame_bytes: vector(&self.state, "xdp_stack").to_vec(),
                    frame_initialized: None,
                    register_bindings: Some([
                        Register::Map(1),
                        pointer(
                            ObjectId::Packet,
                            PointerOrigin::ContextField {
                                instruction: 0,
                                offset: 0,
                            },
                        ),
                        unused.clone(),
                        unused.clone(),
                        unused,
                        pointer(ObjectId::Stack, PointerOrigin::EntryRegister(10)),
                    ]),
                };
                self.emit(
                    26,
                    0,
                    "helper_call",
                    [("helper_id", bv(1, 64))],
                    None,
                    Some(site),
                    None,
                    None,
                );
                self.memory(26, 0, d.key[b][n].clone());
                27
            }
            28 => {
                self.memory(28, 0, args["map_value_0"].clone());
                self.memory(30, 0, d.next.clone());
                31
            }
            31 => {
                self.reg(0, d.action[b].clone());
                34
            }
            35 => {
                self.reg(0, bv(2, 64));
                36
            }
            36 => {
                let action = vector(&self.state, "xdp_regs")[0].clone();
                self.emit(
                    36,
                    0,
                    "finish",
                    [("action", action)],
                    None,
                    None,
                    None,
                    None,
                );
                36
            }
            _ => unreachable!(),
        }
    }

    fn reg(&mut self, index: usize, val: Value) {
        set(&mut self.state, "xdp_regs", index, val);
    }

    fn memory(&mut self, at: usize, offset: i64, value: Value) {
        use Direction::*;
        use ObjectId::*;
        let (object, base_register, displacement, width, direction, kind) = match at {
            0 | 1 => (Context, 1, offset as i16, 4, Read, "context_read"),
            4 | 5 => (Packet, 6, offset as i16, 1, Read, "packet_read"),
            8 | 18 => (Packet, 6, offset as i16, 1, Write, "packet_write"),
            15 if offset < 0 => (Stack, 9, 0, 1, Write, ""),
            15 => (Packet, 9, 0, 1, Write, "packet_write"),
            22 => (Packet, 8, 8, 1, Read, "packet_read"),
            26 => (Packet, 2, 0, 4, LookupKey, "packet_read"),
            28 => (MapValue(1), 0, 0, 4, Read, "map_read"),
            30 => (MapValue(1), 0, 0, 4, Write, "map_write"),
            _ => unreachable!(),
        };
        let base = vector(&self.state, "xdp_regs")[base_register].clone();
        let (origin, key) = match object {
            Packet => (
                PointerOrigin::ContextField {
                    instruction: 0,
                    offset: 0,
                },
                (at == 26).then(|| value.clone()),
            ),
            Context => (PointerOrigin::EntryRegister(1), None),
            Stack => (PointerOrigin::EntryRegister(10), None),
            MapValue(_) => {
                let k = self.state["xdp_last_map_key"].as_ref().clone();
                (
                    PointerOrigin::Lookup {
                        instruction: pc(26),
                        key: k.clone(),
                        result: base.clone(),
                    },
                    Some(k),
                )
            }
            _ => unreachable!(),
        };
        let access = BoundAccess {
            instruction: pc(at),
            file_offset: self.data.base + pc(at),
            rule: AccessRule {
                base_register,
                displacement,
                width,
                direction,
            },
            object,
            origin: Arc::new(origin),
            constant_offset: if at == 22 { 8 } else { offset as i128 },
            variable_offset: if at == 22 {
                vec![OffsetTerm {
                    instruction: pc(21),
                    register: 8,
                    subtract: false,
                    operand: self.data.b.clone(),
                }]
            } else {
                vec![]
            },
            base,
            offset: bv(offset as u64, 64),
            data: Some(value.clone()),
            key,
        };
        let interval = access.memory_key().unwrap();
        self.accesses.push(access);
        if object == Stack {
            set(&mut self.state, "xdp_stack", 511, value);
            set(&mut self.state, "xdp_stack_initialized", 511, bv(1, 1));
            return;
        }
        if direction == Write && object == Packet {
            set(
                &mut self.state,
                "xdp_packet",
                offset as usize,
                value.clone(),
            );
        }
        let read = (at == 26).then(|| HelperRead {
            key: interval.clone(),
            value: value.clone(),
        });
        let common = [
            ("offset", interval.start.clone()),
            ("width", bv(width as u64, 8)),
            ("value", value),
        ];
        if let LogicalObject::MapValue { business_key, .. } = &interval.object {
            let [a, b, c] = common;
            self.emit(
                at,
                0,
                kind,
                [
                    a,
                    b,
                    c,
                    ("map_id", bv(1, 64)),
                    ("key", business_key.clone()),
                ],
                Some(interval),
                None,
                None,
                None,
            );
        } else {
            self.emit(
                at,
                usize::from(at == 26),
                kind,
                common,
                Some(interval),
                None,
                read,
                None,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit<const N: usize>(
        &mut self,
        at: usize,
        ordinal: usize,
        kind: &'static str,
        fields: [(&str, Value); N],
        key: Option<MemoryKey>,
        helper: Option<HelperSnapshot>,
        helper_read: Option<HelperRead>,
        guard: Option<Expression>,
    ) {
        self.state.insert("xdp_pc", Arc::new(bv(pc(at), 64)));
        let relation = output(self.ctx, self.input, &self.state, guard);
        self.observations.push(Arc::new(Occurrence {
            reference: ObservationRef {
                instance: self.id,
                event: self.observations.len(),
            },
            pc: pc(at),
            ordinal,
            key,
            helper,
            helper_read,
            relation,
            event: NativeObservation {
                kind,
                file_offset: self.data.base + pc(at),
                fields: fields.into_iter().map(|(k, v)| (k.into(), v)).collect(),
            },
        }));
    }
}
