//! #64. Run the unpinned object once, then use public queries only.
use api::whole_model::{
    Limits, MapContract, MapKind,
    ebpf::LogicalObject,
    inference::*,
    tree_verification::{InputContract, Verdict, verify},
};
use isla_lib::{executor::TaskId, smt::SmtResult};
use object::{Object, ObjectSection};
use sailspan as api;
use std::collections::{BTreeMap, BTreeSet};
mod common;
use common::{elf, pc};
#[path = "common/oracle.rs"]
mod oracle;
use Expression as E;
use oracle::*;

fn hit(o: &Occurrence) -> bool {
    let value = expr(&o.event.fields["hit"]);
    if value == u(0, 8) || value == u(1, 8) {
        return value == u(1, 8);
    }
    for hit in [false, true] {
        let bit = u(u64::from(hit), 8);
        if o.relation.global.check(&neg(eq(value.clone(), bit))) == Ok(SmtResult::Unsat) {
            return hit;
        }
    }
    panic!("#64 invalid or undecided lookup outcome {value:?}")
}

fn read_sources(f: &Forest, o: &Occurrence, path: &[usize]) {
    // The helper's key does not exist in the earlier call-request scope.
    // Compare byte origins under the checkpoint that actually read them.
    let mut facts = Vec::new();
    let reads = f
        .read_history(o.reference)
        .expect("#64 missing read history");
    let [read] = reads.as_slice() else {
        panic!("#64 {path:?} expected one physical read")
    };
    same_global(read.entry, f.entry.as_deref().unwrap(), "#64 read entry");
    if o.pc == pc(26) {
        assert_eq!(
            (&read.key.object, read.key.width),
            (&LogicalObject::Packet, 4)
        );
        facts.push(eq(expr(&read.key.start), u(0, 64)));
        facts.push(eq(expr(read.value), key(read.prefix, path)));
        let member = membership(read.prefix, path);
        for outcome in [member.clone(), neg(member)] {
            assert_eq!(
                read.prefix.check(&outcome).unwrap(),
                SmtResult::Sat,
                "#64 {path:?} membership was decided before the key read"
            );
        }
    } else {
        assert_eq!(Some(&read.key), o.key.as_ref());
        facts.push(eq(expr(read.value), expr(&o.event.fields["value"])));
    }
    for byte in 0..read.key.width {
        let writer = match (o.pc / 8, byte) {
            (26, 2) if path.contains(&10) => Some(15),
            (26, 3) if rounds(path) > 0 => Some(18),
            _ => None,
        };
        let mut found = false;
        for source in read.byte_sources(byte).unwrap() {
            match source {
                ByteSource::Entry => {
                    assert_eq!(writer, None, "#64 {path:?} byte {byte}");
                    found = true;
                    break;
                }
                ByteSource::Write {
                    instance,
                    access,
                    byte: index,
                    matches,
                } => {
                    if Some(access.instruction) != writer.map(pc) {
                        facts.push(neg(matches));
                        continue;
                    }
                    let mut id = o.reference.instance;
                    while f.instances[id].source != pc(writer.unwrap()) {
                        id = f.instances[id].predecessor.as_ref().unwrap().predecessor;
                    }
                    assert_eq!(
                        (instance, index),
                        (id, 0),
                        "#64 {path:?} byte {byte} last writer"
                    );
                    facts.push(matches);
                    found = true;
                    break;
                }
            }
        }
        assert!(found, "#64 {path:?} byte {byte} missing source");
    }
    assert_eq!(
        read.prefix.check(&E::Bool(true)).unwrap(),
        SmtResult::Sat,
        "#64 {path:?} unreachable read"
    );
    assert_eq!(
        read.prefix.check(&neg(all(facts))).unwrap(),
        SmtResult::Unsat,
        "#64 {path:?} pc {} incorrect byte sources",
        o.pc
    );
}

fn check_event(f: &Forest, o: &Occurrence, path: &[usize], outcome: Option<bool>, site: Site) {
    let (slot, ordinal, kind) = site;
    let g = &o.relation.global;
    let label = format!("#64 {path:?} {outcome:?} slot {slot}.{ordinal} {kind}");
    let expected = condition(g, path, outcome);
    assert_eq!(
        g.check(&expected).unwrap(),
        SmtResult::Sat,
        "{label} unreachable"
    );
    let constraints = g.constraints().cloned().collect::<Vec<_>>();
    assert!(!constraints.is_empty(), "{label} missing constraints");
    let mut facts = vec![expected, all(constraints)];
    let mut fields = BTreeMap::new();
    let z = 8 + usize::from(path.contains(&10));
    match kind {
        "helper_call" => {
            fields.insert("helper_id", u(1, 64));
            let isla_lib::ir::Val::Vector(registers) = g.state["xdp_regs"].as_ref() else {
                panic!("{label} missing request registers")
            };
            facts.push(eq(expr(&registers[1]), u(0x8000, 64)));
            facts.push(eq(expr(&registers[2]), u(0x10000, 64)));
            let [arguments] = f.helper_key_projections(o.reference).unwrap() else {
                panic!("{label} expected one key")
            };
            let (map, k) = arguments.logical_arguments();
            assert_eq!(
                arguments
                    .relation
                    .global
                    .check(&neg(all([
                        eq(expr(map), u(1, 64)),
                        eq(expr(k), key(&arguments.relation.global, path))
                    ])))
                    .unwrap(),
                SmtResult::Unsat,
                "{label} logical arguments"
            );
            read_sources(f, o, path);
        }
        "map_lookup" => {
            fields.insert("key", key(g, path));
            fields.insert("map_id", u(1, 64));
            fields.insert("hit", u(outcome.unwrap() as u64, 8));
            read_sources(f, o, path);
        }
        "finish" => {
            fields.insert("action", result(g, path));
        }
        _ => {
            let (offset, width, value) = match slot {
                0 => (0, 4, u(0x10000, 32)),
                1 => (
                    4,
                    4,
                    E::Extract(
                        31,
                        0,
                        plus(u(0x10000, 64), input(g, "packet_length")).into(),
                    ),
                ),
                4 | 5 => (slot - 4, 1, x(g, slot - 4)),
                8 => (4, 1, u(0x33, 8)),
                15 => (2, 1, u(7, 8)),
                18 => (3, 1, u(rounds(path) as u64 - 1, 8)),
                22 => (z, 1, x(g, z)),
                26 => (0, 4, key(g, path)),
                28 => (0, 4, input(g, "map_value_0")),
                30 => (0, 4, plus(input(g, "map_value_0"), u(1, 32))),
                _ => panic!("{label} unexpected access"),
            };
            let interval = o.key.as_ref().unwrap();
            assert_eq!(interval.width, width, "{label}");
            match (slot, &interval.object) {
                (0 | 1, LogicalObject::Context)
                | (4 | 5 | 8 | 15 | 18 | 22 | 26, LogicalObject::Packet) => (),
                (
                    28 | 30,
                    LogicalObject::MapValue {
                        id: 1,
                        business_key,
                    },
                ) => {
                    facts.push(eq(expr(business_key), key(g, path)));
                    fields.insert("map_id", u(1, 64));
                    fields.insert("key", key(g, path));
                }
                _ => panic!("{label} unexpected object {:?}", interval.object),
            }
            facts.push(eq(expr(&interval.start), u(offset as u64, 64)));
            fields.insert("offset", u(offset as u64, 64));
            fields.insert("width", u(width.into(), 8));
            fields.insert("value", value);
            if kind.ends_with("_read") {
                read_sources(f, o, path);
            }
        }
    }
    assert_eq!(
        o.event
            .fields
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        fields.keys().copied().collect::<Vec<_>>(),
        "{label}"
    );
    for (name, want) in fields {
        facts.push(eq(expr(&o.event.fields[name]), want));
    }
    if g.check(&neg(all(facts.clone()))).unwrap() != SmtResult::Unsat {
        for fact in facts {
            assert_eq!(
                g.check(&neg(fact.clone())).unwrap(),
                SmtResult::Unsat,
                "{label} expected {fact:?}, actual {:?}",
                o.event.fields
            );
        }
        panic!("{label} unknown joint effect");
    }
}

// Two outcomes at H can share the same call or read. A copied occurrence
// must still carry the evidence from that exact point in the instruction.
fn same_occurrence(
    input: &InputRelation,
    own: &Occurrence,
    canonical: &Occurrence,
    offset: u64,
    label: &str,
) {
    assert_eq!(own.event.file_offset, offset, "{label} owner file offset");
    assert_eq!(
        canonical.event.file_offset, offset,
        "{label} canonical file offset"
    );
    let g = &own.relation.global;
    assert!(
        own.event.fields.keys().eq(canonical.event.fields.keys()),
        "{label} event fields"
    );
    for (name, value) in &own.event.fields {
        same_value(g, value, &canonical.event.fields[name], label);
        for id in value.symbolic_variables() {
            assert!(
                input.i.contains(&id) || own.relation.o.contains(&id),
                "{label} missing event output {name}"
            );
        }
    }
    assert_eq!(own.key, canonical.key, "{label} memory key");
    let (a, b) = (&own.relation.global, &canonical.relation.global);
    if own.event.kind == "helper_call" {
        assert!(
            own.helper_key.is_none() && canonical.helper_key.is_none(),
            "{label} premature key"
        );
        same_scope(a, b, label);
        for i in [1, 2] {
            same_register(a.register_binding(i), b.register_binding(i), label);
        }
    } else if let Some(key) = &own.helper_key {
        let other = canonical
            .helper_key
            .as_ref()
            .expect("missing canonical key read");
        same_scope(a, b, label);
        same_scope(&key.relation.global, &other.relation.global, label);
        assert_eq!(key.read.key, other.read.key, "{label} key buffer");
        assert_eq!(
            key.logical_arguments(),
            other.logical_arguments(),
            "{label} lookup arguments"
        );
    } else {
        assert!(
            canonical.helper_key.is_none(),
            "{label} unexpected key read"
        );
        same_global(a, b, label);
    }
    check_output(input, &own.relation, label);
    let output = &own.relation;
    let facts = output
        .p
        .iter()
        .map(|(&id, e)| eq(E::Var(id), e.clone()))
        .chain(output.guards.iter().cloned());
    assert_eq!(
        g.check(&neg(all(facts))),
        Ok(SmtResult::Unsat),
        "{label} local effects"
    );
}

#[test]
fn t01_end_to_end() {
    let bytes = elf();
    let obj = object::File::parse(bytes.as_slice()).unwrap();
    let start = obj.section_by_name("xdp").unwrap().file_range().unwrap().0;
    let inference = analyze_xdp(
        &bytes,
        &Limits {
            packet_capacity: 32,
            ..Limits::default()
        },
        None,
    )
    .unwrap();
    let f = &inference.forest;
    assert!(
        f.pending.is_empty(),
        "#64 pending {:?}",
        f.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
    );
    assert!(f.instances.iter().all(|node| node.fault.is_none()));
    let mut expected = BTreeMap::<_, BTreeSet<_>>::new();
    for path in exits() {
        for j in 1..=path.len() {
            for site in sites(&path[..j]) {
                expected
                    .entry(site.2)
                    .or_default()
                    .insert((path[..j].to_vec(), site));
            }
        }
    }
    let mut queried = BTreeSet::new();
    let mut complete = BTreeSet::new();
    let mut checked = BTreeSet::new();
    for (kind, count, results) in [
        ("context_read", 2, 2),
        ("packet_write", 8, 8),
        ("packet_read", 18, 18),
        ("helper_call", 8, 8),
        ("map_lookup", 8, 16),
        ("map_read", 8, 8),
        ("map_write", 8, 8),
        ("finish", 17, 17),
    ] {
        let tree = f.query(kind).expect("confirmed observation");
        assert!(tree.pending.is_empty());
        let mut wanted = expected.remove(kind).unwrap();
        assert_eq!(tree.leaves.len(), count, "{kind}");
        let mut total = 0;
        for group in &tree.leaves {
            let leaf = group.cases[0];
            assert_eq!(group.history, f.instances[leaf.instance].arrival);
            let matches = tree.matching_cases(leaf).unwrap();
            assert!(matches.contains(&leaf));
            let mut outcomes = BTreeSet::new();
            let mut identity = None;
            for &case in matches {
                assert!(queried.insert(case), "#64 repeated occurrence {case:?}");
                let o = f.occurrence(case).unwrap();
                assert_eq!(o.reference, case);
                assert_eq!(o.event.kind, kind);
                assert_eq!(o.event.file_offset, start + o.pc);
                let mut path = vec![0];
                let migrations = f.migration_history(case).unwrap();
                for step in &migrations {
                    let next = (step.edge.target.unwrap() / 8) as usize;
                    assert_eq!(step.edge, direction(*path.last().unwrap(), next));
                    path.push(next);
                }
                let site = ((o.pc / 8) as usize, o.ordinal, kind);
                assert_eq!(pc(site.0), o.pc);
                let id = (path.clone(), site);
                assert_eq!(identity.get_or_insert(id.clone()), &id);
                let history = f.history(case).unwrap();
                // Distinct instances may have identical values and static sites.
                // Link every history reference to this chain's own event,
                // including canonical shared request/key prefixes at H.
                let mut chain = vec![case.instance];
                while let Some(inlet) = &f.instances[*chain.last().unwrap()].predecessor {
                    assert!(chain.len() < path.len(), "#64 cyclic history {id:?}");
                    chain.push(inlet.predecessor);
                }
                chain.reverse();
                for (i, (step, pair)) in migrations.iter().zip(chain.windows(2)).enumerate() {
                    let label = format!(
                        "#64 {id:?} {case:?} step {} slot {}",
                        i + 1,
                        step.edge.source / 8
                    );
                    same_global(
                        &step.input.global,
                        &f.instances[pair[0]].output.global,
                        &format!("{label} predecessor"),
                    );
                    same_global(
                        &step.output.global,
                        &f.instances[pair[1]].input.global,
                        &format!("{label} successor"),
                    );
                }
                assert_eq!(
                    chain
                        .iter()
                        .map(|&i| f.instances[i].source)
                        .collect::<Vec<_>>(),
                    path.iter().copied().map(pc).collect::<Vec<_>>(),
                    "#64 {id:?} predecessor chain"
                );
                if kind == "finish" {
                    assert!(f.instances[case.instance].terminated);
                    complete.extend(chain.iter().copied());
                }
                let mut want_history = vec![];
                for j in 1..=path.len() {
                    for (index, s) in sites(&path[..j]).into_iter().enumerate() {
                        let owner = &f.instances[chain[j - 1]];
                        let own = &owner.observations[index];
                        assert_eq!(
                            f.instances[own.reference.instance].arrival, owner.arrival,
                            "#64 {id:?} crossed arrival"
                        );
                        let canonical = f.occurrence(own.reference).unwrap();
                        assert_eq!(own.reference.event, index, "#64 {id:?} event index");
                        assert_eq!(
                            canonical.reference, own.reference,
                            "#64 {id:?} event reference"
                        );
                        assert_eq!(
                            (own.pc, own.ordinal, own.event.kind),
                            (pc(s.0), s.1, s.2),
                            "#64 {id:?} owner site"
                        );
                        let label = format!(
                            "#64 {id:?} owner {} slot {}.{} {:?}",
                            chain[j - 1],
                            s.0,
                            s.1,
                            own.reference
                        );
                        if checked.insert((chain[j - 1], index)) {
                            same_occurrence(&owner.input, own, canonical, start + pc(s.0), &label);
                        }
                        assert_eq!(
                            history[want_history.len()],
                            own.reference,
                            "#64 {id:?} wrong occurrence version"
                        );
                        want_history.push((pc(path[j - 1]), pc(s.0), s.1, s.2));
                        if j == path.len() && s == site {
                            break;
                        }
                    }
                }
                assert_eq!(history.last(), Some(&case));
                assert_eq!(
                    history
                        .iter()
                        .map(|&r| {
                            let e = f.occurrence(r).unwrap();
                            (
                                f.instances[r.instance].source,
                                e.pc,
                                e.ordinal,
                                e.event.kind,
                            )
                        })
                        .collect::<Vec<_>>(),
                    want_history,
                    "#64 {id:?}"
                );
                let outcome = if kind == "map_lookup" {
                    Some(hit(o))
                } else if path.contains(&21) && path.last() != Some(&21) {
                    Some(path.contains(&28))
                } else {
                    None
                };
                for &r in &history {
                    let e = f.occurrence(r).unwrap();
                    if e.event.kind == "map_lookup" {
                        assert_eq!(Some(hit(e)), outcome, "#64 {id:?}");
                    }
                }
                check_event(f, o, &path, outcome, site);
                assert!(outcomes.insert(outcome));
                total += 1;
            }
            if kind == "map_lookup" {
                assert_eq!(outcomes, BTreeSet::from([Some(false), Some(true)]));
            } else {
                assert_eq!(matches.len(), 1);
            }
            assert!(
                wanted.remove(&identity.unwrap()),
                "#64 duplicate or extra {kind} {leaf:?}"
            );
        }
        assert!(wanted.is_empty(), "#64 missing {wanted:?}");
        assert_eq!(total, results);
        println!("T01 {kind} leaves={} cases={total}", tree.leaves.len());
    }
    assert!(expected.is_empty());
    assert_eq!(
        complete,
        (0..f.instances.len()).collect(),
        "#64 result outside all finish histories"
    );
    assert_eq!(
        queried,
        f.instances
            .iter()
            .flat_map(|n| n.observations.iter().map(|o| o.reference))
            .collect(),
        "#64 observations not accounted for by public queries"
    );

    // Reuse this unpinned inference, including the zero-to-three iterations
    // at slot 18 and the early exit. No new execution during comparison.
    let mut domain = InputContract::new(32);
    domain.map = Some(MapContract {
        id: 1,
        kind: MapKind::Hash,
        entries: 1,
        value_bytes: 4,
    });
    let (cases, paths) =
        api::whole_model::tree_verification::all_leaf_paths(&inference, &domain, 42).unwrap();
    assert_eq!((cases.len(), paths.len()), (85, 17));
    assert_eq!(
        inference
            .trees
            .values()
            .map(|t| t.leaves.len())
            .sum::<usize>(),
        77
    );
    let before = TaskId::fresh().as_usize();
    let start = std::time::Instant::now();
    let report = verify(&inference, &inference, &domain);
    println!("T01 comparison took {:?}", start.elapsed());
    assert_eq!(TaskId::fresh().as_usize(), before + 1);
    assert_eq!(
        report.verdict,
        Verdict::Equivalent,
        "{:?}",
        report.obligations
    );
    assert!(report.witnesses.is_empty());
    assert!(report.obligations.is_empty());
    for side in [&report.left, &report.right] {
        assert_eq!(side.counts.total, inference.trees.len());
        assert_eq!(side.counts.equivalent, 14);
        let writes = side.trees.iter().find(|r| r.site.pc == pc(18)).unwrap();
        assert_eq!(writes.cases, 6);
        assert_eq!(writes.counterpart, Some(writes.site));
    }
}

#[path = "common/qemu_leaves.rs"]
mod qemu_leaves;

#[test]
#[ignore = "requires an isolated QEMU/GDB guest, see tools/qemu/README.md"]
fn qemu_all_t01_leaves() {
    let bytes = elf();
    let (binding, map) = api::whole_model::ebpf::xdp_binding(&bytes).unwrap();
    let limits = Limits {
        packet_capacity: 32,
        ..Default::default()
    };
    let index = analyze_xdp(&bytes, &limits, None).unwrap();
    let mut domain = InputContract::new(32);
    domain.map = map;
    let object = object::File::parse(bytes.as_slice()).unwrap();
    let code = object.section_by_name("xdp").unwrap().data().unwrap();
    qemu_leaves::run("t01", "ebpf", code, &binding, &index, &domain);
}
