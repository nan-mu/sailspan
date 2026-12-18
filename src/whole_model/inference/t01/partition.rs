use super::*;
use crate::whole_model::{MapKind, ebpf::LogicalObject};
use object::{Object, ObjectSection};

fn instruction(i: &SailInstruction) -> (u64, u64, u64, u64) {
    (i.pc, i.file_offset, i.word, i.extra)
}

fn site(c: &Candidate) -> (u64, Option<ebpf::AccessRule>, bool, bool) {
    (c.pc, c.access, c.helper, c.finish)
}

// Edge order is immaterial. Keep multiplicity and the full direction,
// including the jump instruction itself, when checking the reverse index.
pub(super) fn check_parts(graph: &SourceGraph, image: &Image) {
    let (sources, migrations) = hand_parts(image);
    assert_eq!(graph.sources.len(), sources.len());
    assert_eq!(graph.migrations.len(), migrations.len());
    for (start, want) in sources {
        let got = &graph.sources[&start];
        assert_eq!(got.entry, start);
        assert_eq!(
            got.interface.entities.iter().collect::<BTreeSet<_>>(),
            want.interface.entities.iter().collect::<BTreeSet<_>>()
        );
        assert!(
            got.ir
                .iter()
                .map(instruction)
                .eq(want.ir.iter().map(instruction)),
            "source at {start}"
        );
        assert!(
            got.candidates
                .iter()
                .map(site)
                .eq(want.candidates.iter().map(site)),
            "sites at {start}"
        );
        assert_eq!(got.exits, want.exits);
    }
    for (at, want) in migrations {
        let got = &graph.migrations[&at];
        assert_eq!(
            instruction(&got.instruction),
            instruction(&want.instruction),
            "jump at {at}"
        );
        assert_eq!(got.edges.len(), want.edges.len());
        assert!(
            want.edges.iter().all(|e| got.edges.contains(e)),
            "jump directions at {at}"
        );
    }
}

// At a source the object tag is a formal operand. In particular both bindings
// of the single store at C must exist, before any arrival selects one.
fn actions(source: &SourceRelation, start: u64, markers: &Markers) {
    let candidates = source.observation_candidates().collect::<Vec<_>>();
    let mut previous = None;
    for action in &candidates {
        let position = (action.choice.pc, action.observation.ordinal);
        assert!(
            previous.is_none_or(|p| p <= position),
            "#66 source {start} action {position:?} after {previous:?}"
        );
        previous = Some(position);
        assert!(
            !matches!(&action.observation.key, Some(k) if k.object == LogicalObject::Stack),
            "#66 private stack observation at {position:?}"
        );
    }
    for step in &source.factors {
        let at = step.instruction.pc;
        let slot = at / 8;
        let relation = step.relation.as_ref().expect("#66 unresolved instruction");
        let (tags, kinds): (&[u64], &[&str]) = match slot {
            0 | 1 => (&[2], &["context_read"]),
            4 | 5 | 22 => (&[1], &["packet_read"]),
            8 | 18 => (&[1], &["packet_write"]),
            15 => (&[1, 3], &["packet_write"]),
            26 => (&[1], &["helper_call", "packet_read", "map_lookup"]),
            28 => (&[5], &["map_read"]),
            30 => (&[5], &["map_write"]),
            36 => (&[0], &["finish"]),
            _ => (&[0], &[]),
        };
        for &case in tags {
            let expected = if case == 3 { &[][..] } else { kinds };
            let mut outcomes = Vec::new();
            for (exit, native) in relation.cases[&case].exits.iter().enumerate() {
                if native.fault.is_some() || native.disposition != Some(u8::from(slot == 36)) {
                    continue;
                }
                let choice = FactorChoice { pc: at, case, exit };
                let path = candidates
                    .iter()
                    .filter(|action| action.choices.contains(&choice))
                    .collect::<Vec<_>>();
                let events = path.iter().map(|a| a.observation.kind).collect::<Vec<_>>();
                assert_eq!(events, expected, "#66 slot {slot} {choice:?}");
                assert_eq!(
                    native.candidates.len(),
                    expected.len(),
                    "#66 slot {slot} {choice:?}"
                );
                if case == 3 {
                    // A private write still updates the stack backing.
                    let memory = native.memory.as_ref().expect("#66 slot 15 stack store");
                    assert_eq!(
                        (&memory.key.object, memory.key.width),
                        (&LogicalObject::Stack, 1)
                    );
                }
                for (ordinal, (action, own)) in path.iter().zip(&native.candidates).enumerate() {
                    let c = action.observation;
                    assert_eq!(
                        c.marker,
                        markers.get(expected[ordinal]).copied(),
                        "#66 slot {slot} marker {ordinal}"
                    );
                    assert_eq!(
                        c.hit.is_some(),
                        expected[ordinal] == "map_lookup",
                        "#66 slot {slot} premature or missing outcome"
                    );
                    assert_eq!(
                        (c.ordinal, own.ordinal, own.kind),
                        (ordinal, ordinal, expected[ordinal]),
                        "#66 slot {slot} {choice:?}"
                    );
                    assert_eq!(
                        (&c.key, c.hit, &c.payload),
                        (&own.key, own.hit, &own.payload),
                        "#66 slot {slot} {choice:?} shared action {ordinal}"
                    );
                    let interval = c.key.as_ref().map(|k| (&k.object, k.width));
                    match expected[ordinal] {
                        "context_read" => assert_eq!(
                            interval,
                            Some((&LogicalObject::Context, 4)),
                            "#66 slot {slot} context"
                        ),
                        "packet_read" | "packet_write" => {
                            let width = if slot == 26 { 4 } else { 1 };
                            assert_eq!(
                                interval,
                                Some((&LogicalObject::Packet, width)),
                                "#66 slot {slot} packet"
                            );
                        }
                        "map_read" | "map_write" => assert!(
                            matches!(interval, Some((LogicalObject::MapValue { id: 1, .. }, 4))),
                            "#66 slot {slot} expected M, width 4, got {interval:?}"
                        ),
                        _ => assert_eq!(interval, None, "#66 slot {slot} action {ordinal}"),
                    }
                    // The referenced prefix must already bind its payload
                    // and address. No required number of intermediate names.
                    let mut bound = action
                        .native
                        .reads
                        .values()
                        .copied()
                        .collect::<std::collections::HashSet<_>>();
                    for def in action.native.origin.inherited().chain(action.definitions()) {
                        use isla_lib::smt::smtlib::Def;
                        if let Def::DefineConst(id, _) | Def::DeclareConst(id, _) = def {
                            bound.insert(*id);
                        }
                    }
                    for value in std::iter::once(&c.payload).chain(c.key.iter().map(|k| &k.start)) {
                        assert!(
                            value
                                .symbolic_variables()
                                .iter()
                                .all(|id| bound.contains(id)),
                            "#66 slot {slot} {choice:?} unbound action {ordinal}"
                        );
                    }
                }
                if slot == 26 {
                    outcomes.push(path[2].observation.hit);
                } else {
                    outcomes.push(None);
                }
            }
            assert!(
                !outcomes.is_empty(),
                "#66 slot {slot} lacks successful case {case}"
            );
            if slot == 26 {
                // There is a request per distinct preceding native prefix.
                // Check both results and exact sharing *within* each one.
                let mut per_parent = BTreeMap::new();
                for (i, arm) in relation.cases[&case].exits.iter().enumerate() {
                    if arm.fault.is_some() || arm.disposition != Some(0) {
                        continue;
                    }
                    let p = arm.origin.parent.map(|p| (p.pc, p.case, p.exit));
                    per_parent.entry(p).or_insert_with(Vec::new).push((
                        FactorChoice {
                            pc: at,
                            case,
                            exit: i,
                        },
                        arm.candidates[2].hit,
                    ));
                }
                for owned in per_parent.values() {
                    let mut outcomes = owned.iter().map(|(_, hit)| *hit).collect::<Vec<_>>();
                    outcomes.sort();
                    assert_eq!(outcomes, [Some(false), Some(true)], "#66 slot 26 lookup");
                    // A single request and key read precede the hit/miss fork.
                    for ordinal in [0, 1] {
                        let prefixes = candidates.iter().filter(|a| {
                            a.choice.pc == at
                                && a.choice.case == case
                                && a.observation.ordinal == ordinal
                                && owned.iter().all(|(c, _)| a.choices.contains(c))
                        });
                        assert_eq!(prefixes.count(), 1, "#66 slot 26 shared prefix {ordinal}");
                    }
                }
            }
        }
    }
}

// The migration reads the state *after* these factors. R7 survives C and
// W unchanged, whereas R9 is newly defined even when its bits happen
// to equal its entry value. Check both cases of C and both lookup outcomes.
fn branch_sources(program: &LocalProgram) {
    // (entry, jump, object tags in order, lookup result, GPR -> last writer)
    type Row = (
        usize,
        usize,
        &'static [u64],
        Option<bool>,
        &'static [(usize, Option<usize>)],
    );
    let rows: &[Row] = &[
        (0, 3, &[2, 2, 0], None, &[(7, Some(2))]),
        (4, 9, &[1, 1, 0, 0, 1], None, &[(8, Some(7))]),
        (15, 17, &[1, 0], None, &[(7, None), (9, Some(16))]),
        (15, 17, &[3, 0], None, &[(7, None), (9, Some(16))]),
        (18, 20, &[1, 0], None, &[(7, None), (9, Some(19))]),
        (21, 27, &[0, 1, 0, 0, 1], Some(false), &[(0, Some(26))]),
        (21, 27, &[0, 1, 0, 0, 1], Some(true), &[(0, Some(26))]),
    ];
    for &(entry, jump, tags, hit, expected) in rows {
        let source = &program.sources[&pc(entry)];
        let mut parent = None;
        let choices = source
            .factors
            .iter()
            .zip(tags)
            .map(|(step, &case)| {
                let at = step.instruction.pc;
                let exits = &step.relation.as_ref().unwrap().cases[&case].exits;
                let exit = exits
                    .iter()
                    .position(|e| {
                        e.origin.parent == parent
                            && e.fault.is_none()
                            && e.disposition == Some(0)
                            && (at != pc(26) || e.candidates.last().unwrap().hit == hit)
                    })
                    .unwrap_or_else(|| panic!("#66 missing case {case} at {at}, hit {hit:?}"));
                let choice = FactorChoice { pc: at, case, exit };
                parent = Some(choice);
                choice
            })
            .collect::<Vec<_>>();
        let projection = source.project(&choices).expect("#66 source projection");
        let branch = &program.migrations[&pc(jump)];
        let case = &branch.relation.as_ref().unwrap().cases[&0];
        for exit in case
            .exits
            .iter()
            .filter(|e| e.fault.is_none() && e.disposition == Some(0))
        {
            let mut reads = exit
                .reads
                .keys()
                .filter_map(|s| {
                    assert!(s.index.is_none() || case.entity(*s) == Some("xdp_regs"));
                    Some((
                        s.index?,
                        projection.o.get(s).map(|writer| (writer.pc / 8) as usize),
                    ))
                })
                .collect::<Vec<_>>();
            reads.sort();
            assert_eq!(
                reads, expected,
                "#66 jump {jump} taken {:?}, cases {tags:?} hit {hit:?}",
                exit.taken
            );
        }
        // A consumes the two just-loaded bytes. W's store and add independently
        // read the old counter, and the branch sees only the add's result.
        for factor in &projection.p {
            let (reg, want) = match factor.choice.pc / 8 {
                6 => (7, ReachingDefinition::Write(choices[0])),
                7 => (8, ReachingDefinition::Write(choices[1])),
                18 | 19 => (9, ReachingDefinition::Entry),
                _ => continue,
            };
            let step = source
                .factors
                .iter()
                .find(|s| s.instruction.pc == factor.choice.pc)
                .unwrap();
            let case = &step.relation.as_ref().unwrap().cases[&factor.choice.case];
            assert_eq!(
                factor
                    .bindings
                    .iter()
                    .find_map(|(s, &origin)| (s.index == Some(reg)
                        && case.entity(*s) == Some("xdp_regs"))
                    .then_some(origin)),
                Some(want),
                "#66 {:?} r{reg}",
                factor.choice
            );
        }
    }
}

#[test]
fn stage1_partition_and_native_actions() {
    let bytes = elf();
    let file = object::File::parse(bytes.as_slice()).unwrap();
    let (offset, size) = file.section_by_name("xdp").unwrap().file_range().unwrap();
    assert_eq!(size, pc(37), "#66 object size");
    let (image, binding, limits) = loaded();
    let map = limits.map.unwrap();
    assert!(matches!(map.kind, MapKind::Hash), "#66 map M {map:?}");
    assert_eq!(
        (map.id, map.entries, map.value_bytes),
        (1, 1, 4),
        "#66 map M"
    );
    let bound = binding.map.unwrap();
    assert_eq!(
        (bound.symbol.as_deref(), bound.handle),
        (Some("M"), 0x8000),
        "#66 map relocation"
    );
    assert_eq!(image.instructions.len(), 36, "#66 LDDW is one instruction");
    assert_eq!(image.instructions[&0].file_offset, offset, "#66 ELF origin");
    let (expected_sources, expected_migrations) = hand_parts(&image);
    let actual = linked();
    let (program, markers) = compiled();
    assert_eq!(actual.entry, pc(0), "#66 entry");
    check_parts(&actual, &image);
    assert_eq!((program.sources.len(), program.migrations.len()), (11, 7));
    for (&start, want) in &expected_sources {
        let compiled = &program.sources[&start];
        let ir = want.ir.iter().map(instruction).collect::<Vec<_>>();
        let sites = want.candidates.iter().map(site).collect::<Vec<_>>();
        assert_eq!(
            compiled
                .factors
                .iter()
                .map(|s| instruction(&s.instruction))
                .collect::<Vec<_>>(),
            ir,
            "#66 compiled source {start}"
        );
        assert_eq!(
            compiled.candidates.iter().map(site).collect::<Vec<_>>(),
            sites,
            "#66 compiled sites at {start}"
        );
        assert_eq!(compiled.exits, want.exits, "#66 compiled exits at {start}");
        actions(compiled, start, &markers);
    }
    for (&at, want) in &expected_migrations {
        assert_eq!(
            instruction(&program.migrations[&at].instruction),
            instruction(&want.instruction),
            "#66 compiled jump at {at}"
        );
    }
    // The same factors must produce the hand-derived values and guards.
    // In W this distinguishes the store's old i from the jump's new i.
    super::native::check_stage1_actions(&program);
    branch_sources(&program);
}
