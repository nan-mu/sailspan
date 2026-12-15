use isla_lib::{
    primop_util::smt_value,
    smt::{SmtResult, smtlib::bits64},
    source_loc::SourceLoc,
};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope,
    elf::R_BPF_64_64,
    write::{Object, Relocation, Symbol, SymbolSection},
};
use sailspan::whole_model::{
    Limits,
    ebpf::{LogicalObject, ObjectId, PointerOrigin, Register},
    inference::{Arm, ByteSource, Expression as E, Forest, ReadHistory, analyze_xdp},
};
use std::collections::BTreeMap;

fn lookup_elf(buffer: i16, pointer: i16) -> Vec<u8> {
    // Two paths reach the same call. A partial store at the join and a full
    // overwrite after the call distinguish the key from both segment endpoints.
    let mut code = [
        0x0008_1071,           // r0 = ctx[8]
        0x1122_3344_fffc_0a62, // *(u32 *)(r10 - 4) = 0x11223344
        0x0001_0015,           // if r0 == 0 skip the next store
        0x5566_7788_fffc_0a62, // *(u32 *)(r10 - 4) = 0x55667788
        0x00aa_fffd_0a72,      // *(u8 *)(r10 - 3) = 0xaa
        0x1118,                // r1 = map (two slots)
        0,
        0xa2bf,                // r2 = r10
        0xffff_fffc_0000_0207, // r2 -= 4
        0x0001_0000_0085,      // map_lookup_elem
        0xdead_beef_fffc_0a62, // overwrite the key
        0x0002_0000_00b7,      // r0 = XDP_PASS
        0x95,
    ]
    .map(u64::to_le_bytes);
    // Relocate the same stores and vary the pointer independently.
    for (index, offset) in [(1, buffer), (3, buffer), (4, buffer + 1), (10, buffer)] {
        code[index][2..4].copy_from_slice(&offset.to_le_bytes());
    }
    code[8][4..].copy_from_slice(&i32::from(pointer).to_le_bytes());
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    elf.append_section_data(text, code.as_flattened(), 8);
    let maps = elf.add_section(vec![], b"maps".to_vec(), SectionKind::Data);
    let hash = [1, 4, 4, 1, 0].map(u32::to_le_bytes);
    elf.append_section_data(maps, hash.as_flattened(), 4);
    let map = elf.add_symbol(Symbol {
        name: b"M".to_vec(),
        value: 0,
        size: 20,
        kind: SymbolKind::Data,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(maps),
        flags: SymbolFlags::None,
    });
    elf.add_relocation(
        text,
        Relocation {
            offset: 5 * 8,
            symbol: map,
            addend: 0,
            flags: RelocationFlags::Elf {
                r_type: R_BPF_64_64,
            },
        },
    )
    .unwrap();
    elf.write().unwrap()
}

#[test]
fn helper_key_projections_follow_the_shared_request() {
    let limits = Limits {
        packet_capacity: 0,
        ..Limits::default()
    };
    let expr = |v: &_| smt_value(v, SourceLoc::unknown()).unwrap();
    for buffer in [-4i16, -512] {
        let f = analyze_xdp(&lookup_elf(buffer, buffer), &limits, None)
            .unwrap()
            .forest;
        check_success(&f, buffer);
    }

    // The address may denote a partially uninitialized key or cross R10.
    // Both requests happened. Neither reached the read or membership test.
    for pointer in [-5i16, -3] {
        let f = analyze_xdp(&lookup_elf(-4, pointer), &limits, None)
            .unwrap()
            .forest;
        let calls = f.query("helper_call").expect("confirmed observation");
        assert_eq!(calls.leaves.len(), 2);
        assert!(f.query("map_lookup").is_none());
        assert!(f.query("finish").is_none());
        for call in calls.references() {
            let node = &f.instances[call.instance];
            let story = f
                .demand_history(call)
                .expect("the request has its own prefix");
            let last = story.last().unwrap();
            let root = f
                .program
                .observations()
                .find(|root| root.site.kind == "helper_call")
                .unwrap();
            let key = &root.direct[&last.choice].key_read;
            assert!(
                matches!(
                    key,
                    sailspan::whole_model::inference::KeyRead::StoppedBeforeRead { .. }
                ),
                "{key:?}"
            );
            assert!(f.helper_key_projections(call).unwrap().is_empty());
            assert!(f.read_history(call).unwrap().is_empty());
            assert!(node.accesses.iter().all(|a| a.instruction != 9 * 8));
            assert!(node.successors.is_empty());
            if pointer == -5 {
                let fault = node.fault.as_ref().unwrap();
                assert_eq!(fault.kind, "runtime_uninitialized_stack");
                assert_eq!(expr(&fault.fields["offset"]), bits64(pointer as u64, 64));
                assert_eq!(expr(&fault.fields["width"]), bits64(4, 8));
                assert!(node.terminated && f.pending.is_empty());
            } else {
                assert!(node.fault.is_none() && !node.terminated);
                assert!(f.pending.iter().any(|p| p.instance == Some(call.instance)
                    && p.detail.contains("invalid XDP stack frame or range")));
            }
        }
    }
}

fn check_success(f: &Forest, buffer: i16) {
    let expr = |v: &_| smt_value(v, SourceLoc::unknown()).unwrap();
    assert!(f.pending.is_empty());
    let requests = f.query("helper_call").expect("confirmed observation");
    assert_eq!(requests.leaves.len(), 2);
    let lookups = f.query("map_lookup").expect("confirmed observation");
    assert_eq!(lookups.leaves.len(), 2);
    let mut keys = Vec::new();
    for leaf in lookups.leaves {
        let cases = leaf.cases;
        let [a, b] = cases[..] else {
            panic!("expected a hit and a miss")
        };
        assert_ne!(
            f.observation(a).unwrap().fields["hit"],
            f.observation(b).unwrap().fields["hit"]
        );
        // Resolve the shared request from the result's own events. Neither
        // its offset in the result nor which case owns it is significant.
        let [first, second] = [a, b].map(|lookup| {
            assert!(f.helper_key_projections(lookup).unwrap().is_empty());
            let mut requests = f.instances[lookup.instance]
                .observations
                .iter()
                .enumerate()
                .filter(|(_, o)| o.event.kind == "helper_call")
                .map(|(i, _)| lookup.instance_ref().observation(i));
            let request = requests.next().expect("missing request");
            assert!(requests.next().is_none());
            request
        });
        let call = f.occurrence(first).unwrap();
        assert_eq!(call.reference, f.occurrence(second).unwrap().reference);
        assert!(requests.matching_cases(call.reference).is_some());
        let request = &call.relation.global;
        assert!(matches!(
            request.register_binding(1),
            Some(Register::Map(1))
        ));
        let Some(Register::Pointer(pointer)) = request.register_binding(2) else {
            panic!("expected stack pointer")
        };
        assert_eq!(pointer.object, ObjectId::Stack);
        assert_eq!(pointer.constant, i128::from(buffer));
        assert!(matches!(
            pointer.origin.as_ref(),
            PointerOrigin::EntryRegister(10)
        ));
        assert!(call.helper_key.is_none());
        let projections = f.helper_key_projections(call.reference).unwrap();
        let [projection] = projections else {
            panic!("expected one key read")
        };
        let g = &projection.relation.global;
        let (map, key) = projection.logical_arguments();
        assert_eq!(expr(map), bits64(1, 64));
        assert_eq!(projection.read.key.object, LogicalObject::Stack);
        assert_eq!(projection.read.key.width, 4);
        assert_eq!(expr(&projection.read.key.start), bits64(buffer as u64, 64));
        let zero = E::Eq(expr(&g.original["ctx_8"]).into(), bits64(0, 8).into());
        let (expected, writer, wrong_path) = match f.migration_history(first).unwrap()[0].edge.arm {
            Arm::Taken => (0x1122_aa44, 1, E::Not(zero.into())),
            Arm::Fallthrough => (0x5566_aa88, 3, zero),
            arm => panic!("unexpected direction {arm:?}"),
        };
        keys.push(expected);
        assert_eq!(expr(key), bits64(expected, 32));
        assert_eq!(g.check(&wrong_path).unwrap(), SmtResult::Unsat);

        // The read precedes the membership decision, so both outcomes must
        // remain possible in this exact checkpoint.
        let present = E::Eq(
            expr(&g.original["map_present_0"]).into(),
            bits64(1, 1).into(),
        );
        let matches = E::Eq(
            expr(&g.original["map_key_0"]).into(),
            bits64(expected, 32).into(),
        );
        let hit = E::And(present.into(), matches.into());
        let miss = E::Not(hit.clone().into());
        assert_eq!(request.check(&hit).unwrap(), SmtResult::Sat);
        assert_eq!(request.check(&miss).unwrap(), SmtResult::Sat);
        for slot in [first, second] {
            let [alias] = f.helper_key_projections(slot).unwrap() else {
                panic!("missing key projection for {slot:?}")
            };
            assert_eq!(alias.logical_arguments(), (map, key));
            assert_eq!(alias.read.key, projection.read.key);
            let prefix = &alias.relation.global;
            assert_eq!(prefix.check(&wrong_path).unwrap(), SmtResult::Unsat);
            assert_eq!(prefix.check(&hit).unwrap(), SmtResult::Sat);
            assert_eq!(prefix.check(&miss).unwrap(), SmtResult::Sat);
        }
        for slot in [first, second, a, b] {
            let reads = f.read_history(slot).unwrap();
            let [read] = reads.as_slice() else {
                panic!("expected a single key read")
            };
            assert_eq!(read.key, projection.read.key);
            assert_eq!(read.value, key);
            check_last_writers(read, writer);
            assert_eq!(read.prefix.check(&wrong_path).unwrap(), SmtResult::Unsat);
            assert_eq!(read.prefix.check(&hit).unwrap(), SmtResult::Sat);
            assert_eq!(read.prefix.check(&miss).unwrap(), SmtResult::Sat);
        }
        for result in [a, b] {
            let lookup = f.occurrence(result).unwrap();
            assert!(
                f.instances[result.instance]
                    .observations
                    .iter()
                    .all(|o| !o.event.kind.ends_with("_read"))
            );
            let found = expr(&lookup.event.fields["hit"]) == bits64(1, 8);
            assert_eq!(lookup.event.fields["key"], *key);
            assert_eq!(lookup.event.fields["map_id"], *map);
            let output = &lookup.relation.global;
            assert_eq!(
                output.check(if found { &hit } else { &miss }).unwrap(),
                SmtResult::Sat
            );
            assert_eq!(
                output.check(if found { &miss } else { &hit }).unwrap(),
                SmtResult::Unsat
            );
        }
    }
    keys.sort_unstable();
    assert_eq!(keys, [0x1122_aa44, 0x5566_aa88]);
    let mut invalid = requests.leaves[0].cases[0];
    invalid.instance = f.instances.len();
    assert!(f.helper_key_projections(invalid).is_none());
}

fn check_last_writers(read: &ReadHistory<'_>, writer: u64) {
    for i in 0..4 {
        let source = read
            .byte_sources(i)
            .unwrap()
            .into_iter()
            .find(|source| match source {
                ByteSource::Entry => true,
                ByteSource::Write { matches, .. } => {
                    read.prefix.check(matches).unwrap() != SmtResult::Unsat
                }
            });
        let Some(ByteSource::Write {
            access,
            byte,
            matches,
            ..
        }) = source
        else {
            panic!("missing writer for byte {i}")
        };
        let (slot, lane) = if i == 1 { (4, 0) } else { (writer, i) };
        assert_eq!((access.instruction, byte), (slot * 8, lane));
        assert_eq!(
            read.prefix.check(&E::Not(matches.into())).unwrap(),
            SmtResult::Unsat
        );
    }
}

#[test]
fn a_fork_inside_a_source_keeps_the_key_and_both_membership_results() {
    // The context branch accounts for two paths. Each path reaches a
    // lookup whose outcomes would extend the frontier beyond that limit.
    let limits = Limits {
        packet_capacity: 0,
        max_paths: 2,
        ..Limits::default()
    };
    let program = analyze_xdp(&lookup_elf(-4, -4), &limits, None).unwrap();
    let forest = &program.forest;
    assert!(forest.query("finish").is_none());
    let calls = forest.query("helper_call").expect("confirmed observation");
    assert_eq!(calls.references().count(), 2);
    let mut keys = Vec::new();
    for call in calls.references() {
        let [read] = forest.helper_key_projections(call).unwrap() else {
            panic!("missing pre-membership key");
        };
        keys.push(smt_value(read.logical_arguments().1, SourceLoc::unknown()).unwrap());
    }
    for expected in [0x1122_aa44, 0x5566_aa88] {
        assert!(keys.contains(&bits64(expected, 32)));
    }
    let lookups = forest.query("map_lookup").expect("confirmed observation");
    assert_eq!(lookups.leaves.len(), 2);
    for leaf in &lookups.leaves {
        let [a, b] = leaf.cases[..] else {
            panic!("missing lookup outcome")
        };
        assert_ne!(
            forest.observation(a).unwrap().fields["hit"],
            forest.observation(b).unwrap().fields["hit"]
        );
        for lookup in [a, b] {
            let stop = forest
                .pending
                .iter()
                .find(|p| p.instance == Some(lookup.instance))
                .unwrap();
            assert!(stop.detail.contains("path") && stop.detail.contains("budget"));
            assert_eq!(
                stop.condition.global.check(&E::Bool(true)).unwrap(),
                SmtResult::Sat
            );
            assert!(forest.instances[lookup.instance].successors.is_empty());
        }
    }
}

#[test]
fn key_dependencies_use_the_read_cut_without_requiring_later_membership() {
    let g = analyze_xdp(
        &lookup_elf(-4, -4),
        &Limits {
            packet_capacity: 0,
            ..Default::default()
        },
        None,
    )
    .unwrap();
    let request = g
        .forest
        .query("helper_call")
        .expect("confirmed observation");
    let result = g.forest.query("map_lookup").expect("confirmed observation");
    assert_eq!(request.leaves.len(), 2);
    let mut requests = BTreeMap::new();
    for reference in request.references() {
        let steps = g.forest.demand_history(reference).unwrap();
        let last = steps.last().unwrap();
        let candidate = last.cutoff.unwrap();
        assert_eq!(
            (last.choice.pc, candidate.ordinal, candidate.kind),
            (72, 0, "helper_call")
        );
        let mut whole = false;
        let mut part = false;
        for step in &steps {
            match step.choice.pc / 8 {
                1 | 3 if step.selected.written != 0 => {
                    assert_eq!(step.selected.written, 0xffff00ff);
                    whole = true;
                }
                4 => {
                    assert_eq!(step.selected.written, 0xff);
                    part = true;
                }
                10.. => panic!("included a write after the request"),
                _ => (),
            }
        }
        assert!(whole && part);
        requests.insert(last.arrival, last.definitions().len());
    }
    for reference in result.references() {
        let steps = g.forest.demand_history(reference).unwrap();
        let last = steps.last().unwrap();
        assert_eq!(last.cutoff.unwrap().ordinal, 2);
        assert!(requests[&last.arrival] < last.definitions().len());
        assert_eq!(last.selected.read, 0xffff_ffff);
    }
}

#[test]
fn request_key_and_membership_are_distinct_native_points() {
    let r = analyze_xdp(
        &lookup_elf(-4, -4),
        &Limits {
            packet_capacity: 0,
            ..Default::default()
        },
        None,
    )
    .unwrap();
    let program = &r.forest.program;
    let mut roots = program.observations().filter(|x| x.site.pc == 72);
    let request = roots.next().unwrap();
    let lookup = roots.next().unwrap();
    assert!(roots.next().is_none());
    assert_eq!(
        (request.site.ordinal, request.site.kind),
        (0, "helper_call")
    );
    assert_eq!((lookup.site.ordinal, lookup.site.kind), (2, "map_lookup"));
    let mut alternatives = 0;
    for a in &program.sites[&lookup.site] {
        let (e, result) = program.site_prefix(a).unwrap();
        let call = &request.direct[&a.choice];
        assert_eq!(call.at.read, 0);
        assert!(call.at.inputs.value.bytes.is_empty());
        assert!(
            call.at
                .inputs
                .address
                .slots
                .keys()
                .any(|s| s.index == Some(2))
        );
        assert!(
            call.at
                .inputs
                .value
                .slots
                .keys()
                .any(|s| s.index == Some(1))
        );
        assert!(
            call.at
                .inputs
                .value
                .slots
                .keys()
                .all(|s| !matches!(s.index, Some(3..=5)))
        );
        use sailspan::whole_model::inference::KeyRead;
        let KeyRead::Read(key) = &call.key_read else {
            panic!("missing successful dereference")
        };
        let KeyRead::Read(result_key) = &lookup.direct[&a.choice].key_read else {
            panic!("missing lookup key")
        };
        let data = key.storage(e).unwrap();
        assert_eq!(data.before, data.version);
        assert!(key.free.contains(&data.before));
        assert!(!call.at.free.contains(&data.before));
        assert!(call.at.prefix_definitions <= key.prefix_definitions);
        assert!(key.prefix_definitions < result.prefix_definitions);
        assert_eq!(key.read, 0xffff_ffff);
        assert_eq!(key.inputs.value.bytes.len(), 4);
        assert_eq!(result_key.request, key.request);
        alternatives += 1;
    }
    assert!(alternatives > 0);
}
