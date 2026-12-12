use super::*;
use crate::whole_model::{
    InitialMode, ebpf,
    inference::{
        load,
        t01::common::{WORDS, elf, pc},
    },
    with_initial,
};
use std::{collections::BTreeSet, sync::Arc};

type Keys = BTreeSet<(u64, u64)>;

fn xdp_offset(bytes: &[u8]) -> u64 {
    use object::{Object, ObjectSection};
    let file = object::File::parse(bytes).unwrap();
    file.section_by_name("xdp").unwrap().file_range().unwrap().0
}

fn compare(machine: &[u8], limits: Limits) -> (CapturedExecution, Keys) {
    let (binding, limits, image) = load(machine, &limits).unwrap();
    let graph = SourceGraph::build(&image);
    let run = |lazy: bool| {
        with_initial(
            ebpf::IR,
            &image,
            &binding,
            &limits,
            None,
            InitialMode::VectorBranches,
            |shared, inputs, isa, register, state| {
                let mut cache = lazy.then(|| RelationCache::new(&state.frame));
                let forest = from_entry(
                    cache.as_mut(),
                    &graph,
                    &image,
                    &binding,
                    &limits,
                    None,
                    shared,
                    inputs,
                    isa,
                    register,
                    state,
                )?;
                assert_eq!(forest.program.sources.len(), graph.sources.len());
                assert_eq!(forest.program.migrations.len(), graph.migrations.len());
                for step in forest
                    .program
                    .sources
                    .values()
                    .flat_map(|s| &s.factors)
                    .chain(forest.program.migrations.values())
                {
                    assert_eq!(step.relation.is_none(), lazy, "PC {}", step.instruction.pc);
                }
                let keys = if let Some(cache) = cache {
                    for step in forest
                        .instances
                        .iter()
                        .filter_map(|node| node.migrations.as_deref())
                    {
                        if let Some(choice) = step.factor {
                            assert!(Arc::ptr_eq(
                                step.relation.as_ref().unwrap(),
                                cache.get(&choice).unwrap()
                            ));
                        }
                    }
                    cache.compiled_cases().collect()
                } else {
                    Keys::new()
                };
                let packet = PacketRegisters::new(shared, &limits, inputs, None)?;
                let (capture, accesses) = render(shared, inputs, Some(&packet), &forest)?;
                Ok((capture, accesses, keys))
            },
        )
        .unwrap()
        .0
    };
    let (full, original, _) = run(false);
    let (lazy, actual, keys) = run(true);
    // Compare the entire guarded SMT export including pending prefixes,
    // ordered observations, helper arguments and composition counts.
    assert!(
        serde_json::to_vec(&full.execution).unwrap()
            == serde_json::to_vec(&lazy.execution).unwrap(),
        "path or pending export changed under on-demand compilation"
    );
    assert_eq!(full.completed.len(), lazy.completed.len());
    for (a, b) in full.completed.iter().zip(&lazy.completed) {
        assert_eq!(a.regions, b.regions);
        let a = a.packet_exit.as_ref().unwrap();
        let b = b.packet_exit.as_ref().unwrap();
        assert_eq!(a.length, b.length);
        assert_eq!(a.capacity, b.capacity);
        assert_eq!(a.changed_bytes, b.changed_bytes);
        assert_eq!(a.context, b.context);
        assert_eq!(a.map, b.map);
    }
    assert_eq!(original, actual, "path-local accesses and pointer origins");
    (lazy, keys)
}

#[test]
fn cache_keeps_both_objects_and_replays_loop_and_lookup_histories() {
    let (capture, keys) = compare(
        &elf(),
        Limits {
            packet_capacity: 32,
            ..Limits::default()
        },
    );
    assert!(capture.execution.obligations.is_empty());
    assert_eq!(capture.execution.paths.len(), 17);
    assert!(
        capture
            .completed
            .iter()
            .any(|p| p.regions.iter().filter(|&&at| at == pc(18)).count() == 3)
    );
    assert_eq!(keys.len(), 37); // 36 instructions, two possible objects at slot 15.
    assert!(keys.contains(&(pc(15), 1)) && keys.contains(&(pc(15), 3)));
    assert!(capture.execution.composition.machine_steps > keys.len());
}

#[test]
fn capture_stops_compiling_at_the_reachable_budget_cut() {
    let bytes = elf();
    let (capture, keys) = compare(
        &bytes,
        Limits {
            packet_capacity: 32,
            max_steps: 9,
            ..Limits::default()
        },
    );
    assert_eq!(capture.execution.paths.len(), 1);
    let [pending] = capture.execution.obligations.as_slice() else {
        panic!("expected only the long branch to stop")
    };
    assert!(pending.detail.contains("step budget exhausted"));
    assert!(pending.relation.is_some());
    assert_eq!(pending.pc, Some(xdp_offset(&bytes) + pc(9)));
    assert_eq!(
        keys.iter().map(|&(at, _)| at).collect::<Vec<_>>(),
        (0..=8).chain([35, 36]).map(pc).collect::<Vec<_>>()
    );
}

#[test]
fn fault_ends_a_straight_line_before_its_suffix_is_compiled() {
    let mut bytes = elf();
    let start = xdp_offset(&bytes);
    // Substitute T01's first packet read for its length guard.
    let at = (start + pc(3)) as usize;
    bytes[at..at + 8].copy_from_slice(&WORDS[4].to_le_bytes());
    let (capture, keys) = compare(
        &bytes,
        Limits {
            packet_capacity: 0,
            ..Limits::default()
        },
    );
    assert!(capture.execution.obligations.is_empty());
    let [path] = capture.execution.paths.as_slice() else {
        panic!("expected one fault")
    };
    let last = path.observations.last().unwrap();
    assert_eq!(
        (last.kind.as_str(), last.pc),
        ("runtime_packet_bounds", start + pc(3))
    );
    assert_eq!(
        keys,
        Keys::from([(pc(0), 2), (pc(1), 2), (pc(2), 0), (pc(3), 1)])
    );
}

#[test]
fn exhausted_expansion_budget_keeps_the_entry_obligation() {
    let bytes = elf();
    let (capture, keys) = compare(
        &bytes,
        Limits {
            max_paths: 0,
            ..Limits::default()
        },
    );
    assert!(keys.is_empty());
    assert_eq!(capture.execution.composition.machine_steps, 0);
    assert!(capture.execution.paths.is_empty());
    let [pending] = capture.execution.obligations.as_slice() else {
        panic!("expected the entry to remain pending")
    };
    assert_eq!(pending.pc, Some(xdp_offset(&bytes)));
    assert_eq!(pending.detail, "path exploration budget exhausted");
    assert!(pending.relation.is_some());
}
