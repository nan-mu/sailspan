//! Independent step records from the fixture instructions and ABI. No
//! expected guard, event, field, direction or stop comes from inference.
use super::{assemble, returns, rv, xdp};
use sailspan::whole_model::{
    Limits,
    inference::{self, Arm, Edge, Inference, ObservationKey, analyze_xdp},
    tree_verification::{
        InputContract, ObservationIndex,
        extraction::{Step, check},
    },
};
use std::{collections::BTreeMap, sync::Arc};

fn input(length: u64, byte: u64) -> BTreeMap<String, u64> {
    let mut values = BTreeMap::from([("packet_length".into(), length), ("packet_0".into(), byte)]);
    values.extend((8..16).map(|i| (format!("ctx_{i}"), 0)));
    values
}

fn observe(pc: u64, kind: &'static str, fields: &[(&str, u64)]) -> Step {
    Step::Observe {
        site: ObservationKey {
            pc,
            ordinal: 0,
            kind,
        },
        fields: fields.iter().map(|&(k, v)| (k.into(), v)).collect(),
    }
}

fn access(pc: u64, kind: &'static str, width: u64, value: u64) -> Step {
    observe(
        pc,
        kind,
        &[("offset", 0), ("width", width), ("value", value)],
    )
}

fn finish(pc: u64) -> Step {
    observe(pc, "finish", &[("action", 2)])
}

pub(super) fn check_repeated_stores(index: &mut Inference, pc: u64, stride: u64, packet: u64) {
    let contract = InputContract::fixed_length(1);
    // Even the first write leaves memory unchanged on this input.
    let values = input(1, 7);
    let steps = [
        access(pc, "context_read", 4, packet),
        access(pc + stride, "packet_read", 1, 7),
        access(pc + 3 * stride, "packet_write", 1, 7),
        access(pc + 4 * stride, "packet_write", 1, 7),
        finish(pc + 6 * stride),
    ];
    check(index, &contract, &values, &steps).unwrap();
    // Mutate the canonical slots and rebuild every tree. The resulting
    // directory agrees perfectly with its producer, even after a deletion.
    for offset in [1, 4] {
        let r = index
            .references()
            .find(|&r| index.occurrence(r).unwrap().pc == pc + offset * stride)
            .unwrap();
        let events = &mut index.forest.instances[r.instance].observations;
        let saved = events.clone();
        events.remove(r.event);
        for (slot, event) in events.iter_mut().enumerate().skip(r.event) {
            Arc::make_mut(event).reference.event = slot;
        }
        index.trees = index.forest.input_trees();
        index.validate().unwrap();
        let err = check(index, &contract, &values, &steps).unwrap_err();
        assert!(err.contains("expected ObservationKey"), "{err}");
        index.forest.instances[r.instance].observations = saved;
        index.trees = index.forest.input_trees();
    }
    // A recorder with only one store must also reject a second occurrence.
    let single = [&steps[..3], &steps[4..]].concat();
    assert!(check(index, &contract, &values, &single).is_err());
    let mut wrong = steps;
    wrong[1] = access(pc + stride, "packet_read", 1, 6);
    assert!(
        check(index, &contract, &values, &wrong)
            .unwrap_err()
            .contains("field value")
    );
}

#[test]
fn a_revisited_store_keeps_both_occurrences_at_one_static_role() {
    let machine = assemble(
        "lw t0, 0(a0)
         li a0, 2
         li a3, 2
     again:
         sb a0, 0(t0)
         addi a3, a3, -1
         bnez a3, again
         ret",
    );
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let binding = returns::leaf(&rv(), &limits, &machine, &[24]);
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let mut index = inference::infer(&machine, None, &binding, &limits, &pins).unwrap();
    let contract = InputContract::fixed_length(1);
    let values = input(1, 2);
    let store = access(0x800c, "packet_write", 1, 2);
    let steps = [
        access(0x8000, "context_read", 4, binding.packet_base),
        store.clone(),
        Step::Direction(Edge {
            source: 0x8014,
            arm: Arm::Taken,
            target: Some(0x800c),
        }),
        store,
        Step::Direction(Edge {
            source: 0x8014,
            arm: Arm::Fallthrough,
            target: Some(0x8018),
        }),
        finish(0x8018),
    ];
    check(&index, &contract, &values, &steps).unwrap();
    let second = index
        .forest
        .instances
        .iter_mut()
        .find(|node| {
            node.migrations
                .as_ref()
                .is_some_and(|m| m.edge.arm == Arm::Taken)
        })
        .unwrap();
    assert_eq!(second.observations.len(), 1);
    second.observations.clear();
    index.trees = index.forest.input_trees();
    index.validate().unwrap();
    assert!(check(&index, &contract, &values, &steps).is_err());
}

#[test]
fn same_target_and_payload_cannot_swap_incoming_arms() {
    let code = xdp("r1 = *(u32 *)(r1 + 0)
        r2 = *(u8 *)(r1 + 0)
        if r2 == 0 goto join
    join:
        r0 = 2
        exit");
    let limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 1)]);
    let mut index = analyze_xdp(&code, &limits, Some(&pins)).unwrap();
    let contract = InputContract::fixed_length(1);
    let record = |byte| {
        [
            access(0, "context_read", 4, 0x10000),
            access(8, "packet_read", 1, byte),
            Step::Direction(Edge {
                source: 16,
                arm: if byte == 0 {
                    Arm::Taken
                } else {
                    Arm::Fallthrough
                },
                target: Some(24),
            }),
            finish(32),
        ]
    };
    for byte in [0, 1] {
        check(&index, &contract, &input(1, byte), &record(byte)).unwrap();
    }
    // The load precedes the fork. Borrowing the taken return's guard
    // would erase this occurrence from the fallthrough input alone.
    let read = index
        .references()
        .find(|&r| index.occurrence(r).unwrap().pc == 8)
        .unwrap();
    let later = index
        .forest
        .instances
        .iter()
        .find(|n| {
            n.migrations
                .as_ref()
                .is_some_and(|m| m.edge.arm == Arm::Taken)
        })
        .unwrap()
        .observations[0]
        .relation
        .clone();
    let slot = &mut index.forest.instances[read.instance].observations[read.event];
    let saved = slot.clone();
    Arc::make_mut(slot).relation = later;
    index.validate().unwrap();
    check(&index, &contract, &input(1, 0), &record(0)).unwrap();
    let err = check(&index, &contract, &input(1, 1), &record(1)).unwrap_err();
    assert!(err.contains("disconnected"), "{err}");
    index.forest.instances[read.instance].observations[read.event] = saved;

    // Exchange two real paths, including both arrival and predecessor
    // records. The guards and return fields are otherwise untouched.
    let f = &mut index.forest;
    let paths = f
        .instances
        .iter()
        .enumerate()
        .filter(|(_, n)| n.terminated)
        .map(|(i, n)| (i, n.migrations.clone().unwrap()))
        .collect::<Vec<_>>();
    let [(i, a), (j, b)] = paths.as_slice() else {
        panic!("expected both arms")
    };
    for (&id, path) in [(i, b), (j, a)] {
        let node = &mut f.instances[id];
        node.migrations = Some(path.clone());
        node.predecessor.as_mut().unwrap().edge = path.edge;
        f.arrivals[node.arrival].cases[node.arrival_case].migrations = Some(path.clone());
    }
    index.trees = f.input_trees();
    index.validate().unwrap();
    for byte in [0, 1] {
        let err = check(&index, &contract, &input(1, byte), &record(byte)).unwrap_err();
        assert!(err.contains("directions"), "{err}");
    }
}

#[test]
fn losing_an_active_fault_or_pending_guard_leaves_a_hole() {
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 2,
        ..Limits::default()
    };
    let machine = assemble("lw a1, 0(a0)\nlbu t0, 0(a1)\nli a0, 2\nret");
    let binding = returns::leaf(&rv(), &limits, &machine, &[12]);
    let mut index = inference::infer(&machine, None, &binding, &limits, &BTreeMap::new()).unwrap();
    let contract = InputContract::from_limits(&limits);
    let fault = [
        access(0x8000, "context_read", 4, 0x1000),
        Step::Fault {
            location: 4,
            kind: "runtime_packet_bounds",
            fields: BTreeMap::from([("offset".into(), 0), ("width".into(), 1)]),
        },
    ];
    let pending = [
        access(0x8000, "context_read", 4, 0x1000),
        access(0x8004, "packet_read", 1, 23),
        Step::Pending {
            location: 8,
            edge: None,
        },
    ];
    let short = input(0, 23);
    let long = input(1, 23);
    check(&index, &contract, &short, &fault).unwrap();
    check(&index, &contract, &long, &pending).unwrap();
    assert!(check(&index, &contract, &long, &pending[..2]).is_err());
    assert!(check(&index, &contract, &short, &fault[..1]).is_err());

    // Keep the structural stop directories intact, but silently lose the
    // feasible cut by giving it the sibling's disjoint condition.
    let id = index.faults[0];
    let saved = index.forest.instances[id].output.clone();
    index.forest.instances[id].output = index.forest.pending[0].condition.clone();
    index.validate().unwrap();
    let err = check(&index, &contract, &short, &fault).unwrap_err();
    assert!(err.contains("missing outcome"), "{err}");
    index.forest.instances[id].output = saved.clone();
    index.forest.pending[0].condition = saved;
    index.validate().unwrap();
    let err = check(&index, &contract, &long, &pending).unwrap_err();
    assert!(err.contains("missing outcome"), "{err}");
}
