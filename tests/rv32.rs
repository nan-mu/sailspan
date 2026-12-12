//! Exercise actual little-endian machine bytes at the public RV32 entry.
use std::{collections::BTreeMap, io::Write, process::Command};

use sailspan::rv32::{
    self, Binding, Isa, Limits, MapBinding, MapContract, MapKind, Object, Outcome, Path,
};
use tempfile::NamedTempFile;

/// Require a witness for the history before checking the observation. A
/// contradictory guard or an ill-scoped SMT output must not pass vacuously.
fn entails(path: &Path, claim: &str) {
    let mut file = NamedTempFile::new().unwrap();
    writeln!(
        file,
        "{}\n(assert {})\n(check-sat)\n(assert (not {claim}))\n(check-sat)",
        path.relation.smtlib, path.relation.predicate
    )
    .unwrap();
    let result = Command::new("z3")
        .arg("-smt2")
        .arg(file.path())
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8(result.stdout).unwrap().trim(),
        "sat\nunsat"
    );
    assert!(result.status.success());
}

#[test]
fn native_rv32_histories() {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.parameter_registers.insert("value".into(), 11);
    let mut limits = Limits {
        packet_capacity: 1,
        ..Limits::default()
    };
    limits.parameters.insert("value".into(), 32);
    let pins = BTreeMap::new();

    // c.li a0,3 / mul a0,a0,a1 / beq a0,zero,+6 / c.addi a0,1 / c.jr ra.
    // Both full words start at addresses that are 2 modulo 4.
    let mixed = [
        0x0d, 0x45, 0x33, 0x05, 0xb5, 0x02, 0x63, 0x03, 0x05, 0x00, 0x05, 0x05, 0x82, 0x80,
    ];
    let trace = rv32::run(&mixed, None, &binding, &limits, &pins).unwrap();
    assert_eq!(
        trace
            .instructions
            .values()
            .map(|i| (i.file_offset, i.width))
            .collect::<Vec<_>>(),
        [(0, 2), (2, 4), (6, 4), (10, 2), (12, 2)]
    );
    assert_eq!(trace.paths.len(), 2);
    let mut lengths = Vec::new();
    for path in &trace.paths {
        let Outcome::Return { action } = &path.outcome else {
            panic!("{:?}", path.outcome)
        };
        let x = &path.relation.inputs["arg_value"];
        assert_eq!(path.relation.registers.len(), 33);
        assert_eq!(path.relation.registers["x0"], "#x00000000");
        let a0 = &path.relation.registers["x10"];
        let branch = &path.steps[2];
        assert_eq!(branch.pc, 0x8006);
        assert_eq!(branch.guards.len(), 1);
        assert_eq!(
            path.steps[1]
                .registers
                .iter()
                .map(|a| (a.index, a.write))
                .collect::<Vec<_>>(),
            [(10, false), (11, false), (10, true)]
        );
        assert_eq!(path.steps.last().unwrap().pc, 0x800c);
        let arm = if path.steps.len() == 4 {
            format!("(and (= {x} #x00000000) (= {a0} #x00000000))")
        } else {
            assert_eq!(path.steps[3].pc, 0x800a);
            format!(
                "(and (distinct {x} #x00000000) (= {a0} (bvadd (bvmul {x} #x00000003) #x00000001)))"
            )
        };
        entails(
            path,
            &format!(
                "(and {} {arm} (= {action} ((_ zero_extend 32) {a0})))",
                branch.guards[0]
            ),
        );
        lengths.push(path.steps.len());
    }
    lengths.sort_unstable();
    assert_eq!(lengths, [4, 5]);

    // c.lw a1,0(a0) obtains ctx.data. Increment its first byte, store
    // it, load it back into a0 and return. Length zero faults at the load.
    let update = [
        0x0c, 0x41, 0x03, 0xc6, 0x05, 0x00, 0x05, 0x06, 0x23, 0x80, 0xc5, 0x00, 0x03, 0xc5, 0x05,
        0x00, 0x82, 0x80,
    ];
    let trace = rv32::run(&update, None, &binding, &limits, &pins).unwrap();
    assert_eq!(trace.paths.len(), 2);
    let mut fault = false;
    let mut returned = false;
    for path in &trace.paths {
        let len = &path.relation.inputs["packet_length"];
        let ops = path
            .steps
            .iter()
            .filter_map(|step| step.access.as_ref())
            .collect::<Vec<_>>();
        assert_eq!(
            (ops[0].address.as_str(), ops[0].bytes),
            ("#x0000000000002000", 4)
        );
        assert_eq!(ops[0].object, Object::Context);
        assert_eq!(ops[1].object, Object::Packet);
        assert_eq!(ops[1].address, "#x0000000000001000");
        match &path.outcome {
            Outcome::Return { action } => {
                returned = true;
                let events = path
                    .steps
                    .iter()
                    .flat_map(|s| &s.observations)
                    .map(|o| o.kind.as_str())
                    .collect::<Vec<_>>();
                assert_eq!(
                    events,
                    [
                        "context_read",
                        "packet_read",
                        "packet_write",
                        "packet_read",
                        "finish"
                    ]
                );
                assert_eq!(
                    ops.iter()
                        .map(|op| (op.write, op.bytes, op.completed))
                        .collect::<Vec<_>>(),
                    [
                        (false, 4, true),
                        (false, 1, true),
                        (true, 1, true),
                        (false, 1, true)
                    ]
                );
                let byte = &path.relation.inputs["packet_0"];
                let written = &path.state.changed_bytes[&0];
                let claim = format!(
                    "(and (= {len} (_ bv1 64)) (= {written} (bvadd {byte} #x01)) (= {action} ((_ zero_extend 56) {written})) (= {} {action}) (= {} {action}))",
                    ops[2].value, ops[3].value
                );
                entails(path, &claim);
            }
            Outcome::Fault { reason } => {
                fault = true;
                assert_eq!(reason, "runtime_packet_bounds");
                assert_eq!(ops.len(), 2);
                assert!(!ops[1].completed);
                assert!(path.state.changed_bytes.is_empty());
                entails(path, &format!("(= {len} (_ bv0 64))"));
            }
            other => panic!("{other:?}"),
        }
    }
    assert!(fault && returned);

    // JAL x0,+2 re-fetches the upper halfword of the jump as a compressed
    // instruction. The only valid successor comes from the Sail PC.
    let jump = [0x6f, 0x00, 0x20, 0x00, 0x82, 0x80];
    let trace = rv32::run(&jump, None, &binding, &limits, &pins).unwrap();
    assert_eq!(trace.paths.len(), 1);
    assert_eq!(
        trace.paths[0]
            .steps
            .iter()
            .map(|s| s.pc)
            .collect::<Vec<_>>(),
        [0x8000, 0x8002, 0x8004]
    );
    assert!(matches!(trace.paths[0].outcome, Outcome::Return { .. }));

    // Never drop a branch to fit the budget, accept a partial fetch,
    // treat an invalid encoding as a return, or turn loop fuel into EXIT.
    for (bytes, max_paths, max_steps, offset, count, reason) in [
        (&mixed[..], 1, 8, 6, 2, "path budget"),
        (&[0x01, 0x00, 0x13, 0x00][..], 1, 8, 2, 1, "truncated"),
        (&[0, 0][..], 1, 8, 0, 0, "Sail exit"),
        (&[0x01, 0xa0][..], 1, 3, 0, 3, "instruction budget"),
        (&[0x11, 0xa0][..], 1, 8, 4, 1, "outside executable"),
    ] {
        limits.max_paths = max_paths;
        limits.max_steps = max_steps;
        let trace = rv32::run(bytes, None, &binding, &limits, &pins).unwrap();
        let [path] = trace.paths.as_slice() else {
            panic!("expected one retained prefix")
        };
        let Outcome::Unresolved { pc, reason: detail } = &path.outcome else {
            panic!("{:?}", path.outcome)
        };
        assert!(detail.contains(reason), "{detail}");
        assert_eq!((*pc, path.steps.len()), (binding.code_base + offset, count));
        entails(path, "true");
    }

    // Save ra, pass ctx.data to helper 1, then restore ra. The program
    // never loads the key itself. Its bytes are consumed inside the helper.
    let lookup = [
        0xff010113_u32,
        0x00112623,
        0x00052603,
        0x40000593,
        0x00100513,
        0x0ec000ef,
        0x00c12083,
        0x01010113,
        0x00008067,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect::<Vec<_>>();
    binding.lookup_target = Some(0x8100);
    binding.map = Some(MapBinding {
        handle: 0x400,
        values_base: 0x6000,
        symbol: None,
    });
    limits = Limits {
        packet_capacity: 4,
        map: Some(MapContract {
            id: 1,
            kind: MapKind::Hash,
            entries: 2,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    binding.parameter_registers.clear();
    let pins = BTreeMap::from([("ctx_8".to_owned(), 0x80), ("map_present_1".to_owned(), 0)]);
    let trace = rv32::run(&lookup, None, &binding, &limits, &pins).unwrap();
    assert_eq!(trace.paths.len(), 3);
    let mut hits = Vec::new();
    for path in &trace.paths {
        let inputs = &path.relation.inputs;
        // Only one slot can be present. Its key needs no distinctness
        // constraint against the unused backing key in the empty slot.
        assert!(!path.relation.predicate.contains("(distinct (concat"));
        let length = &inputs["packet_length"];
        if let Outcome::Unresolved { pc, reason } = &path.outcome {
            assert_eq!((*pc, path.steps.len()), (0x8014, 5));
            assert!(reason.contains("unsupported Sail operation"), "{reason}");
            let attempt = path.attempt.as_ref().unwrap();
            let helper = attempt.helper.as_ref().unwrap();
            assert_eq!((helper.id, helper.pc, helper.arg_width), (1, 20, 32));
            assert_eq!(helper.arguments[1], "#x0000000000001000");
            assert_eq!(helper.frame_bytes.len(), 16);
            assert!(!attempt.guards.is_empty());
            entails(
                path,
                &format!(
                    "(and (bvult {length} (_ bv4 64)) {})",
                    attempt.guards.join(" ")
                ),
            );
            continue;
        }
        let Outcome::Return { action } = &path.outcome else {
            panic!("{:?}", path.outcome)
        };
        assert!(path.attempt.is_none());
        assert_eq!(path.steps.iter().filter(|s| s.helper.is_some()).count(), 1);
        let step = &path.steps[5];
        assert_eq!(step.pc, 0x8014);
        assert!(step.access.is_none());
        assert_eq!(
            step.observations
                .iter()
                .map(|o| o.kind.as_str())
                .collect::<Vec<_>>(),
            ["helper_call", "packet_read", "map_lookup"]
        );
        let read = step.helper_read.as_ref().unwrap();
        assert_eq!((read.object, read.bytes), (Object::Packet, 4));
        assert_eq!(read.address, step.helper.as_ref().unwrap().arguments[1]);
        let hit = &step.observations[2].fields["hit"];
        let key = format!(
            "(concat {} (concat {} (concat {} {})))",
            inputs["packet_3"], inputs["packet_2"], inputs["packet_1"], inputs["packet_0"]
        );
        let found = format!(
            "(and (= {} #b1) (= {} {key}))",
            inputs["map_present_0"], inputs["map_key_0"]
        );
        entails(
            path,
            &format!(
                "(and (= {length} (_ bv4 64)) (= {} #x80) (= {} ((_ zero_extend 32) {key})) (= {hit} (ite {found} #x01 #x00)) (= {action} (ite {found} (_ bv24576 64) (_ bv0 64))))",
                inputs["ctx_8"], read.value
            ),
        );
        hits.push(hit.as_str());
    }
    hits.sort_unstable();
    assert_eq!(hits, ["#x00", "#x01"]);

    let duplicate = BTreeMap::from([
        ("map_present_0".to_owned(), 1),
        ("map_present_1".to_owned(), 1),
        ("map_key_0".to_owned(), 42),
        ("map_key_1".to_owned(), 42),
    ]);
    assert_eq!(
        rv32::run(&lookup, None, &binding, &limits, &duplicate).unwrap_err(),
        "inconsistent initial hash map"
    );
}
