use sailspan::{
    equivalence::Execution,
    rv32::{self, Outcome},
    whole_model::{Binding, Isa, Limits, MapBinding, MapContract, MapKind, execute_with_pins},
};
use std::{collections::BTreeMap, fs, path::Path};

// The first lookup leaves the argument registers caller-clobbered and
// reserves the stack below sp for the dispatcher. The four-byte key
// occupies the last four bytes of the caller frame.
const REPEAT: [u32; 18] = [
    0xff01_0113, // addi sp,sp,-16
    0x0011_2023, // sw ra,0(sp)
    0x00b1_2623, // sw a1,12(sp)
    0x00c1_0613, // addi a2,sp,12
    0x4000_0593, // li a1,1024
    0x0010_0513, // li a0,1
    0x0e80_00ef, // jal ra,0x8100
    0x00c1_0613, // addi a2,sp,12
    0x4000_0593, // li a1,1024
    0x0010_0513, // li a0,1
    0x0030_0693, // li a3,3
    0x0040_0713, // li a4,4
    0x0001_0793, // mv a5,sp
    0x0cc0_00ef, // jal ra,0x8100
    0x0020_0513, // li a0,2
    0x0001_2083, // lw ra,0(sp)
    0x0101_0113, // addi sp,sp,16
    0x0000_8067, // ret
];

fn fixture() -> (Binding, Limits, BTreeMap<String, u64>) {
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.lookup_target = Some(0x8100);
    binding.parameter_registers.insert("key".into(), 11);
    binding.parameter_registers.insert("unused".into(), 15);
    binding.map = Some(MapBinding {
        symbol: None,
        handle: 1024,
        values_base: 0x6000,
    });
    let limits = Limits {
        packet_capacity: 0,
        parameters: BTreeMap::from([("key".into(), 32), ("unused".into(), 32)]),
        map: Some(MapContract {
            id: 41,
            kind: MapKind::Hash,
            entries: 1,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let pins = BTreeMap::from([
        ("arg_key".into(), 42),
        ("arg_unused".into(), 5),
        ("map_present_0".into(), 1),
        ("map_key_0".into(), 42),
    ]);
    (binding, limits, pins)
}

fn run(words: [u32; REPEAT.len()]) -> Execution {
    let ir = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("model/rv32-xdp.ir"))
        .unwrap();
    let (binding, limits, pins) = fixture();
    execute_with_pins(
        &ir,
        words.map(u32::to_le_bytes).as_flattened(),
        &binding,
        &limits,
        Some(&pins),
        None,
    )
    .unwrap()
}

fn mv(rd: u32, rs: u32) -> u32 {
    (rs << 15) | (rd << 7) | 0x13
}

#[test]
fn lookup_keeps_unused_slots_only_in_the_snapshot() {
    let mut private = REPEAT;
    private[12] = 0xfff1_0793; // addi a5,sp,-1
    let mut dirty = REPEAT;
    dirty[10..13].fill(0x13); // nop, leave a3-a5 clobbered
    let mut copies = REPEAT;
    copies[10..13].copy_from_slice(&[mv(6, 15), mv(6, 6), mv(13, 6)]);
    let paths = [REPEAT, private, dirty, copies].map(|words| {
        let mut execution = run(words);
        assert!(
            execution.obligations.is_empty(),
            "{:?}",
            execution.obligations.first().map(|o| (&o.pc, &o.detail))
        );
        assert_eq!(execution.paths.len(), 1);
        execution.paths.pop().unwrap()
    });
    let unused: [([u64; 3], &[usize]); 4] = [
        ([3, 4, 0x3ff0], &[]),
        ([3, 4, 0x3fef], &[]),
        ([0, 0, 5], &[2, 3, 4]),
        ([5, 0, 5], &[2, 3, 4]),
    ];
    for (path, ([a3, a4, a5], invalid)) in paths.iter().zip(unused) {
        assert_eq!(path.observations, paths[0].observations);
        let events = &path.observations;
        assert_eq!(
            events.iter().map(|e| e.kind.as_str()).collect::<Vec<_>>(),
            [
                "helper_call",
                "map_lookup",
                "helper_call",
                "map_lookup",
                "finish"
            ]
        );
        for i in [1, 3] {
            assert_eq!(events[i].fields["key"], "#x0000002a");
            assert_eq!(events[i].fields["hit"], "#x01");
        }
        assert_eq!(events[4].fields["action"], "#x0000000000000002");
        assert_eq!(path.helper_calls.len(), 2);
        assert!(path.helper_calls[0].invalid_arguments.is_empty());
        let site = &path.helper_calls[1];
        assert_eq!(site.invalid_arguments, invalid);
        assert_eq!((site.frame_base, site.frame_top), (0x3ff0, 0x4000));
        assert_eq!(site.frame_bytes, path.helper_calls[0].frame_bytes);
        assert_eq!(
            site.arguments,
            [1024, 0x3ffc, a3, a4, a5].map(|v| format!("#x{v:016x}"))
        );
    }
}

fn history(words: [u32; REPEAT.len()], max_steps: usize) -> rv32::Path {
    let (binding, mut limits, mut pins) = fixture();
    pins.remove("arg_unused");
    pins.insert("map_value_0".into(), 1);
    limits.max_steps = max_steps;
    let mut trace = rv32::run(
        words.map(u32::to_le_bytes).as_flattened(),
        None,
        &binding,
        &limits,
        &pins,
    )
    .unwrap();
    assert_eq!(trace.paths.len(), 1);
    trace.paths.pop().unwrap()
}

#[test]
fn scratch_copies_preserve_invalidity_until_redefined() {
    let mut words = REPEAT;
    // Forward the clobbered a5 through t4, then redefine t4 from the live ID.
    words[10..13].copy_from_slice(&[mv(29, 15), mv(13, 29), mv(29, 10)]);
    let prefix = history(words, 12);
    assert!(
        matches!(prefix.outcome, Outcome::Unresolved { pc: 0x8030, ref reason }
        if reason.contains("instruction budget"))
    );
    assert_eq!(prefix.steps.len(), 12);
    assert!(!prefix.relation.registers.contains_key("x29"));
    assert!(!prefix.relation.registers.contains_key("x13"));

    let path = history(words, REPEAT.len());
    assert!(matches!(path.outcome, Outcome::Return { .. }));
    for (i, source, dest) in [(10, 15, 29), (11, 29, 13), (12, 10, 29)] {
        let step = &path.steps[i];
        let accesses: Vec<_> = step.registers.iter().map(|r| (r.index, r.write)).collect();
        assert_eq!(accesses, [(source, false), (dest, true)]);
        assert!(step.access.is_none() && step.observations.is_empty());
        assert_eq!(step.dirty_gprs & (1 << dest) != 0, i != 12);
    }
    assert_eq!(
        path.steps[13].helper.as_ref().unwrap().invalid_arguments,
        [2, 3, 4]
    );
    assert!(!path.relation.registers.contains_key("x29"));
    assert_eq!(path.relation.registers["x10"], "#x00000002");

    // An invalid source must also invalidate a previously clean destination.
    words[10..13].copy_from_slice(&[mv(13, 10), mv(13, 15), mv(15, 10)]);
    let path = history(words, REPEAT.len());
    assert_eq!(path.steps[10].dirty_gprs & (1 << 13), 0);
    assert_eq!(
        path.steps[13].helper.as_ref().unwrap().invalid_arguments,
        [2, 3]
    );
}

#[test]
fn forwarded_bits_cannot_be_consumed() {
    let mut words = REPEAT;
    // Copy the stale key pointer before restoring a2. Its backing bits
    // still address initialized stack memory, so an unchecked load works.
    words[7] = mv(5, 12);
    words[8..11].copy_from_slice(&REPEAT[7..10]);
    words[11] = mv(13, 5);
    for consumer in [
        mv(6, 13) | (1 << 20),                     // nonzero ADDI
        mv(6, 13) | (6 << 12),                     // ORI with zero is outside the supported subset
        mv(1, 13),                                 // link
        mv(2, 13),                                 // stack
        mv(9, 13),                                 // preserved register
        mv(10, 13),                                // ID or return value
        mv(11, 13),                                // handle
        mv(12, 13),                                // key
        (13 << 15) | (2 << 12) | (6 << 7) | 0x03,  // lw t1,0(a3)
        (13 << 20) | (2 << 15) | (2 << 12) | 0x23, // sw a3,0(sp)
        (13 << 15) | (4 << 7) | 0x63,              // beq a3,zero,+8
        (13 << 15) | 0x67,                         // jr a3
    ] {
        words[12] = consumer;
        let result = run(words);
        assert!(result.paths.is_empty());
        let [stop] = result.obligations.as_slice() else {
            panic!("expected a single stop for {consumer:#x}");
        };
        assert_eq!(stop.pc, Some(48));
        assert_eq!(
            stop.detail,
            format!("unsupported Sail operation #x{consumer:016x}")
        );
    }
}

#[test]
fn invalid_data_cannot_commit_a_map_write() {
    let mut words = REPEAT;
    // a0 still holds the first lookup result. A valid source at the same
    // store must commit the write, so the address alone cannot explain a stop.
    words[7] = mv(7, 15);
    words[8] = (7 << 20) | (10 << 15) | (2 << 12) | 0x23; // sw t2,0(a0)
    let stopped = history(words, 9);
    assert!(
        matches!(stopped.outcome, Outcome::Unresolved { pc: 0x8020, ref reason }
        if reason.contains("unsupported Sail operation"))
    );
    assert_eq!(stopped.steps.len(), 8);
    assert_eq!(stopped.state.map, history(words, 8).state.map);

    words[7] = mv(7, 0);
    let clean = history(words, 9);
    assert_eq!(clean.steps[8].observations[0].kind, "map_write");
    assert_ne!(clean.state.map, stopped.state.map);
}

#[test]
fn lookup_still_requires_live_inputs_and_respects_the_private_stack() {
    // Each case changes a single instruction. A stale a1 or a2 would
    // still have exactly the right bits for the second call.
    for (index, word, failure) in [
        (7, 0x0000_0013, 13),  // nop, dirty key pointer
        (8, 0x0000_0013, 13),  // nop, dirty handle
        (9, 0x0020_0513, 13),  // li a0,2, unknown helper
        (8, 0x4010_0593, 13),  // li a1,1025, wrong handle
        (7, 0xfff1_0613, 13),  // addi a2,sp,-1, overlaps private stack
        (7, 0x00d1_0613, 13),  // addi a2,sp,13, only three bytes left
        (14, 0x0007_8513, 14), // mv a0,a5, actual caller-saved read
        (14, 0xffc1_2503, 14), // lw a0,-4(sp), private stack read
    ] {
        let mut words = REPEAT;
        words[index] = word;
        let result = run(words);
        assert!(
            result.paths.is_empty(),
            "instruction {word:#010x} at {index}"
        );
        let [obligation] = result.obligations.as_slice() else {
            panic!("expected one unresolved instruction for {word:#010x} at {index}");
        };
        assert_eq!(obligation.pc, Some((failure * 4) as u64));
        assert_eq!(
            obligation.detail,
            format!("unsupported Sail operation #x{:016x}", words[failure])
        );
    }
}
