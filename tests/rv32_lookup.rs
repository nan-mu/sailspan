use sailspan::{
    equivalence::Execution,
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

fn run(words: [u32; REPEAT.len()]) -> Execution {
    let ir = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("model/rv32-xdp.ir"))
        .unwrap();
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

#[test]
fn lookup_keeps_unused_slots_only_in_the_snapshot() {
    let mut private = REPEAT;
    private[12] = 0xfff1_0793; // addi a5,sp,-1
    let mut dirty = REPEAT;
    dirty[10..13].fill(0x13); // nop, leave a3-a5 clobbered
    let paths = [REPEAT, private, dirty].map(|words| {
        let mut execution = run(words);
        assert!(
            execution.obligations.is_empty(),
            "{:?}",
            execution.obligations.first().map(|o| (&o.pc, &o.detail))
        );
        assert_eq!(execution.paths.len(), 1);
        execution.paths.pop().unwrap()
    });
    let unused = [[3, 4, 0x3ff0], [3, 4, 0x3fef], [0, 0, 5]];
    for (path, [a3, a4, a5]) in paths.iter().zip(unused) {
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
        let site = &path.helper_calls[1];
        assert_eq!((site.frame_base, site.frame_top), (0x3ff0, 0x4000));
        assert_eq!(site.frame_bytes, path.helper_calls[0].frame_bytes);
        assert_eq!(
            site.arguments,
            [1024, 0x3ffc, a3, a4, a5].map(|v| format!("#x{v:016x}"))
        );
    }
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
