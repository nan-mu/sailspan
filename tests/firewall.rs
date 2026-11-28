use sailspan::{
    Addend, BoundaryKind, Entry, InstructionTable, NodeArtifact, ProgramSection, Relocation,
    Source, Symbol, disassemble, read_artifacts, write_artifacts,
};
use sha2::{Digest, Sha256};
use std::{fmt::Write, fs, process::Command};

// objects/firewall_bpf.o from libbpf-mcu v0.1.2-rc.1 firewall.7z.
const OBJECT: &[u8] = include_bytes!("fixtures/firewall_bpf.o");
const OBJECT_SHA256: &str = "d37ae51e9cf13b9d2ae7f893877dc3b7ada17e03d824a241cc90dba892dedce4";

#[test]
fn generation_cli_accepts_the_release_object_and_publishes_its_partition() {
    // This fixture is the verified extracted object, so the public CLI must
    // accept it directly and use its slot coordinates across the double word.
    let temp = tempfile::tempdir().unwrap();
    let object = temp.path().join("firewall_bpf.o");
    let output = temp.path().join("generation");
    fs::write(&object, OBJECT).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_node-generate"))
        .arg(&object)
        .arg(output.join("disassembly.json"))
        .arg(output.join("nodes.json"))
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let (table, nodes) = read_artifacts(&output).unwrap();
    assert_eq!(table.source, Source::Object);
    assert_eq!(table.object_sha256, OBJECT_SHA256);
    assert_disassembly(&table);
    assert_partition(&nodes);
}

// LLVM 23.1.1: llvm-objdump -dr tests/fixtures/firewall_bpf.o.
// Each row is a logical instruction in xdp, including the two-slot LDDW.
// Operands are transcribed in decimal and the adjacent ELF symbol is kept on LDDW.
const INSTRUCTIONS: &[(u64, &str, &str)] = &[
    (0, "b400000002000000", "w0 = 2"),
    (1, "6113040000000000", "w3 = *(u32 *)(r1 +4)"),
    (2, "6111000000000000", "w1 = *(u32 *)(r1 +0)"),
    (3, "bf12000000000000", "r2 = r1"),
    (4, "070200000e000000", "r2 += 14"),
    (5, "2d32100000000000", "if r2 > r3 goto +16"),
    (6, "69140c0000000000", "w4 = *(u16 *)(r1 +12)"),
    (7, "56040e0008000000", "if w4 != 8 goto +14"),
    (8, "0701000022000000", "r1 += 34"),
    (9, "2d310c0000000000", "if r1 > r3 goto +12"),
    (10, "b70100000c000000", "r1 = 12"),
    (11, "0f12000000000000", "r2 += r1"),
    (
        12,
        "18010000000000000000000000000000",
        "r1 = 0 ll <blacklist>",
    ),
    (14, "8500000001000000", "call 1"),
    (15, "bf01000000000000", "r1 = r0"),
    (16, "b400000002000000", "w0 = 2"),
    (17, "1501040000000000", "if r1 == 0 goto +4"),
    (18, "6112000000000000", "w2 = *(u32 *)(r1 +0)"),
    (19, "0402000001000000", "w2 += 1"),
    (20, "6321000000000000", "*(u32 *)(r1 +0) = w2"),
    (21, "b400000001000000", "w0 = 1"),
    (22, "9500000000000000", "exit"),
];

#[test]
fn published_firewall_object_round_trips_against_llvm() {
    assert_eq!(OBJECT.len(), 8096);
    assert_eq!(format!("{:x}", Sha256::digest(OBJECT)), OBJECT_SHA256);
    let source = Source::Release {
        tag: "v0.1.2-rc.1".into(),
        asset: "firewall.7z".into(),
        member: "objects/firewall_bpf.o".into(),
    };

    // Separate output directories exercise two complete runs. TempDir cleans up both
    // pairs even if an assertion fails.
    let temp = tempfile::tempdir().unwrap();
    let run = |name| {
        let output = temp.path().join(name);
        let table = disassemble(OBJECT, source.clone()).unwrap();
        let nodes = write_artifacts(&output, &table).unwrap();
        assert_eq!(
            read_artifacts(&output).unwrap(),
            (table.clone(), nodes.clone())
        );
        let table_file = fs::read(output.join("disassembly.json")).unwrap();
        let nodes_file = fs::read(output.join("nodes.json")).unwrap();
        assert_eq!(
            nodes.instruction_table_sha256,
            format!("{:x}", Sha256::digest(&table_file))
        );
        (table, nodes, table_file, nodes_file)
    };
    let first = run("first");
    assert_eq!(first, run("second"));
    let (table, nodes, ..) = first;
    assert_eq!(table.source, source);
    assert_eq!(table.object_sha256, OBJECT_SHA256);
    assert_disassembly(&table);
    assert_partition(&nodes);
}

fn assert_disassembly(table: &InstructionTable) {
    // llvm-readelf -h -S -s -r identifies xdp as the only nonempty executable
    // section and firewall as its entry. Section 2 (.text) has no instructions.
    assert_eq!(table.schema_version, 4);
    assert_eq!(table.architecture, "ebpf");
    assert_eq!(table.endianness, "little");
    assert_eq!(
        table.sections,
        [ProgramSection {
            index: 3,
            name: "xdp".into(),
            file_offset: 64,
            slot_count: 23,
            entries: vec![Entry {
                slot: 0,
                symbol: Symbol {
                    index: 11,
                    name: Some("firewall".into()),
                    section_index: Some(3),
                    value: 0,
                },
            }],
        }]
    );

    assert_eq!(table.instructions.len(), INSTRUCTIONS.len());
    for (id, (instruction, &(slot, hex, assembly))) in
        table.instructions.iter().zip(INSTRUCTIONS).enumerate()
    {
        assert_eq!(
            (
                instruction.id,
                instruction.section_index,
                instruction.slot,
                instruction.slot_count
            ),
            (id, 3, slot, (hex.len() / 16) as u8),
            "instruction at xdp slot {slot}"
        );
        assert_eq!(instruction.assembly, assembly, "xdp slot {slot}");
        // The table coordinates must recover the bytes shown by LLVM, including
        // the continuation slot that belongs to the LDDW instruction.
        let start = (table.sections[0].file_offset + instruction.slot * 8) as usize;
        let end = start + usize::from(instruction.slot_count) * 8;
        let mut recovered = String::new();
        for byte in &OBJECT[start..end] {
            write!(recovered, "{byte:02x}").unwrap();
        }
        assert_eq!(recovered, hex, "original bytes at xdp slot {slot}");
    }

    // llvm-objdump -dr gives the CO-RE kind, type ID and access path.
    // llvm-readelf -x .BTF.ext gives the four access-string offsets.
    let core = [
        (1, 8, 13, 196, "0:1"),
        (2, 16, 13, 200, "0:0"),
        (6, 48, 16, 277, "0:2"),
        (10, 80, 22, 380, "0:9:0:0"),
    ];
    let mut expected_relocations = core
        .map(
            |(slot, byte_offset, type_id, access_string_offset, access)| {
                (
                    slot,
                    Relocation::Core {
                        byte_offset,
                        kind: 0,
                        type_id,
                        access_string_offset,
                        access_string: access.into(),
                    },
                )
            },
        )
        .to_vec();
    // .relxdp has a single R_BPF_64_64 entry against blacklist.
    // The low immediate of the LDDW is the implicit addend, 0.
    expected_relocations.push((
        12,
        Relocation::Elf {
            byte_offset: 96,
            elf_type: 1,
            symbol: Some(Symbol {
                index: 12,
                name: Some("blacklist".into()),
                section_index: Some(5),
                value: 0,
            }),
            addend: Addend::Implicit { value: 0 },
        },
    ));
    let relocations: Vec<_> = table
        .instructions
        .iter()
        .flat_map(|instruction| {
            instruction
                .relocations
                .iter()
                .map(move |relocation| (instruction.slot, relocation))
        })
        .collect();
    assert_eq!(
        relocations,
        expected_relocations
            .iter()
            .map(|(slot, relocation)| (*slot, relocation))
            .collect::<Vec<_>>()
    );
}

fn assert_partition(nodes: &NodeArtifact) {
    // The xdp entry and the control-flow instructions in LLVM's listing delimit
    // these ordinary runs. IDs after slot 12 are one less than their LLVM slot.
    let expected_nodes: &[&[usize]] = &[
        &[0, 1, 2, 3, 4],
        &[6],
        &[8],
        &[10, 11, 12],
        &[14, 15],
        &[17, 18, 19, 20],
    ];
    assert_eq!(nodes.schema_version, 4);
    assert_eq!(nodes.nodes.len(), expected_nodes.len());
    for (index, (node, &instruction_ids)) in nodes.nodes.iter().zip(expected_nodes).enumerate() {
        assert_eq!(node.id, format!("n{index}"));
        assert_eq!(node.instruction_ids, instruction_ids);
    }

    use BoundaryKind::{ConditionalJump, Exit, Helper};
    // The four LLVM branch offsets reach slot 22, which is instruction ID 21.
    // Slot 14 is the helper; its successor is slot 15 (ID 14).
    let expected_boundaries: &[(usize, BoundaryKind, Option<usize>, &[usize])] = &[
        (5, ConditionalJump, Some(6), &[21]),
        (7, ConditionalJump, Some(8), &[21]),
        (9, ConditionalJump, Some(10), &[21]),
        (13, Helper, Some(14), &[]),
        (16, ConditionalJump, Some(17), &[21]),
        (21, Exit, None, &[]),
    ];
    assert_eq!(nodes.boundaries.len(), expected_boundaries.len());
    for (index, (boundary, (owner, kind, fallthrough, targets))) in
        nodes.boundaries.iter().zip(expected_boundaries).enumerate()
    {
        assert_eq!(boundary.id, format!("b{index}"));
        assert_eq!(boundary.instruction_ids, [*owner]);
        assert_eq!(&boundary.kind, kind);
        assert_eq!(&boundary.fallthrough, fallthrough);
        assert_eq!(boundary.targets, *targets);
        assert_eq!(boundary.unresolved, None);
    }
}

#[test]
fn preparation_extracts_wide_bytes_without_requiring_disassembly_text() {
    let temp = tempfile::tempdir().unwrap();
    let object = temp.path().join("firewall_bpf.o");
    let table = temp.path().join("table.json");
    let nodes = temp.path().join("nodes.json");
    let prepared = temp.path().join("prepared.json");
    fs::write(&object, OBJECT).unwrap();
    assert!(
        Command::new(env!("CARGO_BIN_EXE_node-generate"))
            .args([&object, &table, &nodes])
            .status()
            .unwrap()
            .success()
    );
    // Keep the machine coordinates and digest valid, and remove the display
    // field from every instruction. Selection must never consume assembly.
    let mut without_display: serde_json::Value =
        serde_json::from_slice(&fs::read(&table).unwrap()).unwrap();
    for instruction in without_display["instructions"].as_array_mut().unwrap() {
        instruction.as_object_mut().unwrap().remove("assembly");
    }
    let encoded_table = serde_json::to_vec(&without_display).unwrap();
    fs::write(&table, &encoded_table).unwrap();
    let mut artifact: NodeArtifact = serde_json::from_slice(&fs::read(&nodes).unwrap()).unwrap();
    artifact.instruction_table_sha256 = format!("{:x}", Sha256::digest(&encoded_table));
    fs::write(&nodes, serde_json::to_vec(&artifact).unwrap()).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_node-prepare"))
        .args([&object, &table, &nodes])
        .arg("n3")
        .arg(&prepared)
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let output: serde_json::Value = serde_json::from_slice(&fs::read(&prepared).unwrap()).unwrap();
    let instructions = output["instructions"].as_array().unwrap();
    assert_eq!(output["node_id"], "n3");
    assert_eq!(instructions.len(), 3);
    assert_eq!(instructions[2]["id"], 12);
    assert_eq!(
        instructions[2]["bytes"],
        serde_json::json!([0x18, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    );
    assert_eq!(
        instructions[2]["relocations"][0]["symbol"]["name"],
        "blacklist"
    );
}

#[test]
fn preparation_rejects_mismatched_and_forged_artifacts() {
    let temp = tempfile::tempdir().unwrap();
    let object = temp.path().join("object.o");
    let table = temp.path().join("table.json");
    let nodes = temp.path().join("nodes.json");
    let prepared = temp.path().join("prepared.json");
    fs::write(&object, OBJECT).unwrap();
    assert!(
        Command::new(env!("CARGO_BIN_EXE_node-generate"))
            .args([&object, &table, &nodes])
            .status()
            .unwrap()
            .success()
    );
    let original_table = fs::read(&table).unwrap();
    let original_nodes = fs::read(&nodes).unwrap();
    let publish = |instructions: &InstructionTable, mut artifact: NodeArtifact| {
        let encoded = serde_json::to_vec(instructions).unwrap();
        artifact.instruction_table_sha256 = format!("{:x}", Sha256::digest(&encoded));
        fs::write(&table, encoded).unwrap();
        fs::write(&nodes, serde_json::to_vec(&artifact).unwrap()).unwrap();
    };

    let reject = |diagnostic| {
        fs::write(&prepared, "previous run").unwrap();
        let call = Command::new(env!("CARGO_BIN_EXE_node-prepare"))
            .args([&object, &table, &nodes])
            .arg("n3")
            .arg(&prepared)
            .output()
            .unwrap();
        assert!(!call.status.success());
        let error = String::from_utf8_lossy(&call.stderr);
        assert!(error.contains(diagnostic), "{error}");
        assert!(!prepared.exists());
    };

    // Truncation fails even when every referenced instruction was in the prefix.
    fs::write(&object, &OBJECT[..OBJECT.len() - 1]).unwrap();
    reject("eBPF Object digest mismatch");
    fs::write(&object, OBJECT).unwrap();

    // A syntactically valid Node Artifact cannot steal a Boundary instruction.
    let mut artifact: NodeArtifact = serde_json::from_slice(&original_nodes).unwrap();
    artifact.nodes[0].instruction_ids[0] = artifact.boundaries[0].instruction_ids[0];
    fs::write(&nodes, serde_json::to_vec(&artifact).unwrap()).unwrap();
    reject("partition or references");

    // Rehashing both artifacts still cannot redirect an instruction to another
    // region of the object. The consumer checks coordinates against ELF itself.
    let mut forged: InstructionTable = serde_json::from_slice(&original_table).unwrap();
    forged.sections[0].file_offset += 8;
    publish(&forged, serde_json::from_slice(&original_nodes).unwrap());
    reject("section 3 does not match the object");

    // Both JSON files describe the same false Boundary. Only the original
    // opcode establishes that it is conditional.
    let mut forged: InstructionTable = serde_json::from_slice(&original_table).unwrap();
    let mut artifact: NodeArtifact = serde_json::from_slice(&original_nodes).unwrap();
    let Some(sailspan::Flow::Jump { conditional, .. }) = &mut forged.instructions[5].flow else {
        panic!("expected a conditional branch");
    };
    *conditional = false;
    artifact.boundaries[0].kind = BoundaryKind::UnconditionalJump;
    artifact.boundaries[0].fallthrough = None;
    publish(&forged, artifact);
    reject("Boundary encoding differs from the object at ID 5");

    // A repaired object digest cannot make nonzero reserved bits legal in an
    // LDDW continuation. This changes slot 13, not the start at slot 12.
    let mut bad_word = OBJECT.to_vec();
    bad_word[64 + 13 * 8] = 1;
    fs::write(&object, &bad_word).unwrap();
    let mut forged: InstructionTable = serde_json::from_slice(&original_table).unwrap();
    forged.object_sha256 = format!("{:x}", Sha256::digest(&bad_word));
    publish(&forged, serde_json::from_slice(&original_nodes).unwrap());
    reject("invalid LDDW continuation");
}
