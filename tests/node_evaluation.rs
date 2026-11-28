use sailspan::{
    FIREWALL,
    evaluation::{MemoryOperation, NodeSummaries, NodeSummary, Outcome, PathSummary},
};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[test]
#[ignore = "requires the pinned footprint, model, composer and Z3 prepared for the firewall workflow"]
fn firewall_cli_evaluates_all_six_nodes_with_the_release_object() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let work = repo.join(".work/firewall");
    let temp = tempfile::tempdir().unwrap();
    // Use the same published release as Ninja and check both the archive
    // and the extracted member before either CLI sees the object.
    let (bytes, _) = FIREWALL.extract(&work.join(FIREWALL.asset)).unwrap();
    let object = temp.path().join("firewall_bpf.o");
    fs::write(&object, bytes).unwrap();
    let generation = temp.path().join("generation");
    let evaluation = temp.path().join("evaluation");
    succeed(Command::new(env!("CARGO_BIN_EXE_node-generate")).args([&object, &generation]));
    succeed(Command::new(env!("CARGO_BIN_EXE_node-evaluate")).args([
        &object,
        &generation.join("disassembly.json"),
        &generation.join("nodes.json"),
        &evaluation,
        &repo.join("third_party/isla/target/debug/isla-footprint"),
        &work.join("ebpf.ir"),
        &repo.join("evaluation/ebpf.toml"),
        &repo.join("evaluation/_build/default/compose.exe"),
        &work.join("z3"),
    ]));
    let summaries: NodeSummaries =
        serde_json::from_slice(&fs::read(evaluation.join("summaries.json")).unwrap()).unwrap();
    let evidence = evaluation.join(&summaries.evidence_directory);
    let expected: [&[usize]; 6] = [
        &[0, 1, 2, 3, 4],
        &[6],
        &[8],
        &[10, 11, 12],
        &[14, 15],
        &[17, 18, 19, 20],
    ];
    assert_eq!(summaries.nodes.len(), expected.len());
    assert_eq!(summaries.object_sha256, FIREWALL.member_sha256);
    for (index, (node, ids)) in summaries.nodes.iter().zip(expected).enumerate() {
        assert_eq!(node.node_id, format!("n{index}"));
        assert_eq!(node.instruction_ids, ids);
        for instruction in &node.instructions {
            let trace =
                fs::read_to_string(evidence.join(&node.node_id).join(&instruction.raw_trace))
                    .unwrap();
            assert!(trace.contains("(trace"));
            assert!(trace.contains("|sailspan_outcome|"));
        }
        for path in &node.paths {
            assert!(
                path.inputs
                    .iter()
                    .all(|value| value.value.starts_with(&node.node_id))
            );
            assert!(path.memory_input.starts_with(&node.node_id));
        }
    }
    assert_eq!(
        summaries
            .nodes
            .iter()
            .flat_map(|n| &n.instructions)
            .flat_map(|i| &i.relocations)
            .filter(|r| matches!(r.relocation, sailspan::Relocation::Core { .. }))
            .count(),
        4
    );

    let solver = work.join("z3");
    let verify = |i, expected: &[String]| {
        let node = &summaries.nodes[i];
        verify_relation(&solver, node, retired(node), &evidence, expected);
    };

    // No packet layout is assumed. Read both encoded context offsets from the
    // same input array, then check that MOV/ADD uses the new r1, not node entry r2.
    let node = retired(&summaries.nodes[0]);
    let ctx = entry(node, "r1");
    let data = load32(&node.memory_input, ctx, 0);
    let end = load32(&node.memory_input, ctx, 4);
    verify(
        0,
        &[
            format!("(= r1_out ((_ zero_extend 32) {data}))"),
            format!("(= r3_out ((_ zero_extend 32) {end}))"),
            "(= r2_out (bvadd r1_out (_ bv14 64)))".into(),
            "(= r0_out (_ bv2 64))".into(),
            format!("(= memory_out {})", node.memory_input),
        ],
    );

    let node = retired(&summaries.nodes[1]);
    let address = entry(node, "r1");
    let word = load(&node.memory_input, address, 12, 2);
    verify(1, &[format!("(= r4_out ((_ zero_extend 48) {word}))")]);

    let node = retired(&summaries.nodes[2]);
    verify(
        2,
        &[format!(
            "(= r1_out (bvadd {} (_ bv34 64)))",
            entry(node, "r1")
        )],
    );

    let node = &summaries.nodes[3];
    let wide = node
        .instructions
        .iter()
        .find(|instruction| instruction.id == 12)
        .unwrap();
    let [reloc] = wide.relocations.as_slice() else {
        panic!("expected one ELF relocation")
    };
    assert!(matches!(&reloc.relocation, sailspan::Relocation::Elf {
        elf_type: 1, symbol: Some(symbol), .. } if symbol.name.as_deref() == Some("blacklist")));
    assert!(wide.symbolic_trace.is_some());
    let raw = fs::read_to_string(evidence.join(&node.node_id).join(&wide.raw_trace)).unwrap();
    assert!(raw.contains("(write-reg |r1| nil #x0000000000000000)"));
    let path = retired(node);
    let hi = path
        .operand_symbols
        .iter()
        .find(|p| p.name == "reloc_hi")
        .unwrap();
    let lo = path
        .operand_symbols
        .iter()
        .find(|p| p.name == "reloc_lo")
        .unwrap();
    verify(
        3,
        &[
            format!("(= r1_out (concat {} {}))", hi.symbol, lo.symbol),
            format!("(= r2_out (bvadd {} (_ bv12 64)))", entry(path, "r2")),
            format!("(= PC_out (bvadd {} (_ bv4 128)))", entry(path, "PC")),
        ],
    );

    let node = retired(&summaries.nodes[4]);
    verify(
        4,
        &[
            format!("(= r1_out {})", entry(node, "r0")),
            "(= r0_out (_ bv2 64))".into(),
        ],
    );

    // Compare the final array to a reference little-endian byte update. Array
    // equality also checks that every other address retains its prior value.
    let node = &summaries.nodes[5];
    let path = retired(node);
    let address = entry(path, "r1");
    let incremented = format!(
        "(bvadd {} (_ bv1 32))",
        load32(&path.memory_input, address, 0)
    );
    let memory = (0..4).fold(path.memory_input.clone(), |array, offset| {
        format!(
            "(store {array} {} ((_ extract {} {}) {incremented}))",
            address_at(address, offset),
            offset * 8 + 7,
            offset * 8
        )
    });
    verify(
        5,
        &[
            format!("(= r2_out ((_ zero_extend 32) {incremented}))"),
            format!("(= memory_out {memory})"),
            "(= r0_out (_ bv1 64))".into(),
        ],
    );
    let [read, write] = path.memory_effects.as_slice() else {
        panic!("missing read/write effects")
    };
    assert!(matches!(read.kind, MemoryOperation::Read));
    assert!(matches!(write.kind, MemoryOperation::Write));
    assert_eq!((read.width_bytes, write.width_bytes), (4, 4));
    assert_eq!(read.before, write.before);
    let failed = node
        .paths
        .iter()
        .find(|p| {
            matches!(
                &p.outcome, Outcome::Halted { at, code, .. }
                if at.instruction_id == 19 && code == "Illegal_Instruction"
            )
        })
        .unwrap();
    verify_relation(
        &solver,
        node,
        failed,
        &evidence,
        &[
            format!("(= memory_out {})", failed.memory_input),
            format!("(= r0_out {})", entry(failed, "r0")),
        ],
    );
}

fn succeed(command: &mut Command) {
    let run = command.output().unwrap();
    assert!(
        run.status.success(),
        "{command:?}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

fn retired(node: &NodeSummary) -> &PathSummary {
    let mut paths = node
        .paths
        .iter()
        .filter(|path| matches!(path.outcome, Outcome::Retired));
    let path = paths.next().expect("one retired path");
    assert!(
        paths.next().is_none(),
        "unexpected alternative retired path"
    );
    path
}

fn entry<'a>(path: &'a PathSummary, register: &str) -> &'a str {
    &path
        .inputs
        .iter()
        .find(|v| v.register == register)
        .unwrap()
        .value
}

fn address_at(address: &str, offset: usize) -> String {
    format!("(bvadd {address} (_ bv{offset} 64))")
}

fn load(memory: &str, address: &str, offset: usize, width: usize) -> String {
    let bytes = (offset..offset + width)
        .rev()
        .map(|byte| format!("(select {memory} {})", address_at(address, byte)))
        .collect::<Vec<_>>();
    format!("(concat {})", bytes.join(" "))
}

fn load32(memory: &str, address: &str, offset: usize) -> String {
    load(memory, address, offset, 4)
}

fn verify_relation(
    solver: &Path,
    node: &NodeSummary,
    path: &PathSummary,
    evidence: &Path,
    expected: &[String],
) {
    let relation: PathBuf = evidence.join(&node.node_id).join(&path.relation);
    let mut run = Command::new(solver)
        .args(["-smt2", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = run.stdin.take().unwrap();
    input.write_all(b"(set-option :timeout 10000)\n").unwrap();
    input.write_all(&fs::read(&relation).unwrap()).unwrap();
    writeln!(
        input,
        "(check-sat)\n(assert (not (and {})))\n(check-sat)",
        expected.join(" ")
    )
    .unwrap();
    drop(input);
    let output = run.wait_with_output().unwrap();
    assert!(
        output.status.success() && output.stdout == b"sat\nunsat\n",
        "{}: {}{}",
        relation.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
