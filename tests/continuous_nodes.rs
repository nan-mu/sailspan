use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};
use sailspan::FIREWALL;
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

#[test]
#[ignore = "requires the pinned Isla model and execution CLI"]
fn register_node_runs_as_one_architectural_trace() {
    // ISA reference: MOV64 r2,r1; ADD64 r2,14; MOV64 r3,r2. The last
    // instruction must read the value previously written to r2.
    let code = [
        [0xbf, 0x12, 0, 0, 0, 0, 0, 0],
        [0x07, 0x02, 0, 0, 14, 0, 0, 0],
        [0xbf, 0x23, 0, 0, 0, 0, 0, 0],
    ];
    let directory = tempfile::tempdir().unwrap();
    let trace = run_node(&code.concat(), directory.path());
    let writes: Vec<_> = trace
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("(write-reg |r2|") || line.starts_with("(write-reg |r3|"))
        .collect();
    assert_eq!(trace.matches("(instr ").count(), 3);
    assert_eq!(trace.matches("(write-reg |PC|").count(), 3);
    assert_eq!(writes.len(), 3);
    let added = writes[1].split_whitespace().last().unwrap();
    assert_ne!(added, writes[0].split_whitespace().last().unwrap());
    assert_eq!(added, writes[2].split_whitespace().last().unwrap());
    assert!(trace.contains(&format!("(read-reg |r2| nil {added}")));
    let r1 = register(&trace, "assume", "r1");
    let r2 = register(&trace, "write", "r2");
    let r3 = register(&trace, "write", "r3");
    let pc = register(&trace, "assume", "PC");
    let pc_out = register(&trace, "write", "PC");
    prove(
        &[&trace],
        &format!(
            "(and (= {r2} (bvadd {r1} (_ bv14 64))) (= {r3} {r2}) (= {pc_out} (bvadd {pc} (_ bv3 128))))"
        ),
    );
}

#[test]
#[ignore = "requires the pinned Isla model and execution CLI"]
fn a_symbolic_store_and_load_share_memory_on_the_retired_path() {
    // ISA reference: *(u32 *)(r1 + 0) = w2; w3 = *(u32 *)(r1 + 0).
    // The backend also permits store failure, which must halt before the load.
    let code = [
        [0x63, 0x21, 0, 0, 0, 0, 0, 0],
        [0x61, 0x13, 0, 0, 0, 0, 0, 0],
    ];
    let directory = tempfile::tempdir().unwrap();
    let trace = run_node(&code.concat(), directory.path());
    assert_eq!(trace.matches("(write-mem ").count(), 1);
    assert_eq!(trace.matches("(read-mem ").count(), 1);
    assert!(trace.contains("memory store failed"));
    assert!(trace.contains("abstract-primop |sailspan_input_byte|"));
    let paths: Vec<_> = trace.split("(trace").skip(1).collect();
    let [prefix, first, second] = paths.as_slice() else {
        panic!("expected one binary write fork")
    };
    let (retired, halted) = if first.contains("memory store failed") {
        (second, first)
    } else {
        (first, second)
    };
    let full_width = register(prefix, "assume", "r2");
    let loaded = register(retired, "write", "r3");
    let ok = prefix
        .lines()
        .find_map(|line| {
            line.trim()
                .strip_prefix("(write-mem ")
                .map(|write| write.split_whitespace().next().unwrap())
        })
        .unwrap();
    prove(
        &[prefix, retired],
        &format!("(and {ok} (= {loaded} ((_ zero_extend 32) ((_ extract 31 0) {full_width}))))"),
    );
    prove(&[prefix, halted], &format!("(not {ok})"));
    assert!(!halted.contains("(instr ") && !halted.contains("(write-reg |r3|"));
}

#[test]
#[ignore = "requires the pinned Isla executor and isla-lang consumer"]
fn summary_reads_the_native_tree_and_rejects_a_missing_symbol() {
    let directory = tempfile::tempdir().unwrap();
    let folder = directory.path();
    let trace = run_node(&[0xbf, 0x12, 0, 0, 0, 0, 0, 0], folder);
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let summary = folder.join("summary.json");
    let native = folder.join("node.itl");
    let mut consume = Command::new(repo.join("evaluation/_build/default/summary.exe"));
    consume.args([&folder.join("prepared.json"), &native, &summary]);
    succeeds(&mut consume);
    let output: serde_json::Value = serde_json::from_slice(&fs::read(&summary).unwrap()).unwrap();
    assert_eq!(output["itl"], "node.itl");
    assert_eq!(output["instructions"][0]["id"], 0);
    let missing = trace.replace("(read-reg |r1| nil v1)", "(read-reg |r1| nil v100000)");
    assert_ne!(missing, trace);
    fs::write(native, missing).unwrap();
    let failed = consume.output().unwrap();
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("undefined symbol"));
    assert!(!summary.exists());
}

#[test]
#[ignore = "requires the prepared workflow tools and the archived firewall release"]
fn ninja_runs_the_release_nodes_from_machine_inputs() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let input = repo.join(".work/firewall");
    let (object, _) = FIREWALL.extract(&input.join(FIREWALL.asset)).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let cwd = directory.path();
    let work = cwd.join(".work/firewall");
    fs::create_dir_all(&work).unwrap();
    fs::write(work.join("firewall_bpf.o"), object).unwrap();
    fs::copy(input.join("node-model.ir"), work.join("node-model.ir")).unwrap();
    std::os::unix::fs::symlink(repo.join("target"), cwd.join("target")).unwrap();
    std::os::unix::fs::symlink(repo.join("evaluation"), cwd.join("evaluation")).unwrap();

    let mut ninja = Command::new("ninja");
    ninja
        .current_dir(cwd)
        .arg("-f")
        .arg(repo.join("workflows/firewall/build.ninja"));
    succeeds(&mut ninja);
    let expected: [&[usize]; 6] = [
        &[0, 1, 2, 3, 4],
        &[6],
        &[8],
        &[10, 11, 12],
        &[14, 15],
        &[17, 18, 19, 20],
    ];
    for (i, ids) in expected.into_iter().enumerate() {
        let node = work.join(format!("continuous/n{i}"));
        let index: serde_json::Value =
            serde_json::from_slice(&fs::read(node.join("summary.json")).unwrap()).unwrap();
        let published_ids: Vec<_> = index["instructions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| usize::try_from(entry["id"].as_u64().unwrap()).unwrap())
            .collect();
        assert_eq!(published_ids, ids);
        let trace = fs::read_to_string(node.join(index["itl"].as_str().unwrap())).unwrap();
        assert_eq!(trace.matches("(instr ").count(), ids.len());
        if i == 3 {
            assert_eq!(
                index["instructions"][2]["relocations"][0]["symbol"]["name"],
                "blacklist"
            );
            assert!(trace.contains("|i12_reloc_hi|") && trace.contains("|i12_reloc_lo|"));
            assert!(
                fs::read_to_string(node.join(index["encoded_itl"].as_str().unwrap()))
                    .unwrap()
                    .contains("(write-reg |r1| nil #x0000000000000000)")
            );
        }
    }
    let repeat = ninja.output().unwrap();
    assert!(repeat.status.success());
    assert!(String::from_utf8_lossy(&repeat.stdout).contains("no work to do"));
}

fn register(trace: &str, access: &str, name: &str) -> String {
    let prefix = format!("({access}-reg |{name}| nil ");
    trace
        .lines()
        .rev()
        .find_map(|line| line.trim().strip_prefix(&prefix))
        .unwrap()
        .trim_end_matches(')')
        .to_owned()
}

// Test only. Reuse the original Isla SMT terms on one selected path and let
// Z3 infer the type of each definition through a let binding.
fn prove(path: &[&str], expected: &str) {
    let mut declarations = String::new();
    let mut definitions = Vec::new();
    let mut conditions = Vec::new();
    for line in path.iter().flat_map(|part| part.lines()).map(str::trim) {
        let command = line.split(" ;").next().unwrap();
        if command.starts_with("(declare-const ") {
            declarations.push_str(command);
            declarations.push('\n');
        } else if let Some(definition) = command.strip_prefix("(define-const ") {
            definitions.push(definition.strip_suffix(')').unwrap());
        } else if let Some(condition) = command.strip_prefix("(assert ") {
            conditions.push(condition.strip_suffix(')').unwrap());
        }
    }
    let prefix = conditions.join(" ");
    let query = |conclusion| {
        let formula = definitions.iter().rev().fold(
            format!("(and true {prefix} {conclusion})"),
            |inner, definition| format!("(let (({definition})) {inner})"),
        );
        let mut process = Command::new("z3")
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        write!(
            process.stdin.take().unwrap(),
            "{declarations}(assert {formula})\n(check-sat)\n"
        )
        .unwrap();
        let output = process.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stdout)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    assert_eq!(query("true"), "sat\n");
    assert_eq!(query(&format!("(not {expected})")), "unsat\n");
}

fn run_node(code: &[u8], temporary: &Path) -> String {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let object = temporary.join("node.o");
    let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let section = elf.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
    elf.append_section_data(section, code, 8);
    fs::write(&object, elf.write().unwrap()).unwrap();
    let table = temporary.join("instructions.json");
    let nodes = temporary.join("nodes.json");
    let prepared = temporary.join("prepared.json");
    let trace = temporary.join("node.itl");
    succeeds(Command::new(env!("CARGO_BIN_EXE_node-generate")).args([&object, &table, &nodes]));
    succeeds(
        Command::new(env!("CARGO_BIN_EXE_node-prepare"))
            .args([&object, &table, &nodes])
            .arg("n0")
            .arg(&prepared),
    );
    succeeds(
        Command::new(repo.join("evaluation/target/debug/node-execute")).args([
            &prepared,
            &repo.join(".work/firewall/node-model.ir"),
            &repo.join("evaluation/ebpf.toml"),
            &trace,
        ]),
    );
    fs::read_to_string(trace).unwrap()
}

fn succeeds(command: &mut Command) {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("{command:?}: {error}"));
    assert!(
        output.status.success(),
        "{command:?}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
