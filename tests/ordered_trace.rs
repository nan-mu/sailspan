//! Exercise the file interface, including independently supplied old reports.
use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const READ: u64 = 0x1661; // r6 = *(u32 *)(r1 + 0), unused
const PASS: u64 = 0x0002_0000_00b7;
const DROP: u64 = 0x0001_0000_00b7;
const EXIT: u64 = 0x95;

fn model(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("model")
        .join(name)
}

fn ebpf(dir: &Path, program: &str, words: &[u64]) -> Value {
    let mut object = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = object.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    let bytes: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    object.append_section_data(text, &bytes, 8);
    fs::write(dir.join(program), object.write().unwrap()).unwrap();
    json!({"program":program, "model":model("ebpf-typed-xdp.ir"),
           "binding":{"isa":"ebpf", "entry":"xdp"}})
}

fn rv32(dir: &Path) -> Value {
    // lw t0,0(a0); li a0,2; ret
    let words = [0x0005_2283u32, 0x0020_0513, 0x0000_8067];
    fs::write(
        dir.join("rv.bin"),
        words.map(u32::to_le_bytes).as_flattened(),
    )
    .unwrap();
    json!({"program":"rv.bin", "model":model("rv32-xdp.ir"),
           "binding":{"isa":"rv32", "entry":"0"}})
}

fn run(dir: &Path, command: &str, manifest: &Value, saved: Option<&Value>) -> Output {
    fs::write(dir.join("pair.json"), manifest.to_string()).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sailspan"));
    cmd.current_dir(dir).args([command, "pair.json"]);
    if let Some(report) = saved {
        fs::write(dir.join("report.json"), report.to_string()).unwrap();
        cmd.arg("report.json");
    }
    cmd.output().unwrap()
}

fn report(output: Output) -> Value {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn verify(dir: &Path, manifest: &Value, verdict: &str) -> Value {
    let result = report(run(dir, "verify", manifest, None));
    assert_eq!(
        result["result"]["verdict"], verdict,
        "{}",
        result["result"]["obligations"]
    );
    result
}

fn check_difference(dir: &Path, manifest: &Value, difference: &Value) {
    let replay = report(run(dir, "replay", manifest, Some(difference)));
    assert_eq!(
        replay["result"]["counterexample"],
        difference["result"]["counterexample"]
    );
    let checked = report(run(dir, "check-certificate", manifest, Some(difference)));
    assert_eq!(checked["checked"], true);
}

#[test]
fn incomplete_read_sources_cannot_decide_either_direction() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let plain = ebpf(dir, "plain.o", &[PASS, EXIT]);
    let read = ebpf(dir, "read.o", &[READ, PASS, EXIT]);
    let rv = rv32(dir);
    let mut legacy = read.clone();
    legacy["model"] = json!(model("ebpf-xdp.ir"));
    // A familiar filename cannot grant a different exporter read coverage.
    fs::copy(model("xdp.ir"), dir.join("ebpf-typed-xdp.ir")).unwrap();
    let mut renamed = read.clone();
    renamed["model"] = json!("ebpf-typed-xdp.ir");
    let mut wrong_isa = rv.clone();
    wrong_isa["model"] = read["model"].clone();
    let mut pair = json!({"contract":{"max_packet_length":1}});
    for (left, right, missing) in [
        (&plain, &rv, "right"),
        (&read, &rv, "right"),
        (&rv, &read, "left"),
        (&legacy, &read, "left"),
        (&read, &renamed, "right"),
        (&read, &wrong_isa, "right"),
        (&legacy, &rv, "both"),
    ] {
        pair["left"] = left.clone();
        pair["right"] = right.clone();
        let result = verify(dir, &pair, "undecided");
        let detail = result["result"]["obligations"][0]["detail"]
            .as_str()
            .unwrap();
        assert!(
            detail.contains("ordered_trace") && detail.contains("read") && detail.contains(missing)
        );
        assert!(result["result"]["counterexample"].is_null());
        pair["observation"] = json!("ordered_trace");
    }
    fs::write(dir.join("pins.json"), r#"{"packet_length":0}"#).unwrap();
    pair["witness_inputs"] = json!("pins.json");
    verify(dir, &pair, "undecided");
    pair["contract"]["min_packet_length"] = json!(2);
    verify(dir, &pair, "invalid_contract");
}

#[test]
fn replay_and_certificate_reject_the_missing_rv32_read() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let read = ebpf(dir, "read.o", &[READ, PASS, EXIT]);
    let plain = ebpf(dir, "plain.o", &[PASS, EXIT]);
    let mut pair = json!({"contract":{"max_packet_length":1}, "left":read, "right":read});
    verify(dir, &pair, "equivalent");
    pair["right"] = plain;
    let difference = verify(dir, &pair, "different");
    let mut claim = difference["result"]["counterexample"].clone();
    assert_eq!(claim["left"][0]["kind"], "context_read");
    assert_eq!(claim["right"][0]["kind"], "finish");
    assert_eq!(claim["first_difference"], 0);
    check_difference(dir, &pair, &difference);

    // Reproduce the old claim using the RV image's actual identity and return
    // PC. Its omitted load made this look like the valid difference above.
    pair["right"] = rv32(dir);
    let mut archived = verify(dir, &pair, "undecided");
    claim["right"][0]["pc"] = json!(8);
    archived["result"] = json!({"verdict":"different", "counterexample":claim});
    for command in ["replay", "check-certificate"] {
        let output = run(dir, command, &pair, Some(&archived));
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && output.stdout.is_empty());
        assert!(
            error.contains("undecided") && error.contains("ordered_trace"),
            "{error}"
        );
    }
}

#[test]
fn packet_projections_and_step_identity_have_independent_evidence() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let plain = ebpf(dir, "plain.o", &[PASS, EXIT]);
    let mut pair = json!({"contract":{"max_packet_length":1}, "left":plain, "right":rv32(dir),
                          "observation":"packet_delivery"});
    verify(dir, &pair, "equivalent");
    let mut legacy = ebpf(dir, "read.o", &[READ, PASS, EXIT]);
    legacy["model"] = json!(model("ebpf-xdp.ir"));
    pair["right"] = legacy.clone();
    pair["left"] = ebpf(dir, "drop.o", &[DROP, EXIT]);
    pair["observation"] = json!("in_place_response");
    let difference = verify(dir, &pair, "different");
    assert!(difference["raw_witness"].is_object());
    check_difference(dir, &pair, &difference);

    pair["left"] = legacy;
    pair["observation"] = json!("ordered_trace");
    verify(dir, &pair, "undecided");
    fs::write(dir.join("rank.json"), r#"{"cuts":{},"rank_bounds":[]}"#).unwrap();
    pair["ranked_certificate"] = json!("rank.json");
    let identity = verify(dir, &pair, "equivalent");
    assert!(identity["equal_step"]["established"].is_object());
    assert!(identity["termination"]["left"]["established"].is_object());
}

#[test]
fn jit_refinement_rejects_split_context_reads_but_allows_private_splits() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut source = ebpf(
        dir,
        "source.o",
        &[
            0x1061,      // r0 = *(u32 *)(r1 + 0)
            0xfff8_0a7b, // *(u64 *)(r10 - 8) = r0
            0xfff8_a079, // r0 = *(u64 *)(r10 - 8)
            0x0008_1079, // r0 = *(u64 *)(r1 + 8)
            PASS,
            EXIT,
        ],
    );
    source["model"] = json!(model("xdp.ir"));
    let prologue = [
        // Allocate the JIT frame, save ra and s0..s7, then set fp and s5.
        0xdb010113, 0x24112623, 0x24812423, 0x24912223, 0x25212023, 0x23312e23, 0x23412c23,
        0x23512a23, 0x23612823, 0x23712623, 0x25010413, 0x20010a93,
    ];
    let body = [
        [0x00052483, 0x00000913], // lw s1,0(a0); li s2,0
        [0xfe9aac23, 0xff2aae23], // sw s1,-8(s5); sw s2,-4(s5)
        [0xff8aa483, 0xffcaa903], // lw s1,-8(s5); lw s2,-4(s5)
        [0x00852483, 0x00c52903], // lw s1,8(a0); lw s2,12(a0)
        [0x00200493, 0x00000913], // li s1,2; li s2,0
    ];
    let epilogue = [
        // Return s1 in a0 and restore the invocation registers.
        0x00048513, 0x24c12083, 0x24812403, 0x24412483, 0x24012903, 0x23c12983, 0x23812a03,
        0x23412a83, 0x23012b03, 0x22c12b83, 0x25010113, 0x00008067,
    ];
    let machine: Vec<_> = prologue
        .into_iter()
        .chain(body.into_iter().flatten())
        .chain(epilogue)
        .flat_map(u32::to_le_bytes)
        .collect();
    fs::write(dir.join("jit.bin"), &machine).unwrap();
    let layout = json!({
        "schema":"libbpf-mcu.portable-image.v1", "program":"read", "mode":"jit",
        "base":0, "entry_offset":0, "alignment":4, "maps":[], "fixups":[],
        "regions":[{"kind":"code", "name":"xdp", "offset":0,
                    "size":machine.len(), "alignment":4}]
    });
    fs::write(dir.join("layout.json"), layout.to_string()).unwrap();
    fs::write(dir.join("boundaries.json"), "[48,56,64,72,80,88,88]").unwrap();
    fs::write(dir.join("rank.json"), r#"{"cuts":{},"rank_bounds":[]}"#).unwrap();
    let pair = json!({
        "contract":{"max_packet_length":1}, "left":source,
        "right":{"program":"jit.bin", "model":model("xdp.ir"), "layout":"layout.json",
                 "binding":{"entry":"0","isa":"rv32"}},
        "ranked_certificate":"rank.json", "jit_boundaries":"boundaries.json"
    });
    let result = verify(dir, &pair, "undecided");
    let rules = &result["jit_steps"]["validation"]["rules"];
    assert_eq!(
        result["jit_composition"]["uncovered_source_pcs"],
        json!([24])
    );
    assert_eq!(
        rules[3]["result"]["Err"],
        "split packet or context load changes the ordered observations"
    );
}
