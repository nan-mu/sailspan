use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn artifact(entry: &str) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    json!({
        "program": root.join("tests/fixtures/xdp/actions.o"),
        "model": root.join("model/xdp.ir"),
        "binding": {"isa":"ebpf", "entry":entry}
    })
}

fn compare(left: &str, right: &str, contract: Value) -> Value {
    run_pair(json!({"left":artifact(left), "right":artifact(right), "contract":contract}))
}

fn run_pair(pair: Value) -> Value {
    let tmp = tempfile::tempdir().unwrap();
    let manifest = tmp.path().join("pair.json");
    fs::write(&manifest, pair.to_string()).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_sailspan"))
        .arg("verify")
        .arg(manifest)
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    serde_json::from_slice(&run.stdout).unwrap()
}

#[test]
fn different_machine_entries_return_the_same_action() {
    // The volatile stack slot distinguishes the two binaries. Both return DROP.
    let report = compare("drop", "spill", json!({"max_packet_length": 2}));
    assert_eq!(report["result"]["verdict"], "equivalent", "{report}");
}

#[test]
fn solver_finds_a_single_distinguishing_packet_byte() {
    let report = compare("pass", "rare", json!({"max_packet_length": 2}));
    let witness = &report["result"]["counterexample"];
    assert_eq!(
        report["result"]["verdict"], "different",
        "{}",
        report["result"]["obligations"]
    );
    assert_eq!(witness["input"]["packet_0"], "#xa7");
    assert_eq!(witness["fresh_model_execution"], true);
}

#[test]
fn restoring_a_byte_preserves_the_final_packet_but_changes_the_trace() {
    let report = compare("pass", "restore", json!({"max_packet_length": 2}));
    let witness = &report["result"]["counterexample"];
    assert_eq!(
        report["result"]["verdict"], "different",
        "{}",
        report["result"]["obligations"]
    );
    assert_eq!(witness["first_difference"], 0);
    assert_eq!(witness["right"][0]["kind"], "packet_write");
}

#[test]
fn contradictory_lengths_are_an_invalid_contract() {
    let report = compare(
        "drop",
        "drop",
        json!({"min_packet_length": 2, "max_packet_length": 1}),
    );
    assert_eq!(report["result"]["verdict"], "invalid_contract");
}

#[test]
fn reversing_two_writes_is_visible_when_their_ranges_are_disjoint() {
    let report = compare("ordered", "reversed", json!({"max_packet_length":2}));
    let witness = &report["result"]["counterexample"];
    assert_eq!(
        report["result"]["verdict"], "different",
        "{}",
        report["result"]["obligations"]
    );
    assert_eq!(witness["left"][0]["kind"], "packet_write");
    assert_eq!(witness["right"][0]["kind"], "packet_write");
    assert_ne!(
        witness["left"][0]["fields"]["offset"],
        witness["right"][0]["fields"]["offset"]
    );
}

#[test]
fn bounded_loop_agrees_with_early_returns_for_every_iteration_count() {
    let report = compare("loop", "unrolled", json!({"max_packet_length":4}));
    assert_eq!(
        report["result"]["verdict"], "equivalent",
        "{}",
        report["result"]["obligations"]
    );
}

#[test]
fn verify_and_replay_the_packet_witness_in_separate_processes() {
    let pair = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/xdp/pair.json");
    let tmp = tempfile::tempdir().unwrap();
    let witness = tmp.path().join("report.json");
    let run = |args: &[&Path]| {
        Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .args(args)
            .output()
            .unwrap()
    };
    let verify = run(&[Path::new("verify"), &pair]);
    assert!(verify.status.success());
    fs::write(&witness, &verify.stdout).unwrap();
    let replay = run(&[Path::new("replay"), &pair, &witness]);
    assert!(
        replay.status.success(),
        "{}",
        String::from_utf8_lossy(&replay.stderr)
    );
    let report: Value = serde_json::from_slice(&replay.stdout).unwrap();
    assert_eq!(report["result"]["verdict"], "different");
}

#[test]
fn two_identical_unresolved_entries_leave_an_obligation() {
    let report = compare("absent", "absent", json!({"max_packet_length":2}));
    assert_eq!(report["result"]["verdict"], "undecided");
    assert!(
        report["result"]["obligations"][0]["detail"]
            .as_str()
            .unwrap()
            .contains("entry")
    );
}

#[test]
fn logical_arguments_can_use_different_abi_registers() {
    let mut a = artifact("second");
    a["binding"]["parameter_registers"] = json!({"value":2});
    let mut b = artifact("third");
    b["binding"]["parameter_registers"] = json!({"value":3});
    let domain = json!({"max_packet_length":2,"parameters":{"value":32}});
    let report = run_pair(json!({"left":a,"right":b,"contract":domain}));
    assert_eq!(
        report["result"]["verdict"], "equivalent",
        "{}",
        report["result"]["obligations"]
    );
}

#[test]
fn reachable_budget_boundary_precludes_equivalence() {
    let pair = json!({"left":artifact("drop"),"right":artifact("drop"),"contract":{"max_packet_length":1},"max_steps":1});
    let report = run_pair(pair);
    assert_eq!(report["result"]["verdict"], "undecided");
    assert!(
        report["result"]["obligations"][0]["detail"]
            .as_str()
            .unwrap()
            .contains("budget")
    );
}

#[test]
fn compares_published_drop_program_across_both_machine_representations() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/xdp/v0.1.3/just_drop");
    for mode in ["llvm-aot", "jit"] {
        let run = Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .arg("verify")
            .arg(root.join(format!("{mode}.pair.json")))
            .output()
            .unwrap();
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
        let report: Value = serde_json::from_slice(&run.stdout).unwrap();
        assert_eq!(
            report["result"]["verdict"], "equivalent",
            "{}",
            report["result"]["obligations"]
        );
    }
}
