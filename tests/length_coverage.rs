use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn coverage(object: &str, samples: Value, max_steps: usize) -> Value {
    coverage_with_model(object, "ebpf-xdp.ir", samples, max_steps)
}

fn coverage_with_model(object: &str, model: &str, samples: Value, max_steps: usize) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let manifest = json!({
        "object": {
            "program": root.join("tests/fixtures/upstream_xdp").join(object),
            "model": root.join("model").join(model),
            "binding": {"isa": "ebpf", "entry": "length_paths"}
        },
        "contract": {"min_packet_length": 63, "max_packet_length": 65},
        "samples": samples,
        "max_steps": max_steps
    });
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("lengths.json");
    fs::write(&file, manifest.to_string()).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_sailspan"))
        .arg("coverage")
        .arg(file)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn representative_lengths_keep_the_two_payload_branches() {
    // At the threshold, a free payload bit selects either of two paths.
    let object = "length_paths.o";
    let missing = coverage(object, json!([{"length": 63}, {"length": 65}]), 32);
    assert_eq!(missing["status"], "missing", "{missing}");
    let missed = missing["classes"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|class| class["missing_witness"].as_object())
        .collect::<Vec<_>>();
    assert_eq!(missed.len(), 2);
    for witness in missed {
        assert_eq!(witness["packet_length"], "#x0000000000000040");
    }

    let covered = coverage(
        object,
        json!([{"length": 63}, {"length": 64}, {"length": 65}]),
        32,
    );
    assert_eq!(covered["status"], "covered", "{covered}");
    assert_eq!(
        covered["samples"][1]["classes"].as_array().unwrap().len(),
        2
    );
    assert_eq!(covered["classes"].as_array().unwrap().len(), 3);
    assert_eq!(covered["composition"], missing["composition"]);

    let pinned = coverage(
        object,
        json!([{"length": 63}, {"length": 64, "fixed_bytes": {"0": 7}}, {"length": 65}]),
        32,
    );
    assert_eq!(pinned["samples"][1]["classes"].as_array().unwrap().len(), 1);
    assert_eq!(pinned["status"], "missing");
}

#[test]
fn representative_lengths_follow_the_recompiled_threshold() {
    // Recompiling the same source moves the two branches from 64 to 65.
    let report = coverage(
        "length_paths_65.o",
        json!([{"length": 63}, {"length": 64}, {"length": 66, "fixed_bytes": {"65": 0}}]),
        32,
    );
    assert_eq!(report["status"], "missing", "{report}");
    assert_eq!(report["samples"][2]["legal"], false);
    let missed = report["classes"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|class| class["missing_witness"].as_object())
        .collect::<Vec<_>>();
    assert_eq!(missed.len(), 2);
    for witness in missed {
        assert_eq!(witness["packet_length"], "#x0000000000000041");
    }
}

#[test]
fn exhausted_execution_stays_open() {
    let report = coverage("length_paths.o", json!([{"length": 64}]), 1);
    assert_eq!(report["status"], "undecided", "{report}");
    assert!(!report["obligations"].as_array().unwrap().is_empty());
}

#[test]
fn coverage_requires_the_upstream_model_entry() {
    let report = coverage_with_model("length_paths.o", "xdp.ir", json!([{"length":64}]), 32);
    assert_eq!(report["status"], "undecided", "{report}");
    assert!(
        report["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|obligation| obligation["detail"]
                .as_str()
                .unwrap()
                .contains("upstream XDP")),
        "{report}",
    );
}
