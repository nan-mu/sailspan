use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn model() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("model/xdp.ir")
}

fn fixture(file: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/whole_state")
        .join(file)
}

fn ebpf(entry: &str, map: bool) -> Value {
    let mut binding = json!({"isa": "ebpf", "entry": entry});
    if map {
        binding["map"] = json!({"symbol": "counters", "handle": 0x6000, "values_base": 0x8000});
    }
    json!({"program": fixture("programs.o"), "model": model(), "binding": binding})
}

fn rv32_alias() -> Value {
    json!({
        "program": fixture("rv32-alias.bin"),
        "model": model(),
        "binding": {
            "isa": "rv32",
            "entry": "0",
            "lookup_target": 0x5000,
            "map": {"handle": 0x7000, "values_base": 0x9000}
        }
    })
}

fn compare(left: Value, right: Value, map_kind: Option<&str>) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let manifest = dir.path().join("pair.json");
    let mut contract = json!({"max_packet_length": 2});
    if let Some(kind) = map_kind {
        contract["map"] = json!({"id": 7, "kind": kind, "entries": 2, "value_bytes": 4});
    }
    fs::write(
        &manifest,
        json!({"left": left, "right": right, "contract": contract}).to_string(),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_sailspan"))
        .arg("verify")
        .arg(manifest)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice::<Value>(&output.stdout).unwrap()["result"].clone()
}

fn witness(report: &Value, first_difference: usize) -> &Value {
    assert_eq!(report["verdict"], "different", "{}", report["obligations"]);
    let value = &report["counterexample"];
    assert_eq!(value["first_difference"], first_difference);
    assert_eq!(value["fresh_model_execution"], true);
    value
}

#[test]
fn different_bound_map_addresses_preserve_aliasing_and_read_after_write() {
    // The RV32 fixture reloads the key-zero pointer after an independent helper
    // call and hardcodes PASS following its load. The eBPF PASS depends on the
    // value observed through the second pointer after the write to the first.
    for kind in ["array", "hash"] {
        let result = compare(ebpf("alias", true), rv32_alias(), Some(kind));
        assert_eq!(
            result["verdict"], "equivalent",
            "{kind}: {}",
            result["obligations"]
        );
    }
}

#[test]
fn different_keys_remain_visible_before_map_writes() {
    let result = compare(ebpf("alias", true), ebpf("disjoint", true), Some("array"));
    let value = witness(&result, 2);
    assert_eq!(value["left"][2]["fields"]["key"], "#x00000000");
    assert_eq!(value["right"][2]["fields"]["key"], "#x00000001");
    assert_eq!(value["left"][4]["kind"], "map_write");
    assert_eq!(value["left"][5]["kind"], "map_read");
    assert_eq!(value["left"][5]["fields"]["value"], "#x0000000000a70321");
}

#[test]
fn helper_is_observable_even_when_both_actions_are_pass() {
    let result = compare(ebpf("pass", true), ebpf("helper_pass", true), Some("array"));
    let value = witness(&result, 0);
    assert_eq!(value["right"][0]["kind"], "helper_call");
    assert_eq!(value["right"][1]["kind"], "map_lookup");
    assert_eq!(value["right"][2]["fields"]["action"], "#x0000000000000002");
}

#[test]
fn same_hash_contract_lets_solver_find_hit_and_miss_witnesses() {
    for (entry, hit) in [("lookup_hit", "#x01"), ("lookup_miss", "#x00")] {
        let result = compare(ebpf("helper_pass", true), ebpf(entry, true), Some("hash"));
        let value = witness(&result, 2);
        assert_eq!(value["left"][1]["fields"]["hit"], hit);
        assert_eq!(value["right"][1]["fields"]["hit"], hit);
    }
}

#[test]
fn context_write_is_an_ordered_observation() {
    let result = compare(ebpf("pass", false), ebpf("context_write", false), None);
    let value = witness(&result, 0);
    assert_eq!(value["right"][0]["kind"], "context_write");
    assert_eq!(value["right"][0]["fields"]["offset"], "#x000000000000000c");
    assert_eq!(value["right"][0]["fields"]["value"], "#x000000000000004b");
}

#[test]
fn internal_call_restores_continuation_and_returns_the_leaf_result() {
    let result = compare(ebpf("pass", false), ebpf("internal_call", false), None);
    assert_eq!(result["verdict"], "equivalent", "{}", result["obligations"]);
}

#[test]
fn a_missing_lookup_event_register_leaves_a_model_obligation() {
    let dir = tempfile::tempdir().unwrap();
    let altered = dir.path().join("incomplete.ir");
    let ir = fs::read_to_string(model()).unwrap();
    assert!(ir.contains("zxdp_event2"));
    fs::write(&altered, ir.replace("zxdp_event2", "zmissing_lookup_event")).unwrap();
    let valid = ebpf("helper_pass", true);
    let mut incomplete = valid.clone();
    incomplete["model"] = json!(altered);
    for other in [valid, incomplete.clone()] {
        let result = compare(incomplete.clone(), other, Some("array"));
        assert_eq!(result["verdict"], "undecided");
        assert!(
            result["obligations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|o| o["detail"].as_str().unwrap().contains("xdp_event2"))
        );
    }
}
