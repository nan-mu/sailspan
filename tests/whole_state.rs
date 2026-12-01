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

fn ebpf_hash(entry: &str) -> Value {
    let mut side = ebpf(entry, true);
    side["program"] = json!(fixture("hash-programs.o"));
    side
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
        let left = if kind == "hash" {
            ebpf_hash("alias")
        } else {
            ebpf("alias", true)
        };
        let result = compare(left, rv32_alias(), Some(kind));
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
        let result = compare(ebpf_hash("helper_pass"), ebpf_hash(entry), Some("hash"));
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

#[test]
fn incompatible_map_kind_leaves_a_binding_obligation() {
    let result = compare(ebpf("alias", true), ebpf("alias", true), Some("hash"));
    assert_eq!(result["verdict"], "undecided");
    assert!(
        result["obligations"]
            .to_string()
            .contains("ELF declaration")
    );
}

#[test]
fn a_core_relocation_checks_its_original_instruction() {
    let dir = tempfile::tempdir().unwrap();
    let program = fixture("../xdp/v0.1.3/case_swap/objects/case_swap_bpf.o");
    let original = fs::read(program).unwrap();
    let image = sailspan::program::inspect(&original).unwrap();
    let instruction = image
        .instructions
        .iter()
        .find(|i| !i.core_relocations.is_empty())
        .unwrap();
    let pc = instruction.file_offset as usize;
    let object = dir.path().join("changed.o");
    let side = json!({"program":object,"model":model(),"binding":{"isa":"ebpf","entry":"xdp"}});
    for (byte, mask) in [(2, 1), (0, 8)] {
        let mut changed = original.clone();
        changed[pc + byte] ^= mask;
        fs::write(&object, changed).unwrap();
        let report = compare(side.clone(), side.clone(), None);
        assert_eq!(report["verdict"], "undecided");
        assert!(report["obligations"].to_string().contains("CO-RE"));
    }
}

#[test]
fn hash_lookup_checks_the_last_slot_of_a_full_table() {
    use object::{Object, ObjectSection};
    use sailspan::whole_model::{self, Binding, Limits, MapContract, MapKind};

    let side = ebpf_hash("helper_pass");
    let binding: Binding = serde_json::from_value(side["binding"].clone()).unwrap();
    let mut machine = fs::read(fixture("hash-programs.o")).unwrap();
    let elf = object::File::parse(machine.as_slice()).unwrap();
    let (base, size) = elf.section_by_name(".maps").unwrap().file_range().unwrap();
    assert_eq!(size, 16);
    machine[base as usize + 12..base as usize + 16].copy_from_slice(&256u32.to_le_bytes());
    let limits = Limits {
        packet_capacity: 0,
        map: Some(MapContract {
            id: 1,
            kind: MapKind::Hash,
            entries: 256,
            value_bytes: 4,
        }),
        ..Default::default()
    };
    let mut input = whole_model::inputs(&limits)
        .into_iter()
        .map(|field| (field.name, 0))
        .collect::<std::collections::BTreeMap<_, _>>();
    for i in 0..256 {
        input.insert(format!("map_present_{i}"), 1);
        input.insert(format!("map_key_{i}"), i + 1);
    }
    for (last, expected) in [(256, "#x00"), (0, "#x01")] {
        input.insert("map_key_255".into(), last);
        let execution = whole_model::execute(
            &fs::read_to_string(model()).unwrap(),
            &machine,
            &binding,
            &limits,
            Some(&input),
        )
        .unwrap();
        assert!(
            execution.obligations.is_empty(),
            "{:?}",
            execution.obligations
        );
        assert_eq!(execution.paths.len(), 1);
        let trace = &execution.paths[0].observations;
        assert_eq!(trace[1].kind, "map_lookup");
        assert_eq!(trace[1].fields["hit"], expected);
    }
}
