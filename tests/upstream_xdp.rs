use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn ebpf(file: &str, entry: &str) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    json!({
        "program": root.join("tests/fixtures").join(file),
        "model": root.join("model/ebpf-xdp.ir"),
        "binding": {"isa":"ebpf","entry":entry}
    })
}

fn verify(left: Value, right: Value, contract: Value) -> Value {
    verify_manifest(&json!({"left":left,"right":right,"contract":contract}))
}

fn verify_manifest(manifest: &Value) -> Value {
    let tmp = tempfile::tempdir().unwrap();
    let pair = tmp.path().join("pair.json");
    fs::write(&pair, manifest.to_string()).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_sailspan"))
        .arg("verify")
        .arg(pair)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    serde_json::from_slice(&result.stdout).unwrap()
}

#[test]
fn upstream_ebpf_stack_round_trip_preserves_the_action() {
    let result = verify(
        ebpf("xdp/actions.o", "drop"),
        ebpf("xdp/actions.o", "spill"),
        json!({"max_packet_length":2}),
    );
    assert_eq!(result["result"]["verdict"], "equivalent", "{result}");
}

#[test]
fn upstream_ebpf_keeps_packet_writes_in_instruction_order() {
    let result = verify(
        ebpf("xdp/actions.o", "ordered"),
        ebpf("xdp/actions.o", "reversed"),
        json!({"max_packet_length":2}),
    );
    let r = &result["result"];
    assert_eq!(r["verdict"], "different", "{}", r["obligations"]);
    let witness = &r["counterexample"];
    assert_eq!(witness["first_difference"], 0);
    for (side, order) in [("left", [(0, 3), (1, 7)]), ("right", [(1, 7), (0, 3)])] {
        for (index, (offset, value)) in order.into_iter().enumerate() {
            let event = &witness[side][index];
            assert_eq!(event["kind"], "packet_write");
            assert_eq!(event["fields"]["offset"], format!("#x{offset:016x}"));
            assert_eq!(event["fields"]["width"], "#x01");
            assert_eq!(event["fields"]["value"], format!("#x{value:016x}"));
        }
        assert_eq!(witness[side][2]["fields"]["action"], "#x0000000000000002");
    }
}

#[test]
fn upstream_ebpf_double_slot_load_reaches_the_bound_helper() {
    let mut pass = ebpf("whole_state/programs.o", "pass");
    let mut lookup = ebpf("whole_state/programs.o", "helper_pass");
    for side in [&mut pass, &mut lookup] {
        side["binding"]["map"] = json!({
            "symbol":"counters","handle":0x6000,"values_base":0x8000
        });
    }
    let result = verify(
        pass,
        lookup,
        json!({"max_packet_length":2,"map":{"id":7,"kind":"array","entries":2,"value_bytes":4}}),
    );
    let r = &result["result"];
    assert_eq!(r["verdict"], "different", "{}", r["obligations"]);
    let witness = &r["counterexample"];
    assert_eq!(witness["first_difference"], 0);
    assert_eq!(witness["right"][0]["kind"], "helper_call");
    assert_eq!(witness["right"][1]["kind"], "map_lookup");
    assert_eq!(witness["right"][1]["fields"]["key"], "#x00000000");
    assert_eq!(
        witness["right"][2]["fields"]["action"],
        "#x0000000000000002"
    );
}

#[test]
fn upstream_ebpf_preserves_logical_writes_under_address_rebinding() {
    let left = ebpf("xdp/actions.o", "ordered");
    let mut right = left.clone();
    right["binding"]["packet_base"] = json!(0x10000);
    right["binding"]["ctx_base"] = json!(0x12000);
    right["binding"]["stack_top"] = json!(0x14000);

    let result = verify(left, right, json!({"max_packet_length":2}));
    let r = &result["result"];
    assert_eq!(r["verdict"], "equivalent", "{}", r["obligations"]);
}

#[test]
fn upstream_ebpf_model_refuses_rv32_binding() {
    let left = ebpf("xdp/actions.o", "pass");
    let mut right = left.clone();
    right["program"] = json!(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/whole_state/rv32-alias.bin")
    );
    right["binding"] = json!({"isa":"rv32","entry":"0"});
    let result = verify(left, right, json!({"max_packet_length":2}));
    let r = &result["result"];
    assert_eq!(r["verdict"], "undecided", "{}", r["obligations"]);
    assert!(r["obligations"].as_array().unwrap().iter().any(|entry| {
        entry["detail"]
            .as_str()
            .is_some_and(|detail| detail.contains("XDP model refused the ISA or entry binding"))
    }));
}

fn rv32(file: &str) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    json!({
        "program": root.join("tests/fixtures/upstream_xdp").join(file),
        "model": root.join("model/rv32-xdp-probe.ir"),
        "binding": {
            "isa":"rv32", "entry":"0", "code_base":0x8000_0000u64,
            "packet_base":0x8000_2000u64, "ctx_base":0x8000_4000u64,
            "stack_top":0x8000_8000u64
        }
    })
}

#[test]
fn upstream_rv32_executes_a_word_at_a_halfword_boundary() {
    let result = verify(
        ebpf("upstream_xdp/bpf.o", "ret37"),
        rv32("mixed.bin"),
        json!({"max_packet_length":2}),
    );
    let r = &result["result"];
    assert_eq!(r["verdict"], "equivalent", "{}", r["obligations"]);
}

#[test]
fn upstream_models_agree_on_byte_store_and_packet_fault() {
    for contract in [
        json!({"min_packet_length":1,"max_packet_length":2}),
        json!({"max_packet_length":0}),
    ] {
        let result = verify(
            rv32("store.bin"),
            ebpf("upstream_xdp/bpf.o", "store55"),
            contract,
        );
        let r = &result["result"];
        assert_eq!(r["verdict"], "equivalent", "{}", r["obligations"]);
    }
}

#[test]
fn upstream_models_observe_a_different_byte_before_the_same_action() {
    let result = verify(
        rv32("store.bin"),
        ebpf("upstream_xdp/bpf.o", "store56"),
        json!({"min_packet_length":1,"max_packet_length":2}),
    );
    let r = &result["result"];
    assert_eq!(r["verdict"], "different", "{}", r["obligations"]);
    let witness = &r["counterexample"];
    assert_eq!(witness["first_difference"], 0);
    for (side, value) in [
        ("left", "#x0000000000000037"),
        ("right", "#x0000000000000038"),
    ] {
        let first = &witness[side][0];
        assert_eq!(first["kind"], "packet_write");
        assert_eq!(first["fields"]["offset"], "#x0000000000000000");
        assert_eq!(first["fields"]["width"], "#x01");
        assert_eq!(first["fields"]["value"], value);
        assert_eq!(witness[side][1]["fields"]["action"], "#x0000000000000002");
    }
}

#[test]
fn upstream_rv32_rejects_instruction_fetch_in_non_executable_memory() {
    let mut denied = rv32("store.bin");
    denied["binding"]["code_base"] = json!(0x1000);
    let result = verify(
        denied,
        ebpf("upstream_xdp/bpf.o", "store55"),
        json!({"min_packet_length":1,"max_packet_length":2}),
    );
    let r = &result["result"];
    assert_eq!(r["verdict"], "undecided", "{}", r["obligations"]);
    assert!(r["obligations"].as_array().unwrap().iter().any(|entry| {
        entry["pc"] == 0
            && entry["detail"]
                .as_str()
                .is_some_and(|detail| detail.contains("unsupported Sail operation"))
    }));
}

#[test]
fn upstream_rv32_splits_a_misaligned_word_and_reads_it_back() {
    for contract in [
        json!({"min_packet_length":19,"max_packet_length":22}),
        json!({"max_packet_length":18}),
    ] {
        let result = verify(
            rv32("split.bin"),
            ebpf("upstream_xdp/bpf.o", "split_store"),
            contract,
        );
        let r = &result["result"];
        assert_eq!(r["verdict"], "equivalent", "{}", r["obligations"]);
    }
}

#[test]
fn upstream_ranked_cut_requires_the_actual_counter_to_decrease_the_rank() {
    let tmp = tempfile::tempdir().unwrap();
    let certificate = tmp.path().join("ranked.json");
    let part = ebpf("upstream_xdp/bpf.o", "rank_loop");
    let manifest = json!({
        "left":part, "right":part, "contract":{"max_packet_length":0},
        "ranked_certificate":certificate, "max_steps":3
    });
    let mut cuts = json!({
        "rank_bounds":[4],
        "cuts":{"120":{
            "invariant":[{"lt":[{"register":0},{"constant":4}]}],
            "rank":[{"sub":[{"constant":4},{"register":0}]}]
        }}
    });
    fs::write(&certificate, cuts.to_string()).unwrap();
    let established = verify_manifest(&manifest);
    assert_eq!(established["result"]["verdict"], "equivalent");
    assert!(established["termination"]["left"]["established"].is_object());

    cuts["cuts"]["120"]["rank"] = json!([{"constant":4}]);
    fs::write(&certificate, cuts.to_string()).unwrap();
    let rejected = verify_manifest(&manifest);
    assert_eq!(rejected["result"]["verdict"], "undecided");
    for side in ["left", "right"] {
        assert!(
            rejected["termination"][side]["unavailable"]
                .as_str()
                .is_some_and(|reason| reason.contains("decrease rank") && reason.contains("Sat"))
        );
    }
}
