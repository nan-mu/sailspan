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
fn upstream_rv32_rechecks_constraints_added_during_a_step() {
    let mut right = rv32("mixed.bin");
    let mut ir = fs::read_to_string(right["model"].as_str().unwrap()).unwrap();
    let start = ir.find("fn zxdp_step(").unwrap();
    let end = start + ir[start..].find("\n}").unwrap();
    let original = "return = ()";
    let ret = start + ir[start..end].rfind(original).unwrap();
    ir.replace_range(ret..ret + original.len(), "return = zsail_assume(false)");
    let tmp = tempfile::tempdir().unwrap();
    let model = tmp.path().join("infeasible-step.ir");
    fs::write(&model, ir).unwrap();
    right["model"] = json!(model);

    let report = verify(
        ebpf("upstream_xdp/bpf.o", "ret37"),
        right,
        json!({"max_packet_length": 2}),
    );
    let result = &report["result"];
    assert_eq!(result["verdict"], "undecided");
    assert!(
        result["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| {
                item["pc"] == 0
                    && item["detail"]
                        == "right: reachable Sail instruction has no feasible successor"
            })
    );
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
        "ranked_certificate":certificate, "max_steps":3, "observation":"packet_delivery"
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
    for side in ["left", "right"] {
        let proof = &established["termination"][side]["established"]["determinacy"];
        assert!(
            proof["total_initializer"]["extension_events"]
                .as_u64()
                .unwrap()
                > 0
        );
        assert_eq!(proof["segments"]["112"]["112"], 1);
        for pc in ["120", "128", "136"] {
            assert!(proof["segments"]["120"][pc].as_u64().unwrap() > 0);
        }
    }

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

#[test]
fn upstream_ebpf_nested_helper_uses_the_current_frame() {
    let contract = json!({
        "max_packet_length":2,
        "map":{"id":7,"kind":"array","entries":2,"value_bytes":4}
    });
    let mut reference = ebpf("whole_state/programs.o", "helper_pass");
    reference["binding"]["map"] = json!({
        "symbol":"counters","handle":0x6000,"values_base":0x8000
    });
    let nested = |entry| {
        let mut side = ebpf("upstream_xdp/bpf.o", entry);
        side["binding"]["map"] = json!({"handle":0x6000,"values_base":0x8000});
        side
    };
    let result = verify(
        reference.clone(),
        nested("nested_callee_key"),
        contract.clone(),
    );
    let r = &result["result"];
    assert_eq!(r["verdict"], "equivalent", "{}", r["obligations"]);

    let result = verify(reference, nested("nested_caller_key"), contract);
    let r = &result["result"];
    assert_eq!(r["verdict"], "undecided", "{}", r["obligations"]);
    assert!(r["obligations"].as_array().unwrap().iter().any(|entry| {
        entry["detail"]
            .as_str()
            .is_some_and(|detail| detail.contains("unsupported Sail operation #x0000000100000085"))
    }));
}

#[test]
fn upstream_rv32_only_returns_through_the_abi_return_address() {
    for (file, pc, expected) in [
        ("return.bin", 0xffff_fffau64, "equivalent"),
        ("fallthrough.bin", 0xffff_fffcu64, "undecided"),
        ("branch.bin", 0xffff_fffau64, "undecided"),
    ] {
        let mut program = rv32(file);
        program["binding"]["code_base"] = json!(pc);
        let result = verify(
            ebpf("xdp/actions.o", "pass"),
            program,
            json!({"max_packet_length":0}),
        );
        let r = &result["result"];
        assert_eq!(r["verdict"], expected, "{file}: {}", r["obligations"]);
    }
}

#[test]
fn upstream_rv32_helper_observes_the_actual_call_and_guards_clobbers() {
    let contract = json!({
        "max_packet_length":2,
        "map":{"id":7,"kind":"array","entries":2,"value_bytes":4}
    });
    let sender = |entry| {
        let mut side = ebpf("whole_state/programs.o", entry);
        side["binding"]["map"] = json!({
            "symbol":"counters","handle":0x6000,"values_base":0x8000
        });
        side
    };
    let receiver = |name| {
        let mut side = rv32(name);
        side["binding"]["map"] = json!({"handle":0x8100_0000u64,"values_base":0x8100_4000u64});
        side["binding"]["lookup_target"] = json!(0x8001_0000u64);
        side
    };
    let prefix = sender("helper_pass");
    let matched = verify(prefix.clone(), receiver("helper.bin"), contract.clone());
    assert_eq!(matched["result"]["verdict"], "equivalent", "{matched}");

    let dirty = verify(prefix, receiver("helper_dirty.bin"), contract.clone());
    assert_eq!(dirty["result"]["verdict"], "undecided");
    assert!(
        dirty["result"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|entry| {
                entry["detail"].as_str().is_some_and(|detail| {
                    detail.contains("unsupported Sail operation #x000000000000853e")
                })
            })
    );

    let manifest = json!({"left":sender("pass"),"right":receiver("helper_nested.bin"),
                          "contract":contract});
    let mut report = verify_manifest(&manifest);
    assert_eq!(report["result"]["verdict"], "different");
    let snapshot = &report["helper_call_sites"]["right"][0]["calls"][0];
    assert_eq!(snapshot["arg_width"], 32);
    assert_eq!(snapshot["arguments"][4], "#x000000000000002a");
    assert_eq!(snapshot["frame_base"], 0x8000_7fe0u64);
    assert_eq!(snapshot["frame_top"], 0x8000_7ff0u64);
    assert_eq!(snapshot["frame_bytes"][0], "#x00");

    let tmp = tempfile::tempdir().unwrap();
    let pair = tmp.path().join("pair.json");
    let witness = tmp.path().join("witness.json");
    fs::write(&pair, manifest.to_string()).unwrap();
    let validate = |subcommand| {
        Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .arg(subcommand)
            .arg(&pair)
            .arg(&witness)
            .output()
            .unwrap()
    };
    fs::write(&witness, report.to_string()).unwrap();
    let valid = validate("check-certificate");
    assert!(
        valid.status.success(),
        "{}",
        String::from_utf8_lossy(&valid.stderr)
    );

    report["helper_call_sites"]["right"][0]["calls"][0]["frame_bytes"][0] = json!("#xff");
    fs::write(&witness, report.to_string()).unwrap();
    for command in ["replay", "check-certificate"] {
        let invalid = validate(command);
        assert!(!invalid.status.success());
        let error = String::from_utf8_lossy(&invalid.stderr);
        assert!(error.contains("helper call sites differ"), "{error}");
    }
}

#[test]
fn upstream_ebpf_static_helper_requires_written_caller_saved_values() {
    let run = |entry| {
        let mut side = ebpf("upstream_xdp/bpf.o", entry);
        side["binding"]["map"] = json!({
            "symbol": "counters", "handle": 0x6000, "values_base": 0x8000
        });
        verify(
            side.clone(),
            side,
            json!({
                "max_packet_length": 0,
                "map": {"id": 7, "kind": "array", "entries": 2, "value_bytes": 4}
            }),
        )
    };

    let unsupported = run("helper_dirty_read");
    assert_eq!(
        unsupported["result"]["verdict"], "undecided",
        "{}",
        unsupported["result"]["obligations"]
    );
    let initialized = run("helper_overwrite");
    assert_eq!(
        initialized["result"]["verdict"], "equivalent",
        "{}",
        initialized["result"]["obligations"]
    );
}

#[test]
fn upstream_ebpf_internal_continuation_tracks_register_lifetime() {
    for (entry, expected) in [
        ("internal_reset_r3", "undecided"),
        ("internal_restore_r6", "equivalent"),
        ("internal_undefined_r6", "undecided"),
    ] {
        let side = ebpf("upstream_xdp/bpf.o", entry);
        let report = verify(side.clone(), side, json!({"max_packet_length":0}));
        assert_eq!(
            report["result"]["verdict"], expected,
            "{entry}: {}",
            report["result"]["obligations"]
        );
    }
}

#[test]
fn chip_independent_configs_keep_explicit_contracts_and_zero_based_symbols() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/upstream_xdp/configs");
    for (file, expected) in [
        ("packet-empty.json", "equivalent"),
        ("packet-range.json", "different"),
        ("packet-capacity.json", "equivalent"),
        ("map-array.json", "equivalent"),
        ("map-array-jit.json", "equivalent"),
        ("map-hash.json", "equivalent"),
    ] {
        let result = Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .arg("verify")
            .arg(root.join(file))
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{file}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        let report: Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(
            report["result"]["verdict"], expected,
            "{file}: {}",
            report["result"]["obligations"]
        );
        if expected == "different" {
            let witness = &report["result"]["counterexample"];
            assert_eq!(witness["first_difference"], 0);
            assert_eq!(witness["left"][0]["kind"], "packet_write");
            assert_eq!(witness["right"][0]["kind"], "packet_write");
        }
    }

    let mut branch = rv32("branch-to-slot-zero.bin");
    branch["model"] = json!(Path::new(env!("CARGO_MANIFEST_DIR")).join("model/rv32-xdp.ir"));
    branch["binding"]["code_base"] = json!(0);
    branch["binding"]["entry"] = json!("4");
    let result = verify(
        ebpf("xdp/actions.o", "pass"),
        branch,
        json!({"max_packet_length":0}),
    );
    assert_eq!(
        result["result"]["verdict"], "equivalent",
        "an ordinary branch to slot offset zero: {}",
        result["result"]["obligations"]
    );
}

#[test]
fn skipping_the_upper_relocation_leaves_a_zero_helper_obligation() {
    let case = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/upstream_xdp/configs");
    let mut manifest: Value =
        serde_json::from_slice(&fs::read(case.join("map-array-jit.json")).unwrap()).unwrap();
    let mut layout: Value =
        serde_json::from_slice(&fs::read(case.join("map-array-jit-layout.json")).unwrap()).unwrap();
    let mut image = fs::read(case.join("../zero-helper-jit.bin")).unwrap();
    // Jump past LUI to JALR while its base register still contains slot zero.
    image.copy_within(32..60, 36);
    image[32..36].copy_from_slice(&0x0080_006fu32.to_le_bytes());
    layout["regions"][0]["size"] = json!(64);
    layout["fixups"][0]["offset"] = json!(36);

    let tmp = tempfile::tempdir().unwrap();
    let image_path = tmp.path().join("jump-over-upper.bin");
    let layout_path = tmp.path().join("jump-over-upper.layout.json");
    fs::write(&image_path, image).unwrap();
    fs::write(&layout_path, layout.to_string()).unwrap();
    for (side, field) in [("left", "program"), ("left", "model"), ("right", "model")] {
        manifest[side][field] = json!(case.join(manifest[side][field].as_str().unwrap()));
    }
    manifest["right"]["program"] = json!(image_path);
    manifest["right"]["layout"] = json!(layout_path);
    let report = verify_manifest(&manifest);
    assert_eq!(report["result"]["verdict"], "undecided");
    let obligations = report["result"]["obligations"].as_array().unwrap();
    assert!(
        obligations.iter().any(|obligation| {
            obligation["pc"] == 40
                && obligation["detail"]
                    .as_str()
                    .is_some_and(|cause| cause.starts_with("right: unsupported Sail operation"))
        }),
        "{obligations:?}"
    );
}

fn assert_storage_verdict(result: &Value, expected: &str, fixture: &str) {
    let obligations: Vec<_> = result["obligations"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|item| (&item["pc"], &item["detail"]))
        .collect();
    assert_eq!(result["verdict"], expected, "{fixture}: {obligations:?}");
}

#[test]
fn upstream_storage_uses_current_bytes_through_both_isas() {
    let mut bpf = ebpf("upstream_xdp/storage.bpf.o", "storage_memory");
    bpf["binding"]["parameter_registers"] = json!({"mode": 2});
    let mut native = rv32("storage-memory.bin");
    native["binding"]["parameter_registers"] = json!({"mode": 11});
    let mut contract = json!({
        "min_packet_length":2, "max_packet_length":2, "parameters":{"mode":1}
    });

    let both = verify(bpf.clone(), native.clone(), contract.clone());
    assert_storage_verdict(&both["result"], "equivalent", "eBPF/RV32");

    // Read the first byte after the symbolic store, then write 7 at byte
    // zero and read the same symbolic address. The stack's narrow store
    // contributes the high byte 03 before the round trip through ctx+8.
    for (mode, action, context) in [(0, 0x030907, 0x0309), (1, 0x030109, 0x0301)] {
        contract["fixed_inputs"] = json!({"arg_mode":mode});
        let mut reference = ebpf("upstream_xdp/bpf.o", "ret37");
        reference["binding"]["parameter_registers"] = json!({"mode":2});
        for subject in [&bpf, &native] {
            let report = verify(reference.clone(), subject.clone(), contract.clone());
            let result = &report["result"];
            assert_storage_verdict(
                result,
                "different",
                subject["binding"]["isa"].as_str().unwrap(),
            );
            let trace = result["counterexample"]["right"].as_array().unwrap();
            assert_eq!(trace[0]["fields"]["value"], "#x0000000000000201");
            assert_eq!(trace[1]["fields"]["offset"], format!("#x{mode:016x}"));
            assert_eq!(trace[2]["fields"]["value"], "#x0000000000000007");
            assert_eq!(trace[3]["kind"], "context_write");
            assert_eq!(trace[3]["fields"]["value"], format!("#x{context:016x}"));
            assert_eq!(trace[4]["fields"]["action"], format!("#x{action:016x}"));
        }
    }
}

#[test]
fn upstream_storage_keeps_old_map_reference_after_key_rewrite() {
    let mut bpf = ebpf("upstream_xdp/storage.bpf.o", "storage_map");
    bpf["binding"]["map"] = json!({"handle":0x6000,"values_base":0x8000});
    let mut native = rv32("storage-map.bin");
    native["binding"]["map"] = json!({"handle":0x8100_0000u64,"values_base":0x8100_4000u64});
    native["binding"]["lookup_target"] = json!(0x8001_0000u64);
    let contract = json!({
        "max_packet_length":0, "map":{"id":7,"kind":"array","entries":2,"value_bytes":4}
    });
    let both = verify(bpf.clone(), native.clone(), contract.clone());
    assert_storage_verdict(&both["result"], "equivalent", "eBPF/RV32");

    let mut reference = ebpf("upstream_xdp/bpf.o", "ret37");
    reference["binding"]["map"] = bpf["binding"]["map"].clone();
    for subject in [bpf, native] {
        let report = verify(reference.clone(), subject, contract.clone());
        let result = &report["result"];
        assert_storage_verdict(result, "different", "map alias");
        let trace = result["counterexample"]["right"].as_array().unwrap();
        let lookups: Vec<_> = trace.iter().filter(|e| e["kind"] == "map_lookup").collect();
        assert_eq!(lookups.len(), 2);
        assert_eq!(lookups[0]["fields"]["key"], "#x00000000");
        assert_eq!(lookups[1]["fields"]["key"], "#x00000001");
        let last_map_read = &trace[trace.len() - 2];
        assert_eq!(last_map_read["kind"], "map_read");
        assert_eq!(last_map_read["fields"]["key"], "#x00000000");
        assert_eq!(last_map_read["fields"]["value"], "#x000000001122aa44");
        assert_eq!(
            trace.last().unwrap()["fields"]["action"],
            "#x000000001122aa44"
        );
    }
}
