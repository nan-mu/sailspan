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

    let check = || run(&[Path::new("check-certificate"), &pair, &witness]);
    let accepted = check();
    assert!(
        accepted.status.success(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    let mut forged: Value = serde_json::from_slice(&verify.stdout).unwrap();
    let claim = &mut forged["result"]["counterexample"];
    let first = claim["first_difference"].as_u64().unwrap() as usize;
    let event = &mut claim["left"][first];
    let pc = event["pc"].as_u64().unwrap();
    event["pc"] = json!(pc + 1);
    fs::write(&witness, serde_json::to_vec(&forged).unwrap()).unwrap();
    let rejected = check();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("observations differ"));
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

#[test]
fn replay_requires_a_concrete_difference_for_the_requested_domain() {
    let pair = json!({"left":artifact("drop"),"right":artifact("drop"),"contract":{"max_packet_length":10000}});
    let mut report = run_pair(pair.clone());
    assert_eq!(report["result"]["verdict"], "undecided");
    report["result"]["verdict"] = json!("different");
    let tmp = tempfile::tempdir().unwrap();
    let manifest = tmp.path().join("pair.json");
    let witness = tmp.path().join("report.json");
    fs::write(&manifest, pair.to_string()).unwrap();
    fs::write(&witness, report.to_string()).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_sailspan"))
        .arg("replay")
        .arg(manifest)
        .arg(witness)
        .output()
        .unwrap();
    assert!(!run.status.success());
}

#[test]
fn register_indirect_jump_cannot_be_proved_by_following_fallthrough() {
    let mut side = artifact("drop");
    let mut file = fs::read(side["program"].as_str().unwrap()).unwrap();
    let program = sailspan::program::inspect(&file).unwrap();
    let entry = program
        .sections
        .iter()
        .flat_map(|s| &s.entries)
        .find(|e| e.name == "drop")
        .unwrap();
    let offset = program.instructions[entry.instruction].file_offset as usize;
    file[offset..offset + 8].copy_from_slice(&[0x0d, 0, 0, 0, 0, 0, 0, 0]);
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("jump.o");
    fs::write(&path, file).unwrap();
    side["program"] = json!(path);
    let report = run_pair(json!({"left":side,"right":side,"contract":{"max_packet_length":1}}));
    assert_eq!(report["result"]["verdict"], "undecided");
}

#[test]
fn released_case_swap_compilers_preserve_actions_but_can_reorder_writes() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/xdp/v0.1.3/case_swap");
    for (mode, expected) in [("jit", "equivalent"), ("llvm-aot", "different")] {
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
            report["result"]["verdict"], expected,
            "{}",
            report["result"]["obligations"]
        );
        if mode == "llvm-aot" {
            // The release disassembly stores byte 81 first on eBPF and byte 40 on AOT.
            let w = &report["result"]["counterexample"];
            assert_eq!(w["first_difference"], 0);
            assert_eq!(w["left"][0]["fields"]["offset"], "#x0000000000000051");
            assert_eq!(w["right"][0]["fields"]["offset"], "#x0000000000000028");
        }
    }
}

#[test]
fn packet_bounds_errors_compare_by_type_after_prior_observations() {
    let tmp = tempfile::tempdir().unwrap();
    let image = |offset: u32| {
        let path = tmp.path().join(format!("offset-{offset}.bin"));
        // lw t0,0(a0) obtains data. lbu a0,offset(t0) faults on an empty packet.
        let words = [0x00052283u32, 0x0002c503 | offset << 20, 0x00008067];
        fs::write(
            &path,
            words
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>(),
        )
        .unwrap();
        json!({"program":path,"model":artifact("drop")["model"],"binding":{"isa":"rv32","entry":"0"}})
    };
    let report =
        run_pair(json!({"left":image(0),"right":image(1),"contract":{"max_packet_length":0}}));
    assert_eq!(
        report["result"]["verdict"], "equivalent",
        "{}",
        report["result"]["obligations"]
    );
}

#[test]
fn contradictory_packet_lengths_are_invalid_above_model_capacity() {
    let report = compare(
        "drop",
        "drop",
        json!({"min_packet_length":sailspan::whole_model::MAX_PACKET_LENGTH + 2,
               "max_packet_length":sailspan::whole_model::MAX_PACKET_LENGTH + 1}),
    );
    assert_eq!(report["result"]["verdict"], "invalid_contract");
}

#[test]
fn full_size_packet_can_end_at_the_context_boundary() {
    let length = sailspan::whole_model::MAX_PACKET_LENGTH;
    let packet_base = 0x20000;
    for (overlap, expected) in [(0, "equivalent"), (1, "undecided")] {
        let bind = |entry| {
            let mut side = artifact(entry);
            side["binding"]["packet_base"] = json!(packet_base);
            side["binding"]["ctx_base"] = json!(packet_base + length - overlap);
            side
        };
        let report = run_pair(json!({
            "left": bind("drop"), "right": bind("spill"),
            "contract": {"max_packet_length": length}
        }));
        assert_eq!(report["result"]["verdict"], expected);
        if overlap != 0 {
            assert!(
                report["result"]["obligations"]
                    .to_string()
                    .contains("overlap")
            );
        }
    }
}

#[test]
fn oversized_packet_contracts_check_all_pins_before_model_capacity() {
    for (extra, expected) in [
        (
            json!({"min_packet_length":1,"fixed_inputs":{"packet_length":0}}),
            "invalid_contract",
        ),
        (json!({"fixed_inputs":{"ctx_8":256}}), "invalid_contract"),
        (
            json!({"fixed_inputs":{"packet_900000000":1},"fixed_bytes":{"900000000":2}}),
            "invalid_contract",
        ),
        (
            json!({"fixed_inputs":{"packet_900000000":2},"fixed_bytes":{"900000000":2}}),
            "undecided",
        ),
    ] {
        let mut contract = extra;
        contract["max_packet_length"] = json!(1000000000);
        let report = compare("drop", "drop", contract);
        assert_eq!(report["result"]["verdict"], expected, "{report}");
        assert_eq!(
            report["result"]["queries"][0]["purpose"],
            "contract satisfiability"
        );
    }
}

#[test]
fn exit_boundary_consumes_register_state_from_the_spill_node() {
    let report = compare("drop", "spill", json!({"max_packet_length": 0}));
    assert_eq!(report["result"]["verdict"], "equivalent", "{report}");
    let spill = &report["composition"]["right"];
    assert_eq!(spill["node_evaluations"], 1);
    assert_eq!(spill["node_relations"], 1);
    assert_eq!(spill["boundary_evaluations"], 1);
    assert_eq!(spill["boundary_relations"], 1);
    assert!(spill["machine_steps"].as_u64().unwrap() > 2);
}

#[test]
fn portable_interpreter_executes_the_image_bytes_and_checks_fetch_boundaries() {
    let dir = tempfile::tempdir().unwrap();
    let code = dir.path().join("code.bin");
    let layout = dir.path().join("layout.json");
    let run_image =
        |words: &[u64], entry: usize| {
            let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            fs::write(&code, &bytes).unwrap();
            fs::write(&layout, json!({
            "schema":"libbpf-mcu.portable-image.v1","mode":"ebpf","program":"control",
            "base":0,"entry_offset":entry,"alignment":8,"maps":[],"fixups":[],
            "regions":[{"kind":"code","name":"xdp","alignment":8,"offset":0,"size":bytes.len()}]
        }).to_string()).unwrap();
            let mut right = artifact("drop");
            right["program"] = json!(code);
            right["layout"] = json!(layout);
            right["binding"]["entry"] = json!(entry.to_string());
            run_pair(
                json!({"left":artifact("drop"),"right":right,"contract":{"max_packet_length":0}}),
            )
        };
    let drop = [0x0000_0001_0000_00b7, 0x95];
    assert_eq!(run_image(&drop, 0)["result"]["verdict"], "equivalent");
    let pass = [0x0000_0002_0000_00b7, 0x95];
    assert_eq!(run_image(&pass, 0)["result"]["verdict"], "different");
    assert_eq!(
        run_image(&[0x18, 0, 0x95], 8)["result"]["verdict"],
        "undecided"
    );
    assert_eq!(run_image(&[0x18], 0)["result"]["verdict"], "undecided");
}

#[test]
fn fixed_length_still_shares_free_protocol_bytes_between_programs() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/xdp/v0.1.3/case_mark");
    let mut pair: Value =
        serde_json::from_slice(&fs::read(root.join("llvm-aot.pair.json")).unwrap()).unwrap();
    for side in ["left", "right"] {
        for member in ["program", "model", "layout"] {
            if let Some(relative) = pair[side][member].as_str() {
                pair[side][member] = json!(root.join(relative));
            }
        }
    }
    // Fix the high EtherType byte. The low byte and packet payload stay shared
    // and symbolic. Marking requires IPv4, and its final data byte is at 81.
    for (len, high, expected) in [
        (82, 8, "different"),
        (82, 0, "equivalent"),
        (81, 8, "equivalent"),
    ] {
        pair["contract"] =
            json!({"min_packet_length":len,"max_packet_length":len,"fixed_bytes":{"12":high}});
        let result = run_pair(pair.clone());
        assert_eq!(
            result["result"]["verdict"], expected,
            "{}",
            result["result"]["obligations"]
        );
        if expected == "different" {
            let input = &result["result"]["counterexample"]["input"];
            assert_eq!(input["packet_12"], "#x08");
            assert_eq!(input["packet_13"], "#x00");
        }
    }
}

#[test]
fn fixed_protocol_header_leaves_the_payload_free_to_change_the_action() {
    let contract = json!({
        "min_packet_length": 2, "max_packet_length": 2,
        "fixed_bytes": {"0": 0x42}
    });
    let report = compare("pass", "header_payload", contract.clone());
    let result = &report["result"];
    assert_eq!(result["verdict"], "different", "{}", result["obligations"]);
    let input = &result["counterexample"]["input"];
    assert_eq!(input["packet_0"], "#x42");
    assert_eq!(input["packet_1"], "#xa7");

    let dir = tempfile::tempdir().unwrap();
    let witness = dir.path().join("candidate.json");
    fs::write(&witness, r#"{"packet_1":0}"#).unwrap();
    let report = run_pair(json!({
        "left": artifact("pass"), "right": artifact("header_payload"),
        "contract": contract, "witness_inputs": witness
    }));
    assert_eq!(report["result"]["verdict"], "undecided");
    assert_eq!(report["contract"]["min_packet_length"], 2);
    assert_eq!(report["contract"]["max_packet_length"], 2);
    assert_eq!(report["contract"]["fixed_bytes"], json!({"0": 0x42}));
    assert_eq!(report["contract"]["fixed_inputs"], json!({}));
}

#[test]
fn jit_rules_recheck_published_native_bytes() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixture = root.join("tests/fixtures/xdp/v0.1.3/just_drop");
    let tmp = tempfile::tempdir().unwrap();
    let boundaries = tmp.path().join("boundaries.json");
    // The last EXIT reaches the common epilogue directly. The equal last
    // offsets leave its fragment empty before the epilogue.
    fs::write(&boundaries, "[64, 72, 72]").unwrap();
    let program = fixture.join("images/jit.bin");
    let model = root.join("model/xdp.ir");
    let mut pair = json!({
        "left": {
            "program": fixture.join("objects/just_drop_bpf.o"),
            "model": model,
            "binding": {"isa": "ebpf", "entry": "xdp"}
        },
        "right": {
            "program": program,
            "layout": fixture.join("images/jit.json"),
            "model": model,
            "binding": {"isa": "rv32", "entry": "0"}
        },
        "contract": {"max_packet_length": 0},
        "jit_boundaries": boundaries
    });
    let report = run_pair(pair.clone());
    let rules = &report["jit_steps"]["validation"]["rules"];
    assert_eq!(
        report["jit_steps"]["validation"]["entry"],
        json!({"Ok": null})
    );
    assert_eq!(rules.as_array().unwrap().len(), 2);
    assert_eq!(rules[0]["result"], json!({"Ok": null}));
    assert_eq!(rules[1]["result"], json!({"Ok": null}));

    assert_eq!(report["result"]["verdict"], "equivalent");
    // No loop cuts are needed for just_drop. Supplying the empty cut set
    // still runs the termination/coverage traversal, then JIT composition.
    let ranked = tmp.path().join("ranked.json");
    fs::write(&ranked, r#"{ "cuts": {}, "rank_bounds": [] }"#).unwrap();
    pair["ranked_certificate"] = json!(ranked);
    let composed = run_pair(pair.clone());
    assert_eq!(composed["jit_composition"]["established"], true);
    assert_eq!(composed["result"]["verdict"], "equivalent");

    // Change the immediate in the native return-action definition. The
    // layout and boundary hints still parse but the local register relation fails.
    let mut bytes = fs::read(&program).unwrap();
    bytes[66] ^= 0x10;
    let changed = tmp.path().join("changed.bin");
    fs::write(&changed, bytes).unwrap();
    pair["right"]["program"] = json!(changed);
    let direct = run_pair({
        let mut manifest = pair.clone();
        manifest
            .as_object_mut()
            .unwrap()
            .remove("ranked_certificate");
        manifest
    });
    assert_eq!(direct["result"]["verdict"], "different");
    let report = run_pair(pair);
    assert_eq!(report["jit_composition"]["established"], false);
    assert_eq!(report["result"]["verdict"], "undecided");
    assert_eq!(
        report["jit_steps"]["validation"]["rules"][0]["result"],
        json!({"Err": "countermodel to local eBPF register relation"})
    );
}

#[test]
fn ranked_cli_rejects_missing_progress_and_modified_last_iteration() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tmp = tempfile::tempdir().unwrap();
    let program = tmp.path().join("loop.bin");
    let mutated = tmp.path().join("loop-mutated.bin");
    let layout = tmp.path().join("layout.json");
    let certificate = tmp.path().join("ranked.json");
    let words = [
        0xb4u64,               // w0 = 0
        0x0000_0001_0000_0004, // w0 += 1
        0x0000_0003_fffe_00a6, // Repeat while w0 < 3.
        0x0000_0003_0001_0056, // The return action is assigned only at w0 == 3.
        0x0000_0002_0000_00b4, // w0 = PASS
        0x95,                  // Exit.
    ];
    fs::write(
        &program,
        words
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>(),
    )
    .unwrap();
    let mut changed = words;
    changed[4] = 0x0000_0001_0000_00b4;
    fs::write(
        &mutated,
        changed
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>(),
    )
    .unwrap();
    fs::write(
        &layout,
        json!({
            "schema":"libbpf-mcu.portable-image.v1","program":"loop","mode":"ebpf",
            "base":0,"entry_offset":0,"alignment":8,"maps":[],"fixups":[],
            "regions":[{"name":"xdp","kind":"code","offset":0,"size":48,"alignment":8}]
        })
        .to_string(),
    )
    .unwrap();
    let side = |program| {
        json!({
            "model": root.join("model/xdp.ir"), "program": program, "layout": layout,
            "binding": {"isa":"ebpf","entry":"0"}
        })
    };
    let valid = json!({
        "rank_bounds":[3],
        "cuts":{"8":{
            "invariant":[{"lt":[{"low32":0},{"constant":3}]}],
            "rank":[{"sub":[{"constant":3},{"low32":0}]}]
        }}
    });
    let mut pair = json!({
        "left":side(&program),"right":side(&program),
        "contract":{"max_packet_length":4},"ranked_certificate":certificate
    });
    fs::write(&certificate, valid.to_string()).unwrap();
    assert_eq!(run_pair(pair.clone())["result"]["verdict"], "equivalent");
    let invalid = [
        (json!({"cuts":{},"rank_bounds":[]}), "cycle without a cut"),
        (
            json!({"cuts":{"8":{"invariant":[{"lt":[{"low32":0},{"constant":3}]}],
             "rank":[{"constant":3}]}},"rank_bounds":[3]}),
            "decrease rank",
        ),
        (
            json!({"cuts":{"8":{"invariant":[{"le":[{"constant":1},{"low32":0}]}],
             "rank":[{"constant":3}]}},"rank_bounds":[3]}),
            "establish cut",
        ),
    ];
    for (hint, failure) in invalid {
        fs::write(&certificate, hint.to_string()).unwrap();
        let report = run_pair(pair.clone());
        assert_eq!(report["result"]["verdict"], "undecided");
        assert!(
            report["termination"]["left"]["unavailable"]
                .as_str()
                .unwrap()
                .contains(failure),
            "{report}"
        );
    }
    fs::write(&certificate, valid.to_string()).unwrap();
    pair["right"] = side(&mutated);
    assert_eq!(run_pair(pair.clone())["result"]["verdict"], "undecided");
    pair.as_object_mut().unwrap().remove("ranked_certificate");
    let difference = run_pair(pair);
    assert_eq!(difference["result"]["verdict"], "different");
    assert_eq!(
        difference["result"]["counterexample"]["first_difference"],
        0
    );
}
