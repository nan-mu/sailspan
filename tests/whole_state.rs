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

fn helper_frame_object(key: i32, fifth: i32, helper: i32) -> Vec<u8> {
    use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};
    let instructions: [(u8, u8, i16, i32); 14] = [
        (0x72, 10, -1, 0xa5), // Outer frame marker.
        (0x85, 0x10, 0, 2),   // Local call to instruction 4.
        (0xb7, 0, 0, 2),
        (0x95, 0, 0, 0),
        (0x62, 10, -4, key),
        (0xb7, 1, 0, 0x6000),
        (0xbf, 0xa2, 0, 0), // R2 = R10 - 4.
        (0x07, 2, 0, -4),
        (0xb7, 3, 0, 33),
        (0xb7, 4, 0, 44),
        (0xb7, 5, 0, fifth),
        (0x85, 0, 0, helper),
        (0x72, 10, -4, 0x55), // Write after the helper must preserve its snapshot.
        (0x95, 0, 0, 0),
    ];
    let mut bytes = Vec::new();
    for (opcode, registers, displacement, immediate) in instructions {
        bytes.extend([opcode, registers]);
        bytes.extend(displacement.to_le_bytes());
        bytes.extend(immediate.to_le_bytes());
    }
    let mut object = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let section = object.add_section(Vec::new(), b"xdp".to_vec(), SectionKind::Text);
    object.append_section_data(section, &bytes, 8);
    object.write().unwrap()
}

#[test]
fn helper_site_uses_current_frame_and_all_five_slots() {
    use sailspan::whole_model::{self, Binding, Isa, Limits, MapBinding, MapContract, MapKind};
    let mut binding = Binding::new(Isa::Ebpf, "xdp".into());
    binding.map = Some(MapBinding {
        symbol: None,
        handle: 0x6000,
        values_base: 0x8000,
    });
    let limits = Limits {
        packet_capacity: 0,
        map: Some(MapContract {
            id: 7,
            kind: MapKind::Array,
            entries: 2,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let ir = fs::read_to_string(model()).unwrap();
    let run = |key, fifth, helper| {
        whole_model::execute(
            &ir,
            &helper_frame_object(key, fifth, helper),
            &binding,
            &limits,
            None,
        )
        .unwrap()
    };
    for (key, fifth) in [(0, 55), (1, 99)] {
        let execution = run(key, fifth, 1);
        assert!(
            execution.obligations.is_empty(),
            "{:?}",
            execution.obligations
        );
        let path = &execution.paths[0];
        let [call] = path.helper_calls.as_slice() else {
            panic!("expected one helper")
        };
        assert_eq!((call.id, call.arg_width), (1, 64));
        assert_eq!((call.frame_base, call.frame_top), (0x3c00, 0x3e00));
        assert_eq!(call.frame_bytes.len(), 512);
        assert_eq!(
            &call.frame_bytes[508..],
            &[
                format!("#x{key:02x}"),
                "#x00".into(),
                "#x00".into(),
                "#x00".into()
            ]
        );
        assert_eq!(
            call.arguments,
            [
                "#x0000000000006000".to_string(),
                "#x0000000000003dfc".into(),
                "#x0000000000000021".into(),
                "#x000000000000002c".into(),
                format!("#x{fifth:016x}")
            ]
        );
        assert_eq!(path.observations[1].fields["key"], format!("#x{key:08x}"));
    }
    let unknown = run(0, 55, 42);
    assert!(unknown.paths.is_empty());
    assert!(
        unknown
            .obligations
            .iter()
            .any(|issue| issue.detail.contains("unsupported Sail operation"))
    );
}

#[test]
fn native_helper_site_captures_live_ilp32_slots_and_stack() {
    use sailspan::whole_model::{self, Binding, Isa, Limits, MapBinding, MapContract, MapKind};
    let addi = |dst: u32, src: u32, imm: i32| {
        ((imm as u32 & 0xfff) << 20) | (src << 15) | (dst << 7) | 0x13
    };
    let instructions = [
        addi(6, 1, 0), // Save the entry continuation.
        addi(2, 2, -16),
        addi(7, 0, 1),
        0x00712023, // sw t2, 0(sp)
        addi(10, 0, 1),
        0x000075b7, // lui a1, 0x7
        addi(12, 2, 0),
        addi(13, 0, 33),
        addi(14, 0, 44),
        addi(15, 0, -1),
        0x000052b7, // lui t0, 0x5
        0x000280e7, // jalr ra, 0(t0)
        addi(10, 0, 2),
        0x00030067, // jalr zero, 0(t1)
    ];
    let machine: Vec<_> = instructions
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.lookup_target = Some(0x5000);
    binding.map = Some(MapBinding {
        symbol: None,
        handle: 0x7000,
        values_base: 0x9000,
    });
    let limits = Limits {
        packet_capacity: 0,
        map: Some(MapContract {
            id: 7,
            kind: MapKind::Array,
            entries: 2,
            value_bytes: 4,
        }),
        ..Limits::default()
    };
    let ir = fs::read_to_string(model()).unwrap();
    let execution = whole_model::execute(&ir, &machine, &binding, &limits, None).unwrap();
    assert!(
        execution.obligations.is_empty(),
        "{:?}",
        execution.obligations
    );
    let [call] = execution.paths[0].helper_calls.as_slice() else {
        panic!("expected one helper")
    };
    assert_eq!((call.id, call.arg_width), (1, 32));
    assert_eq!((call.frame_base, call.frame_top), (0x3ff0, 0x4000));
    assert_eq!(call.frame_bytes.len(), 16);
    assert_eq!(&call.frame_bytes[..4], &["#x01", "#x00", "#x00", "#x00"]);
    assert_eq!(
        call.arguments,
        [
            "#x0000000000007000",
            "#x0000000000003ff0",
            "#x0000000000000021",
            "#x000000000000002c",
            "#x00000000ffffffff",
        ]
    );
}

#[test]
fn replay_and_certificate_reject_a_changed_helper_snapshot() {
    let dir = tempfile::tempdir().unwrap();
    let manifest = dir.path().join("pair.json");
    let report = dir.path().join("report.json");
    fs::write(&manifest, json!({
        "left": ebpf("pass", true),
        "right": ebpf("helper_pass", true),
        "contract":{"max_packet_length":2,"map":{"id":7,"kind":"array","value_bytes":4,"entries":2}}
    }).to_string()).unwrap();
    let run = |operation: &str| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_sailspan"));
        command.arg(operation).arg(&manifest);
        if operation != "verify" {
            command.arg(&report);
        }
        command.output().unwrap()
    };
    let verified = run("verify");
    assert!(verified.status.success());
    let mut evidence: Value = serde_json::from_slice(&verified.stdout).unwrap();
    assert_eq!(evidence["result"]["verdict"], "different");
    fs::write(&report, evidence.to_string()).unwrap();
    for operation in ["replay", "check-certificate"] {
        let checked = run(operation);
        assert!(checked.status.success(), "{:?}", checked);
    }

    // A fifth argument or saved byte does not enter map lookup equivalence.
    // Altering either in the archived evidence must still fail authentication.
    for (field, index) in [("arguments", 4), ("frame_bytes", 511)] {
        let call = &mut evidence["helper_call_sites"]["right"][0]["calls"][0];
        let original = call[field][index].take();
        call[field][index] = if field == "arguments" {
            json!("#x0000000077777777")
        } else {
            json!("#x77")
        };
        fs::write(&report, evidence.to_string()).unwrap();
        for operation in ["replay", "check-certificate"] {
            let checked = run(operation);
            assert!(!checked.status.success(), "{operation} accepted {field}");
            assert!(String::from_utf8_lossy(&checked.stderr).contains("helper call sites differ"));
        }
        evidence["helper_call_sites"]["right"][0]["calls"][0][field][index] = original;
    }
}
