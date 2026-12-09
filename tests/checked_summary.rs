use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

#[test]
fn summary_binds_source_bytes_and_rejects_a_changed_action() {
    let dir = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let elf = root.join("tests/fixtures/xdp/v0.1.3/just_drop/objects/just_drop_bpf.o");
    let side = json!({"binding":{"entry":"xdp","isa":"ebpf"}, "program":elf,
        "model":root.join("model/ebpf-xdp.ir")});
    let manifest = dir.path().join("pair.json");
    fs::write(
        &manifest,
        json!({"left":side, "right":side,
        "observation":"packet_delivery","contract":{"max_packet_length":1518}})
        .to_string(),
    )
    .unwrap();
    let program = env!("CARGO_BIN_EXE_sailspan");
    let output = Command::new(program)
        .arg("summarize")
        .arg(&manifest)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut receipt: Value = serde_json::from_slice(&output.stdout).unwrap();
    let bytes = fs::read(&elf).unwrap();
    let offsets = &receipt["sides"][0]["file_offsets"];
    for (index, expected) in [[0xb4, 0, 0, 0, 1, 0, 0, 0], [0x95, 0, 0, 0, 0, 0, 0, 0]]
        .iter()
        .enumerate()
    {
        let at = offsets[index].as_u64().unwrap() as usize;
        assert_eq!(&bytes[at..at + 8], expected);
    }
    assert_eq!(receipt["sides"][0]["claim"]["action"], 1);
    // Both release domains instantiate the same symbolic theorem.
    let mut shorter: Value = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
    shorter["contract"]["max_packet_length"] = 64.into();
    fs::write(&manifest, shorter.to_string()).unwrap();
    let other = Command::new(program)
        .arg("summarize")
        .arg(&manifest)
        .output()
        .unwrap();
    assert!(other.status.success());
    assert_eq!(
        serde_json::from_slice::<Value>(&other.stdout).unwrap(),
        receipt
    );
    let stored_image = dir.path().join("drop.o");
    fs::copy(&elf, &stored_image).unwrap();
    shorter["left"]["program"] = "drop.o".into();
    fs::write(&manifest, shorter.to_string()).unwrap();
    let relocated = Command::new(program)
        .arg("summarize")
        .arg(&manifest)
        .output()
        .unwrap();
    assert!(relocated.status.success());
    assert_eq!(
        serde_json::from_slice::<Value>(&relocated.stdout).unwrap(),
        receipt
    );
    receipt["sides"][0]["claim"]["action"] = 2.into();
    let saved = dir.path().join("summary.json");
    fs::write(&saved, receipt.to_string()).unwrap();
    let failure = Command::new(program)
        .arg("verify")
        .arg(&manifest)
        .arg("--check-summary")
        .arg(saved)
        .args([".", "."])
        .output()
        .unwrap();
    assert!(!failure.status.success());
    assert!(String::from_utf8_lossy(&failure.stderr).contains("summary differs"));
    shorter["contract"]["fixed_inputs"] = json!({"unknown_logical_field":1});
    fs::write(&manifest, shorter.to_string()).unwrap();
    let invalid = Command::new(program)
        .arg("summarize")
        .arg(&manifest)
        .output()
        .unwrap();
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("unknown logical input"));
    shorter["contract"]["fixed_inputs"] = json!({});
    shorter["contract"]["min_packet_length"] = 65.into();
    fs::write(&manifest, shorter.to_string()).unwrap();
    let empty = Command::new(program)
        .arg("summarize")
        .arg(&manifest)
        .output()
        .unwrap();
    assert!(!empty.status.success());
}

#[test]
fn loop_summary_binds_the_real_backedge_target() {
    use object::{Architecture, BinaryFormat, Endianness, SectionKind, write::Object};
    let dir = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let make_elf = |offset: u8| {
        let mut elf = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
        let section = elf.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
        elf.append_section_data(
            section,
            &[
                0x07, 0, 0, 0, 1, 0, 0, 0, 0x55, 0, offset, 0xff, 5, 0, 0, 0, 0x95, 0, 0, 0, 0, 0,
                0, 0,
            ],
            8,
        );
        elf.write().unwrap()
    };
    let image = dir.path().join("loop.o");
    let manifest = dir.path().join("pair.json");
    let side = json!({"binding":{"entry":"xdp","isa":"ebpf"}, "program":"loop.o",
        "model":root.join("model/ebpf-xdp.ir")});
    fs::write(
        &manifest,
        json!({"left":side, "right":side,
        "observation":"packet_delivery","contract":{"max_packet_length":1518}})
        .to_string(),
    )
    .unwrap();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .arg("summarize")
            .arg(&manifest)
            .output()
            .unwrap()
    };
    fs::write(&image, make_elf(0xfe)).unwrap();
    let ok = run();
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let summary: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(
        summary["sides"][0]["claim"],
        json!({"rule":"first_fallthrough","increment":1,"stop_value":5,"backedges":{"subtract_r0_from":4,"modulus_bits":64}})
    );
    fs::write(image, make_elf(0xff)).unwrap(); // -1 branches to jne itself.
    assert!(!run().status.success());
}

#[test]
#[ignore = "requires the reconstructed release, pinned Rocq support and generated Sail sources"]
fn release_drop_has_a_complete_kernel_checked_verdict() {
    let required = |key| std::env::var_os(key).unwrap_or_else(|| panic!("set {key}"));
    let pair = Path::new(&required("SAILSPAN_RELEASE_DIR")).join("just_drop-ebpf.pair.json");
    let cli = env!("CARGO_BIN_EXE_sailspan");
    let summary = Command::new(cli)
        .arg("summarize")
        .arg(&pair)
        .output()
        .unwrap();
    assert!(
        summary.status.success(),
        "{}",
        String::from_utf8_lossy(&summary.stderr)
    );
    let receipt: Value = serde_json::from_slice(&summary.stdout).unwrap();
    for (side, expected) in receipt["sides"].as_array().unwrap().iter().zip([
        "74996f5a3c1b09ae65d269f9429f1091aba4a80dc7bf72463cfd8458a76d229e",
        "b30cf65b7e0fa9c76814028c8d2f39f93b3e66144a9ed2a7c6c74fd005ca41d6",
    ]) {
        assert_eq!(side["binding"]["program_sha256"], expected);
    }
    let dir = tempfile::tempdir().unwrap();
    let saved = dir.path().join("summary.json");
    fs::write(&saved, summary.stdout).unwrap();
    let output = Command::new(cli)
        .arg("verify")
        .arg(pair)
        .arg("--check-summary")
        .arg(saved)
        .arg(required("SAILSPAN_ROCQ_SUPPORT"))
        .arg(required("SAILSPAN_ROCQ_GENERATED"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let checked: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        checked["instantiation"]["contract"]["max_packet_length"],
        1518
    );
    assert_eq!(checked["instantiation"]["contract"]["min_packet_length"], 0);
    assert_eq!(checked["certification"]["kind"], "whole_program_rocq");
    assert_eq!(
        checked["result"],
        json!({"verdict":"equivalent", "obligations":[]})
    );
}
