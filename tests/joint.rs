//! Run both sides from real ELF bytes through the public comparison API.
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
    write::{Object, Symbol, SymbolSection},
};
use sailspan::whole_model::{
    CompareOptions, FaultPolicy, compare_pair, compare_pair_with_faults, compare_pair_with_options,
};
use serde_json::json;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

fn elf(words: &[u64]) -> Vec<u8> {
    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Bpf, Endianness::Little);
    let text = obj.add_section(vec![], b"xdp".to_vec(), SectionKind::Text);
    for word in words {
        obj.append_section_data(text, &word.to_le_bytes(), 8);
    }
    obj.add_symbol(Symbol {
        name: b"entry".to_vec(),
        value: 0,
        size: words.len() as u64 * 8,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    obj.write().unwrap()
}

#[test]
fn compare_complete_machine_words() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let model = concat!(env!("CARGO_MANIFEST_DIR"), "/model/ebpf-typed-xdp.ir");
    let side =
        |name: &str| json!({"model":model,"program":name,"binding":{"isa":"ebpf","entry":"xdp"}});
    let manifest = root.join("pair.json");
    let mut pair =
        json!({"left":side("a.o"),"right":side("b.o"),"contract":{"max_packet_length":1}});
    // Return 2, with and without an extra internal assignment.
    let ret = 0x0002_0000_00b7;
    fs::write(root.join("a.o"), elf(&[ret, 0x95])).unwrap();
    fs::write(root.join("b.o"), elf(&[0x06b7, ret, 0x95])).unwrap();
    fs::write(&manifest, pair.to_string()).unwrap();
    let report = compare_pair(&manifest, true).unwrap();
    assert_eq!(
        report["result"]["verdict"], "Equivalent",
        "{}",
        report["result"]["obligations"]
    );
    assert_eq!(
        report["expressions"]["left"]["paths"][0]["observations"][0]["kind"],
        "finish"
    );
    assert_eq!(
        report["result"]["queries"]
            .as_array()
            .unwrap()
            .iter()
            .filter(
                |q| q["purpose"].as_str().unwrap().contains("residual") && q["result"] == "unsat"
            )
            .count(),
        2
    );
    // Reading ctx.data remains observable even if its value is discarded.
    fs::write(root.join("b.o"), elf(&[0x1661, ret, 0x95])).unwrap();
    let report = compare_pair(&manifest, false).unwrap();
    let result = &report["result"];
    assert_eq!(result["verdict"], "Different", "{}", result["obligations"]);
    assert_eq!(result["counterexample"]["first_difference"], 0);
    assert_eq!(result["counterexample"]["right"][0]["kind"], "context_read");
    assert_eq!(result["counterexample"]["fresh_model_execution"], true);
    assert!(report.get("expressions").is_none());
    pair["max_steps"] = json!(2);
    fs::write(&manifest, pair.to_string()).unwrap();
    let unknown = compare_pair(&manifest, false).unwrap();
    assert_eq!(unknown["result"]["verdict"], "Unknown");
    assert!(
        unknown["result"]["obligations"][0]["detail"]
            .as_str()
            .unwrap()
            .contains("step budget")
    );
}

#[test]
fn access_width_discriminates_payload_sorts() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let model = concat!(env!("CARGO_MANIFEST_DIR"), "/model/ebpf-typed-xdp.ir");
    let side =
        |name: &str| json!({"model":model,"program":name,"binding":{"isa":"ebpf","entry":"xdp"}});
    // Each side reads ctx[8] once and returns 2. The loaded data is dead,
    // and all bytes are zero, but the access intervals differ.
    for (file, load) in [("byte.o", 0x0008_1671), ("half.o", 0x0008_1669)] {
        fs::write(root.join(file), elf(&[load, 0x0002_0000_00b7, 0x95])).unwrap();
    }
    let manifest = root.join("pair.json");
    fs::write(
        &manifest,
        json!({"left":side("byte.o"),"right":side("half.o"),
        "contract":{"max_packet_length":0,"fixed_inputs":{"ctx_8":0,"ctx_9":0}}})
        .to_string(),
    )
    .unwrap();
    let result = &compare_pair(&manifest, false).unwrap()["result"];
    assert_eq!(result["verdict"], "Different", "{}", result["obligations"]);
    let example = &result["counterexample"];
    assert_eq!(example["fresh_model_execution"], true);
    assert_eq!(example["first_difference"], 0);
    for (side, width) in [("left", "#x01"), ("right", "#x02")] {
        assert_eq!(example[side][0]["kind"], "context_read");
        assert_eq!(example[side][0]["fields"]["width"], width);
    }
}

fn cross(
    words: &[u64],
    rv: &[u8],
    contract: serde_json::Value,
    steps: usize,
    mode: &str,
) -> serde_json::Value {
    cross_policy(words, rv, contract, steps, mode, FaultPolicy::Kind)
}

fn cross_policy(
    words: &[u64],
    rv: &[u8],
    contract: serde_json::Value,
    steps: usize,
    mode: &str,
    policy: FaultPolicy,
) -> serde_json::Value {
    let dir = tempfile::tempdir().unwrap();
    let path = cross_manifest(dir.path(), words, rv, contract, steps, mode);
    compare_pair_with_faults(&path, true, policy).unwrap()
}

fn cross_manifest(
    root: &Path,
    words: &[u64],
    rv: &[u8],
    contract: serde_json::Value,
    steps: usize,
    mode: &str,
) -> PathBuf {
    let models = Path::new(env!("CARGO_MANIFEST_DIR")).join("model");
    let path = root.join("pair.json");
    let pair = json!({
        "left":{"program":"left.o","model":models.join("ebpf-typed-xdp.ir"),
            "binding":{"entry":"xdp","isa":"ebpf"}},
        "right":{"program":"right.bin","model":models.join("rv32-xdp.ir"),
            "binding":{"entry":"0","isa":"rv32","ctx_base":196608,"stack_top":262144}},
        "contract":contract,"max_steps":steps,"observation":mode
    });
    fs::write(root.join("left.o"), elf(words)).unwrap();
    fs::write(root.join("right.bin"), rv).unwrap();
    fs::write(&path, pair.to_string()).unwrap();
    path
}

fn rv32(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn verdict(report: &serde_json::Value, expected: &str) {
    assert_eq!(
        report["result"]["verdict"], expected,
        "{}",
        report["result"]["obligations"]
    );
}

const RET2: u64 = 0x0002_0000_00b7;
const ORDERED: &str = "ordered_trace";

#[test]
fn compressed_returns_and_discarded_context_reads() {
    let domain = json!({"max_packet_length":1});
    // c.li a0,2 and c.jr ra.
    let compressed = [0x09, 0x45, 0x82, 0x80];
    let same = cross(&[RET2, 0x95], &compressed, domain.clone(), 5, ORDERED);
    verdict(&same, "Equivalent");
    // lw t0,0(a0), li a0,2, ret. A dead load still observes the context.
    let read = rv32(&[0x0005_2283, 0x0020_0513, 0x0000_8067]);
    let extra = cross(&[RET2, 0x95], &read, domain.clone(), 5, ORDERED);
    verdict(&extra, "Different");
    let w = &extra["result"]["counterexample"];
    assert_eq!(w["fresh_model_execution"], true);
    assert_eq!(w["first_difference"], 0);
    assert_eq!(w["right"][0]["kind"], "context_read");
    assert_eq!(w["right"][0]["fields"]["value"], "#x00001000");
    verdict(
        &cross(&[0x1661, RET2, 0x95], &read, domain.clone(), 5, ORDERED),
        "Equivalent",
    );
    let pending = cross(&[RET2, 0x95], &read, domain, 2, ORDERED);
    verdict(&pending, "Unknown");
    assert!(
        pending["result"]["obligations"][0]["detail"]
            .as_str()
            .unwrap()
            .contains("budget")
    );
}

#[test]
fn branch_and_branchless_programs_share_the_original_byte() {
    // eBPF branches on ctx[8]. RV32 computes 2 + (ctx[8] != 0) with SLTU.
    let words = [0x0008_1271, RET2, 0x0001_0215, 0x0003_0000_00b7, 0x95];
    let image = rv32(&[0x0085_4283, 0x0050_3533, 0x0025_0513, 0x0000_8067]);
    let report = cross(&words, &image, json!({"max_packet_length":0}), 8, ORDERED);
    verdict(&report, "Equivalent");
    assert_eq!(report["completed_paths"]["left"], 2);
    // Reversing just the source condition preserves its set of actions
    // across inputs, but changes which action follows each byte.
    let mut inverse = words;
    inverse[2] = 0x0001_0255;
    let changed = cross(&inverse, &image, json!({"max_packet_length":0}), 8, ORDERED);
    verdict(&changed, "Different");
    let w = &changed["result"]["counterexample"];
    assert_eq!(w["first_difference"], 1);
    assert_eq!(w["left"][0]["fields"], w["right"][0]["fields"]);
    assert_eq!(w["input"]["ctx_8"], w["left"][0]["fields"]["value"]);
}

#[test]
fn success_and_packet_fault_are_distinct_terminal_words() {
    // Load ctx.data, store 0x33 to the first packet byte, and return 2.
    // The same request faults on a zero-length packet.
    let words = [0x1661, 0x0033_0000_0672, RET2, 0x95];
    let image = rv32(&[
        0x0005_2283,
        0x0330_0313,
        0x0062_8023,
        0x0020_0513,
        0x0000_8067,
    ]);
    let report = cross(&words, &image, json!({"max_packet_length":1}), 8, ORDERED);
    verdict(&report, "Equivalent");
    for side in ["left", "right"] {
        let paths = report["expressions"][side]["paths"].as_array().unwrap();
        let mut words = paths
            .iter()
            .map(|p| {
                p["observations"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|o| o["kind"].as_str().unwrap())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        words.sort();
        assert_eq!(
            words,
            [
                vec!["context_read", "packet_write", "finish"],
                vec!["context_read", "runtime_packet_bounds"]
            ]
        );
    }
}

const DELIVERY: &str = "packet_delivery";
const RESPONSE: &str = "in_place_response";

fn packet_store(byte: u8, offset: u8, action: u8) -> Vec<u8> {
    // lw t0,0(a0), li t1,byte, sb t1,offset(t0), li a0,action, ret
    assert!(offset < 32);
    rv32(&[
        0x0005_2283,
        0x0000_0313 | u32::from(byte) << 20,
        0x0062_8023 | u32::from(offset) << 7,
        0x0000_0513 | u32::from(action) << 20,
        0x0000_8067,
    ])
}

#[test]
fn delivered_bytes_are_recovered_from_the_same_input() {
    let pass = [0x1661, 0x0033_0000_0672, RET2, 0x95];
    let domain =
        json!({"min_packet_length":2,"max_packet_length":2,"fixed_inputs":{"packet_1":74}});
    let report = cross(&pass, &packet_store(0x34, 0, 2), domain, 8, DELIVERY);
    verdict(&report, "Different");
    assert_eq!(report["packet_offsets"], json!([0]));
    let claim = &report["result"]["counterexample"];
    assert_eq!(claim["fresh_model_execution"], true);
    assert_eq!(claim["first_difference"], 0);
    for (side, byte) in [("left", "#x33"), ("right", "#x34")] {
        assert_eq!(report["native_events"][side][0][1]["kind"], "packet_write");
        let event = &claim[side][0];
        assert_eq!(event["kind"], DELIVERY);
        assert_eq!(event["fields"]["packet_0"], byte);
        assert_eq!(event["fields"]["packet_1"], "#x4a");
        assert_eq!(claim["input"]["packet_1"], "#x4a");
    }
}

#[test]
fn dropped_buffer_is_visible_only_to_an_in_place_caller() {
    let drop = [0x1661, 0x0033_0000_0672, 0x0001_0000_00b7, 0x95];
    let image = packet_store(0x34, 0, 1);
    let domain = json!({"min_packet_length":1,"max_packet_length":1});
    verdict(
        &cross(&drop, &image, domain.clone(), 8, DELIVERY),
        "Equivalent",
    );
    let report = cross(&drop, &image, domain, 8, RESPONSE);
    verdict(&report, "Different");
    assert_eq!(
        report["result"]["counterexample"]["right"][0]["kind"],
        RESPONSE
    );
}

#[test]
fn delivery_preserves_faulting_accesses_and_rejects_missing_outcomes() {
    let pass = [0x1661, 0x0033_0000_0672, RET2, 0x95];
    let image = packet_store(0x33, 0, 2);
    let domain = json!({"max_packet_length":1});
    let both = cross(&pass, &image, domain.clone(), 8, DELIVERY);
    verdict(&both, "Equivalent");
    let fault_elsewhere = packet_store(0x33, 1, 2);
    let empty = json!({"max_packet_length":0});
    let by_kind = cross(&pass, &fault_elsewhere, empty.clone(), 8, DELIVERY);
    verdict(&by_kind, "Equivalent");
    assert_eq!(by_kind["fault_policy"], "kind");
    let report = cross_policy(
        &pass,
        &fault_elsewhere,
        empty,
        8,
        DELIVERY,
        FaultPolicy::Access,
    );
    assert_eq!(report["fault_policy"], "access");
    verdict(&report, "Different");
    let claim = &report["result"]["counterexample"];
    for side in ["left", "right"] {
        assert_eq!(claim[side][0]["kind"], "packet_fault");
        assert_eq!(claim[side][0]["fields"]["width"], "#x01");
    }
    assert_ne!(
        claim["left"][0]["fields"]["offset"],
        claim["right"][0]["fields"]["offset"]
    );
    verdict(&cross(&pass, &image, domain, 2, DELIVERY), "Unknown");
}

#[test]
fn ingress_does_not_silently_hide_unclassified_actions() {
    let ret4 = [0x0004_0000_00b7, 0x95];
    let rv = rv32(&[0x0040_0513, 0x0000_8067]);
    let report = cross(&ret4, &rv, json!({"max_packet_length":0}), 4, DELIVERY);
    verdict(&report, "Unknown");
    assert!(
        report["result"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o["detail"]
                .as_str()
                .unwrap()
                .contains("unclassified action"))
    );
}

const INDEPENDENT: &str = "--independent-packet-writes";
const BYTE0: u64 = 0x0033_0000_0672;
const BYTE1: u64 = 0x0044_0001_0672;

fn write_pair(root: &Path, left: &[u64], right: &[u64], mode: &str) -> PathBuf {
    let model = concat!(env!("CARGO_MANIFEST_DIR"), "/model/ebpf-typed-xdp.ir");
    let side = |file: &str, stores: &[u64]| {
        let words = [&[0x1661][..], stores, &[RET2, 0x95]].concat();
        fs::write(root.join(file), elf(&words)).unwrap();
        json!({"model":model,"program":file,"binding":{"isa":"ebpf","entry":"xdp"}})
    };
    let path = root.join("pair.json");
    let pair = json!({"left":side("left.o",left),"right":side("right.o",right),
        "contract":{"min_packet_length":2,"max_packet_length":2},"observation":mode});
    fs::write(&path, pair.to_string()).unwrap();
    path
}

fn independent(path: &Path) -> serde_json::Value {
    compare_pair_with_options(
        path,
        CompareOptions {
            independent_packet_writes: true,
            include_paths: true,
            ..Default::default()
        },
    )
    .unwrap()
}

#[test]
fn independent_writes_require_opt_in_and_keep_native_sites() {
    let dir = tempfile::tempdir().unwrap();
    let path = write_pair(dir.path(), &[BYTE1, BYTE0], &[BYTE0, BYTE1], ORDERED);
    let run = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_sailspan"))
            .arg("compare")
            .arg(&path)
            .args(flags)
            .output()
            .unwrap()
    };
    let cli = |flags: &[&str]| {
        let output = run(flags);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap()
    };
    let strict = cli(&["--expressions"]);
    verdict(&strict, "Different");
    assert!(strict.get("independent_packet_writes").is_none());
    let report = cli(&[INDEPENDENT, "--expressions"]);
    verdict(&report, "Equivalent");
    assert_eq!(report["independent_packet_writes"], true);
    let raw = &report["native_events"]["left"][0];
    assert_eq!(
        *raw,
        strict["expressions"]["left"]["paths"][0]["observations"]
    );
    let projected = &report["expressions"]["left"]["paths"][0]["observations"];
    assert_eq!(*projected, json!([raw[0], raw[2], raw[1], raw[3]]));
    assert_eq!(
        report["result"]["queries"]
            .as_array()
            .unwrap()
            .iter()
            .filter(
                |q| q["purpose"].as_str().unwrap().contains("residual") && q["result"] == "unsat"
            )
            .count(),
        2
    );
    assert!(!run(&[INDEPENDENT, INDEPENDENT]).status.success());
    for mode in [DELIVERY, RESPONSE] {
        let path = write_pair(dir.path(), &[BYTE1, BYTE0], &[BYTE0, BYTE1], mode);
        let declined = independent(&path);
        verdict(&declined, "Unknown");
        assert!(
            declined["result"]["obligations"][0]["detail"]
                .as_str()
                .unwrap()
                .contains("ordered_trace")
        );
    }
}

#[test]
fn independent_writes_reject_symbolic_offsets() {
    let dir = tempfile::tempdir().unwrap();
    // r6 = ctx.data + (ctx[8] & 1). Both possible stores are in bounds.
    let dynamic = [0x0008_1271, 0x0001_0000_0257, 0x260f, BYTE0];
    let path = write_pair(dir.path(), &dynamic, &dynamic, ORDERED);
    let report = independent(&path);
    verdict(&report, "Unknown");
    assert!(
        report["result"]["obligations"][0]["detail"]
            .as_str()
            .unwrap()
            .contains("fixed offset"),
        "{}",
        report["result"]["obligations"]
    );
    assert!(report["result"]["counterexample"].is_null());
}

#[test]
fn independent_writes_keep_overlap_multiplicity_and_read_barriers() {
    let dir = tempfile::tempdir().unwrap();
    // The half-word writes exactly the same byte at offset one as BYTE1.
    let half = 0x4433_0000_066a;
    let read = 0x0008_1271;
    for (left, right) in [
        (&[BYTE1, half][..], &[half, BYTE1][..]),
        (&[BYTE0, BYTE0], &[BYTE0]),
        (&[BYTE1, read, BYTE0], &[BYTE0, read, BYTE1]),
    ] {
        let path = write_pair(dir.path(), left, right, ORDERED);
        let report = independent(&path);
        verdict(&report, "Different");
        assert_eq!(
            report["result"]["counterexample"]["fresh_model_execution"],
            true
        );
    }
}

#[test]
fn independent_writes_preserve_symbolic_data_and_its_input() {
    let dir = tempfile::tempdir().unwrap();
    // Copy ctx[8] into the second byte, before or after writing the first.
    let read = 0x0008_1271;
    let copy = 0x0001_2673;
    let left = [read, copy, BYTE0];
    let same = write_pair(dir.path(), &left, &[read, BYTE0, copy], ORDERED);
    verdict(&independent(&same), "Equivalent");

    let constant = write_pair(dir.path(), &left, &[read, BYTE0, BYTE1], ORDERED);
    let changed = independent(&constant);
    verdict(&changed, "Different");
    let claim = &changed["result"]["counterexample"];
    assert_eq!(claim["fresh_model_execution"], true);
    assert_eq!(claim["first_difference"], 3);
    assert_eq!(claim["left"][3]["fields"]["value"], claim["input"]["ctx_8"]);
    assert_ne!(claim["input"]["ctx_8"], "#x44");
}

#[test]
fn independent_writes_cannot_move_a_store_across_a_fault() {
    let dir = tempfile::tempdir().unwrap();
    let outside = 0x0033_0002_0672;
    let path = write_pair(dir.path(), &[BYTE0, outside], &[outside, BYTE0], ORDERED);
    let report = independent(&path);
    verdict(&report, "Different");
    let claim = &report["result"]["counterexample"];
    assert_eq!(claim["left"][1]["kind"], "packet_write");
    assert_eq!(claim["left"][2]["kind"], "runtime_packet_bounds");
    assert_eq!(claim["right"][1]["kind"], "runtime_packet_bounds");
    assert_eq!(claim["right"].as_array().unwrap().len(), 2);
}

#[test]
fn independent_writes_replay_sorted_prefix_before_a_fault() {
    let dir = tempfile::tempdir().unwrap();
    // eBPF writes byte 1 then byte 0. RV32 stores in ascending order.
    // Both attempt a third store outside the two-byte packet.
    let words = [0x1661, BYTE1, BYTE0, 0x0033_0002_0672, RET2, 0x95];
    for (offset, expected) in [(2, "Equivalent"), (3, "Different")] {
        let image = rv32(&[
            0x0005_2283,
            0x0330_0313,
            0x0062_8023,
            0x0440_0313,
            0x0062_80a3,
            0x0062_8023 | (offset << 7),
            0x0020_0513,
            0x0000_8067,
        ]);
        let path = cross_manifest(
            dir.path(),
            &words,
            &image,
            json!({"min_packet_length":2,"max_packet_length":2}),
            10,
            ORDERED,
        );
        let report = independent(&path);
        verdict(&report, expected);
        if expected == "Different" {
            let claim = &report["result"]["counterexample"];
            assert_eq!(claim["fresh_model_execution"], true);
            assert_eq!(claim["first_difference"], 3);
            for side in ["left", "right"] {
                assert_eq!(claim[side][3]["kind"], "runtime_packet_bounds");
                assert_eq!(claim[side][1]["fields"]["value"], "#x33");
                assert_eq!(claim[side][2]["fields"]["value"], "#x44");
            }
        }
    }
}
