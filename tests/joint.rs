//! Run both sides from real ELF bytes through the public comparison API.
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
    write::{Object, Symbol, SymbolSection},
};
use sailspan::whole_model::compare_pair;
use serde_json::json;
use std::fs;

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
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let models = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("model");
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
    compare_pair(&path, true).unwrap()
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
