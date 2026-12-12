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
