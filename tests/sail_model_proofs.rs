//! The default test checks the inputs to the hand translation without a
//! Sail or Rocq installation. Run the kernel audit with `-- --ignored`.
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

fn read(path: &str) -> String {
    fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(path))
        .unwrap_or_else(|err| panic!("{path}: {err}"))
}

fn contains(path: &str, clauses: &[&str]) {
    let text = read(path).split_whitespace().collect::<Vec<_>>().join(" ");
    for clause in clauses {
        assert!(
            text.contains(clause),
            "{path} no longer contains {clause:?}"
        );
    }
}

fn proof_sources(dir: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if entry.file_type().unwrap().is_dir() {
            proof_sources(&path, files);
        } else if path.extension().is_some_and(|ext| ext == "v") {
            files.push(path);
        }
    }
}

// Rocq comments can nest and span lines. Keep line numbers and token
// boundaries intact so an inline tactic cannot hide behind a comment.
fn uncomment(source: &str) -> String {
    let mut chars = source.chars().peekable();
    let mut depth = 0;
    let mut result = String::new();
    let mut quoted = false;
    while let Some(c) = chars.next() {
        if c == '"' {
            quoted = !quoted;
        }
        if !quoted && c == '(' && chars.next_if_eq(&'*').is_some() {
            depth += 1;
            result.push(' ');
        } else if !quoted && depth > 0 && c == '*' && chars.next_if_eq(&')').is_some() {
            depth -= 1;
        } else if depth == 0 || c == '\n' {
            result.push(c);
        }
    }
    assert_eq!(depth, 0, "unterminated Rocq comment");
    result
}

#[test]
fn closed_proofs_have_no_escape_tokens() {
    const FORBIDDEN: &[&str] = &[
        "Admitted",
        "admit",
        "Axiom",
        "Axioms",
        "Parameter",
        "Parameters",
        "Conjecture",
        "Conjectures",
        "Abort",
        "Give_up",
    ];
    assert_eq!(uncomment("a(* outer (* inner *)\n*)b"), "a  \nb");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("proof");
    let mut files = vec![];
    for group in ["stage1", "stage2", "sail-model", "end-to-end"] {
        let before = files.len();
        proof_sources(&root.join(group), &mut files);
        assert!(files.len() > before, "empty proof group {group}");
    }
    files.sort();
    let mut escapes = vec![];
    for file in &files {
        let source = fs::read_to_string(file).unwrap();
        for (line, text) in uncomment(&source).lines().enumerate() {
            for token in text.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'') {
                if FORBIDDEN.contains(&token) {
                    escapes.push(format!("{}:{} {token}", file.display(), line + 1));
                }
            }
        }
    }
    println!(
        "{} Rocq sources, {} escape tokens",
        files.len(),
        escapes.len()
    );
    assert!(escapes.is_empty(), "{}", escapes.join("\n"));
}

#[test]
fn pinned_sail_inputs_and_platform_contract() {
    let pins = [
        (
            "ebpf-adapter",
            "4973929324bdba97ef965d7e3fa7a936b674d1ed694811681396c304e5a5d170",
        ),
        (
            "ebpf-bridge",
            "77997c8e271523dea6710f15f87cd71dd3253f1531deeeb68901ee0cdc70618a",
        ),
        (
            "ebpf-environment",
            "d8d3e39f14fe636fea02d957ce04c1a50e107c8200fbc3dfe6b107da06d53e04",
        ),
        (
            "rv32-adapter",
            "e789c49f2eec15e2718aa4b27c71acf5c1f4dd4105c267d83e2a527f4cdcf6ab",
        ),
        (
            "rv32-bridge",
            "a88ea14da39d5eaa3d4d63c077ec4c46124afa0e218f7e9f176a7cc4b312e7db",
        ),
        (
            "rv32-memory",
            "903f987b872da7e3dfdf3e49f68a302d2fe031b5cce1780bde6746d2e6ae8bed",
        ),
        (
            "xdp-decode",
            "f8290f474001aad5ab6d9ed753aa716d968e5b3afbf73248ef5b1c227cab6f85",
        ),
        (
            "xdp-environment",
            "d79c015d9f85e66ac7ceeccf391b55307fb6093f30ddbc6f8825c29cc8ebcba4",
        ),
        (
            "xdp-hash",
            "51eed0b0f811fb99f0e02d34e2938152ef5c46cc11278e36d4e89388eaafd55f",
        ),
    ];
    for (name, digest) in pins {
        let path = format!("model/upstream/{name}.sail");
        assert_eq!(
            hex::encode(Sha256::digest(read(&path).as_bytes())),
            digest,
            "review the Rocq translation and line map for {path}"
        );
    }

    contains(
        "model/README.md",
        &[
            "at most 8258",
            "Offsets 0 and 4 of the 16-byte context",
            "32-bit keys, 4- or 8-byte values and 1 to 256 slots",
        ],
    );
    contains(
        "model/upstream/xdp-environment.sail",
        &[
            "xdp_packet : vector(8258, bits(8))",
            "xdp_map_keys : vector(256,bits(32))",
            "xdp_map_values : vector(256,bits(64))",
            "xdp_map_is_array : bool",
            "if unsigned(m) < 2048",
            "xdp_map_values_base + (zero_extend(key) << 3)",
        ],
    );
    contains(
        "model/upstream/xdp-hash.sail",
        &[
            "foreach (i from 0 to 255)",
            "if found == 0b1 then xdp_map_values_base + zero_extend(slot @ 0b000)",
        ],
    );
    // The adapters return a raw action. Only the Rocq vocabulary names it.
    contains(
        "model/upstream/ebpf-adapter.sail",
        &[
            "xdp_action = zero_extend(r0[31..0])",
            "ebpf_dirty_gprs = (ebpf_dirty_gprs & 0x03c0) | 0x003e",
        ],
    );
    contains(
        "model/upstream/rv32-adapter.sail",
        &[
            "xdp_action = zero_extend(X(Regno(10)))",
            "if width == 2 | width == 4",
            "if target == 0x00000000fffffffe",
        ],
    );
    contains(
        "model/upstream/rv32-memory.sail",
        &[
            "if width < 1 | width > 8",
            "rv32_request_mask : bits(8)",
            "truncate(rv32_request_data,8 * width)",
        ],
    );
    contains(
        "src/whole_model/ebpf.rs",
        &["1 => MapKind::Hash", "2 => MapKind::Array"],
    );
    contains(
        "src/whole_model/maps.rs",
        &["const SLOTS: usize = 256", "const STRIDE: u64 = 8"],
    );
    contains(
        "proof/sail-model/XdpSail.v",
        &[
            "XDP_ABORTED => 0 | XDP_DROP => 1 | XDP_PASS => 2 | XDP_TX => 3 | XDP_REDIRECT => 4",
            "u64 (base + i * 8)",
            "4096 <= packet_extent l <= 8258",
            "map_entries t <= 256",
            "value_width l = 4 \\/ value_width l = 8",
        ],
    );
    contains(
        "proof/sail-model/Rv32Sail.v",
        &[
            "R.mkPmaRegion 0 (2 ^ 32)",
            "match N.to_nat (R.let_pmp_count (lets hw)) with | O => true",
        ],
    );
    let profile: serde_json::Value =
        serde_json::from_str(&read("model/upstream/rv32-xdp.json")).unwrap();
    assert_eq!(profile["base"]["xlen"], 32);
    assert_eq!(profile["memory"]["pmp"]["count"], 16);
    let first = &profile["memory"]["regions"][0];
    assert_eq!(first["base"]["value"], "0x0");
    assert_eq!(first["size"]["value"], "0x100000000");
}

#[test]
#[ignore = "requires Rocq and Stdlib"]
fn sail_model_kernel_and_assumptions() {
    let status = Command::new("./proof/sail-model/check.sh")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .status()
        .expect("start the isolated Rocq checker");
    assert!(status.success(), "Rocq checker exited with {status}");
}
