//! Fixed-image replays. The parent package runs the real producer. The
//! standalone package exercises the exact same bytes without building Isla.
use super::*;
use serde_json::{Value, json};
use std::fs;

struct Export {
    name: &'static str,
    left: &'static str,
    right: &'static str,
    mode: Mode,
    pin: &'static str,
}

const STRICT: Export = Export {
    name: "firewall-jit",
    left: "firewall-ebpf",
    right: "firewall-jit",
    mode: Strict,
    pin: "e4f564fb320a3ee534f432432f4498346d11b4ae731edeed6799f0e9b9fb8570",
};
const ISOLATED: Export = Export {
    name: "firewall-jit-isolated",
    mode: Isolated,
    pin: "14dde264b18f8acbaeee936628f843fc2fb1642f24b8c3c44781d1e1f674d780",
    ..STRICT
};
const OFFSET: Export = Export {
    name: "offset77",
    left: "case_mark-ebpf",
    right: "case_swap-jit",
    mode: Strict,
    pin: "e15b399da8d81e53a61826ac06b4ab91fa0784dc57bd9d2222424dcbc821f2dd",
};

fn replay(name: &str) -> PathBuf {
    proof_dir().join(format!("fixtures/replays/{name}.json"))
}

fn producer() -> Option<Command> {
    let bin = option_env!("CARGO_BIN_EXE_sailspan");
    assert_eq!(bin.is_some(), env!("CARGO_PKG_NAME") == "sailspan");
    bin.map(|exe| {
        let mut cmd = Command::new(exe);
        cmd.arg("export-cert");
        cmd
    })
}

impl Export {
    fn bytes(&self) -> Vec<u8> {
        let fixture = fs::read(proof_dir().join(format!("fixtures/{}.json", self.name))).unwrap();
        let Some(mut cmd) = producer() else {
            return fixture;
        };
        cmd.arg(replay(self.left)).arg(replay(self.right));
        if self.mode == Isolated {
            cmd.arg("--isolated-map");
        }
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, fixture, "stale {} export", self.name);
        out.stdout
    }

    fn checked(&self) -> Certificate {
        check_json(self.mode, &self.bytes(), Some(self.pin)).unwrap()
    }
}

pub(super) fn production() -> [(&'static str, Mode, Certificate); 3] {
    [STRICT, ISOLATED, OFFSET].map(|spec| (spec.name, spec.mode, spec.checked()))
}

#[test]
fn pinned_json_exports_and_recomputed_digest() {
    for spec in [STRICT, ISOLATED, OFFSET] {
        let bytes = spec.bytes();
        let c = check_json(spec.mode, &bytes, Some(spec.pin)).unwrap();
        assert_eq!(export_json(spec.mode, c).unwrap(), bytes.trim_ascii_end());
        assert!(check_json(spec.mode, &bytes, Some("other")).is_err());
        let other = if spec.mode == Strict {
            Isolated
        } else {
            Strict
        };
        assert!(check_json(other, &bytes, None).is_err());
        for path in [
            "/certificate/lhs/0/0/pc",
            "/certificate/assignment/ctx_extra/7",
        ] {
            let mut json: Value = serde_json::from_slice(&bytes).unwrap();
            let field = json.pointer_mut(path).unwrap();
            *field = json!(field.as_u64().unwrap() ^ 1);
            assert!(check_json(spec.mode, &serde_json::to_vec(&json).unwrap(), None).is_err());
        }
    }
}

#[test]
fn producer_refuses_mixed_inputs_partial_words_and_invalid_accesses() {
    if producer().is_none() {
        return; // The separate checker manifest has no producer binary.
    }
    let temp = tempfile::tempdir().unwrap();
    let file = temp.path().join("changed.json");
    let original: Value = serde_json::from_slice(&fs::read(replay(STRICT.right)).unwrap()).unwrap();
    for (i, mutate) in [
        (|v: &mut Value| v["paths"][0]["inputs"]["ctx_15"] = json!(256)) as fn(&mut Value),
        |v| v["paths"][0]["events"][10]["site"]["pc"] = json!(433),
        |v| v["paths"][0]["events"][11]["fields"]["value"] = json!(0),
        |v| v["paths"][0]["events"][12]["fields"]["map_id"] = json!(13),
        |v| v["paths"][0]["events"][13]["fields"]["value"] = json!(42),
        |v| v["paths"][0]["events"][13]["fields"]["offset"] = json!(u64::MAX),
        |v| v["paths"][0]["events"][13]["fields"]["width"] = json!(0),
        |v| v["paths"][0]["events"][13]["site"]["kind"] = json!("unknown"),
        |v| v["paths"][0]["events"][13]["fields"]["other"] = json!(0),
        |v| {
            v["paths"][0]["events"].as_array_mut().unwrap().pop();
        },
        |v| v["paths"] = json!([v["paths"][0], v["paths"][0]]),
        |v| v["packet_base"] = json!(u32::MAX),
        |v| v["map"]["id"] = json!(13),
    ]
    .into_iter()
    .enumerate()
    {
        let mut bad = original.clone();
        mutate(&mut bad);
        fs::write(&file, serde_json::to_vec(&bad).unwrap()).unwrap();
        let out = producer()
            .unwrap()
            .arg(replay(STRICT.left))
            .arg(&file)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "mutation {i}");
        assert!(
            out.stdout.is_empty() && !out.stderr.is_empty(),
            "mutation {i}"
        );
    }
    let out = producer()
        .unwrap()
        .arg(replay(STRICT.left))
        .arg(replay(STRICT.right))
        .args(["--isolated-map", "--isolated-map"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
}

#[test]
fn synthetic_changes_to_replays_produce_label_and_slot_witnesses() {
    if producer().is_none() {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let file = temp.path().join("changed.json");
    let source = replay(STRICT.left);
    let original: Value = serde_json::from_slice(&fs::read(&source).unwrap()).unwrap();
    let changed = |index: usize, field: &str, value: u64| {
        let mut modified = original.clone();
        modified["paths"][0]["events"][index]["fields"][field] = json!(value);
        fs::write(&file, serde_json::to_vec(&modified).unwrap()).unwrap();
        let out = producer()
            .unwrap()
            .arg(&source)
            .arg(&file)
            .arg("--isolated-map")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        check_json(Isolated, &out.stdout, None).unwrap().verdict
    };
    assert_eq!(
        changed(7, "value", 0xdab6_a863),
        different(Witness::Byte {
            index: 3,
            region: Region::Slot(Key {
                map_id: 12,
                key: 180893055
            }),
            offset: 0,
            left: 0x62,
            right: 0x63
        })
    );
    let label = |action| Label {
        ordinal: 0,
        event: Finish { action },
    };
    assert_eq!(
        changed(8, "action", 2),
        different(Witness::Barrier {
            index: 3,
            left: label(1),
            right: label(2)
        })
    );
}

#[test]
fn replay_images_and_every_exported_site_match_the_stage_one_inventory() {
    let inventory: Value =
        serde_json::from_str(include_str!("../../tools/qemu/results/leaf-report.json")).unwrap();
    let manifest = include_str!("../../docs/stage1-observations/inputs.csv");
    let sites = include_str!("../../docs/stage1-observations/sites.csv");
    for spec in [STRICT, OFFSET] {
        let c = spec.checked();
        for (image, word) in [(spec.left, &c.lhs[0]), (spec.right, &c.rhs[0])] {
            let source: Value = serde_json::from_slice(&fs::read(replay(image)).unwrap()).unwrap();
            let pinned = inventory["images"]
                .as_array()
                .unwrap()
                .iter()
                .find(|i| i["pair"] == image)
                .unwrap();
            assert_eq!(source["image"], pinned["image"]);
            let (program, mode) = image.split_once('-').unwrap();
            let binding = manifest
                .lines()
                .map(|line| line.split(',').collect::<Vec<_>>())
                .find(|row| row[0] == program && row[1] == mode)
                .unwrap();
            assert_eq!(source["image"], binding[4]);
            assert_eq!(source["layout"], binding[5]);
            // Only the leading columns precede the quoted disassembly.
            let rows: Vec<_> = sites
                .lines()
                .map(|l| l.splitn(11, ',').collect::<Vec<_>>())
                .filter(|r| r[0] == program && r[1] == mode)
                .collect();
            assert_eq!(rows.len(), word.len(), "{image}");
            for (x, row) in word.iter().zip(rows) {
                let e = serde_json::to_value(&x.event).unwrap();
                assert_eq!(e["kind"], row[4], "{image} PC {}", x.pc);
                assert_eq!(x.pc.to_string(), row[5], "{image}");
                assert_eq!(x.ordinal.to_string(), row[7], "{image}");
                assert_eq!(e["offset"].as_u64(), row[8].parse().ok(), "{image}");
                assert_eq!(
                    e["bytes"].as_array().map(Vec::len),
                    row[9].parse().ok(),
                    "{image}"
                );
            }
        }
    }
}

#[test]
fn firewall_hit_preserves_the_measured_key_accesses_and_two_policies() {
    let mut c = STRICT.checked();
    assert_eq!(c.verdict, different(Witness::Count { left: 6, right: 12 }));
    let key = Key {
        map_id: 12,
        key: 180893055,
    };
    assert_eq!(&c.assignment.entry.packet[26..30], &key.key.to_le_bytes());
    assert_eq!(c.assignment.entry.table.len(), 125);
    let mut reads = vec![];
    let mut writes = vec![];
    for x in &c.rhs[0] {
        match &x.event {
            MapRead { key: k, bytes, .. } if k == &key => reads.push((x.pc, bytes[0])),
            MapWrite { key: k, bytes, .. } if k == &key => writes.push((x.pc, bytes[0])),
            _ => {}
        }
    }
    assert_eq!(reads, [(500, 0x61), (508, 0xa8), (520, 0xb6), (532, 0xda)]);
    assert_eq!(writes, [(568, 0x62), (580, 0xa8), (592, 0xb6), (604, 0xda)]);
    c.verdict = Claim::Equivalent {};
    assert_eq!(c, ISOLATED.checked());
    assert!(!cert_check(Strict, &c));
}

#[test]
fn case_mark_case_swap_pins_both_values_and_the_offset() {
    let mut c = OFFSET.checked();
    let p = &c.assignment.entry.packet;
    // case_mark.c / case_swap.c: all header guards, including JTX1 and
    // the zero version/marker. A PASS packet cannot serve as this TX case.
    assert_eq!(p.len(), 82);
    assert_eq!(&p[12..15], &[8, 0, 0x45]);
    assert_eq!(&p[16..18], &68u16.to_be_bytes());
    assert_eq!(u16::from_be_bytes([p[20], p[21]]) & 0x3fff, 0);
    assert_eq!(p[23], 17);
    assert_eq!(&p[36..40], &[0x1f, 0x90, 0, 48]);
    assert_eq!(&p[42..50], b"JTX1\x01\0\0\x20");
    assert_eq!(&p[74..78], &[0; 4]);
    assert_eq!(
        c.verdict,
        different(Witness::Byte {
            index: 0,
            region: Region::Packet,
            offset: 77,
            left: 1,
            right: 2
        })
    );
    for (word, marker) in [(&c.lhs[0], 1), (&c.rhs[0], 2)] {
        assert_eq!(word.last().unwrap().event, Finish { action: 3 });
        let mut after = p.clone();
        let mut offsets = vec![];
        for x in word {
            if let PacketWrite { offset, bytes } = &x.event {
                offsets.extend(*offset..offset + bytes.len());
                after[*offset..offset + bytes.len()].copy_from_slice(bytes);
            }
        }
        offsets.sort_unstable();
        assert_eq!(
            offsets,
            (0..12).chain(40..42).chain(77..82).collect::<Vec<_>>()
        );
        let mut expected = p.clone();
        expected[..12].rotate_left(6);
        expected[40..42].fill(0);
        expected[77] = marker;
        expected[78..82].copy_from_slice(b"CAS2");
        assert_eq!(after, expected);
    }
    let store = c.rhs[0].iter_mut().find(|x| x.pc == 1248).unwrap();
    store.event = PacketWrite {
        offset: 77,
        bytes: vec![3],
    };
    assert!(!cert_check(Strict, &c));
    c.verdict = different(Witness::Byte {
        index: 0,
        region: Region::Packet,
        offset: 76,
        left: 1,
        right: 3,
    });
    assert!(!cert_check(Strict, &c));
    c.verdict = Claim::Equivalent {};
    assert!(!cert_check(Strict, &c));
}
