//! Identical Cargo fixtures run against the baseline and the flat bridge.
//! Every expected exit is witnessed; equality is proved over the exported domain.
#[path = "rv32/common.rs"]
mod common;
use common::*;
use isla_lib::smt::smtlib::bits64;
use sailspan::whole_model::{
    Binding, ExitSubject, Limits, Rv32Format, Rv32Input, TrustedOuterExits,
    inference::{self, Forest},
};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

fn run(body: &str, capacity: usize, pins: BTreeMap<String, u64>) -> Forest {
    let code = assemble(&format!(".option norvc\n{body}\nret"));
    let limits = Limits {
        packet_capacity: capacity,
        ..Default::default()
    };
    let b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let b = returns::leaf(&b, &limits, &code, &[(code.len() - 4) as u64]);
    inference::infer(&code, None, &b, &limits, &pins)
        .unwrap()
        .forest
}
fn returned(f: &Forest, expected: u64, kinds: &[&str]) {
    assert!(
        f.pending.is_empty(),
        "{:?}",
        f.pending.iter().map(|p| &p.detail).collect::<Vec<_>>()
    );
    let e = ends(f);
    assert_eq!(e.len(), 1);
    let node = &f.instances[e[0]];
    assert!(node.fault.is_none());
    let path = ancestry(f, e[0]);
    let obs = path
        .iter()
        .flat_map(|n| &n.observations)
        .collect::<Vec<_>>();
    assert_eq!(obs.iter().map(|o| o.event.kind).collect::<Vec<_>>(), kinds);
    let last = obs.last().unwrap();
    prove(
        &last.relation.global,
        eq(term(&last.event.fields["action"]), bits64(expected, 64)),
    );
}
fn rejected(f: &Forest) {
    assert!(ends(f).is_empty());
    assert!(!f.pending.is_empty());
    assert!(
        f.instances
            .iter()
            .flat_map(|i| &i.observations)
            .all(|o| !o.event.kind.ends_with("_write"))
    );
}
#[test]
fn alias_overlap_and_order() {
    let f = run(
        "lw t0,0(a0)\naddi t1,t0,1\nli t2,258\nsh t2,0(t0)\nlbu a0,0(t1)",
        2,
        BTreeMap::from([("packet_length".into(), 2)]),
    );
    returned(
        &f,
        1,
        &["context_read", "packet_write", "packet_read", "finish"],
    );
}
#[test]
fn context_fields() {
    let f = run(
        "lw a0,4(a0)",
        2,
        BTreeMap::from([("packet_length".into(), 2)]),
    );
    returned(&f, 0x1002, &["context_read", "finish"]);
    let f = run("sb zero,7(a0)", 1, BTreeMap::new());
    rejected(&f);
    let f = run("li t1,91\nsb t1,8(a0)\nlbu a0,8(a0)", 1, BTreeMap::new());
    returned(&f, 91, &["context_write", "context_read", "finish"]);
}
#[test]
fn stack_bytes_roundtrip() {
    let f = run("li t1,91\nsb t1,-1(sp)\nlbu a0,-1(sp)", 1, BTreeMap::new());
    returned(&f, 91, &["finish"]);
}

struct Leaf<'a>(&'a [u8], &'a str);
impl TrustedOuterExits for Leaf<'_> {
    fn certify(&self, s: &ExitSubject<'_>) -> Result<BTreeMap<u64, String>, String> {
        assert_eq!(s.machine, self.0);
        assert_eq!(s.layout, Some(self.1));
        assert_eq!(s.entry, 0x8000);
        Ok(BTreeMap::from([(
            8,
            "leaf fixture, no calls and no ra write".into(),
        )]))
    }
}
#[test]
fn rodata_permissions() {
    for write in [false, true] {
        let op = if write {
            "sb zero,12(t0)"
        } else {
            "lbu a0,12(t0)"
        };
        let mut code = assemble(&format!(".option norvc\nlui t0,8\n{op}\nret"));
        assert_eq!(code.len(), 12);
        code.push(73);
        let layout = r#"{"schema":"libbpf-mcu.portable-image.v1","program":"fixture","mode":"llvm-aot","base":0,"entry_offset":0,"alignment":4,"regions":[{"name":"text","kind":"code","offset":0,"size":12,"alignment":4},{"name":"const","kind":"data","offset":12,"size":1,"alignment":1}],"maps":[],"fixups":[]}"#;
        let mut b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
        b.code_base = 0x8000;
        b.rv32 = Some(Rv32Input::LlvmAot {
            format: Rv32Format::Imc,
            image_sha256: format!("{:x}", Sha256::digest(&code)),
            layout_sha256: format!("{:x}", Sha256::digest(layout.as_bytes())),
        });
        let limits = Limits {
            packet_capacity: 1,
            ..Default::default()
        };
        b.bind_outer_exits(&code, Some(layout), &limits, &Leaf(&code, layout))
            .unwrap();
        let f = inference::infer(&code, Some(layout), &b, &limits, &BTreeMap::new())
            .unwrap()
            .forest;
        if write {
            rejected(&f)
        } else {
            returned(&f, 73, &["rodata_read", "finish"])
        }
    }
}

#[test]
fn map_membership_width_and_business_key() {
    use sailspan::whole_model::{MapBinding, MapContract, MapKind};
    for (offset, present, ok) in [(3, 1, true), (4, 1, false), (8, 1, false), (0, 0, false)] {
        let code = assemble(&format!(
            ".option norvc\nlui t0,6\nlbu a0,{offset}(t0)\nret"
        ));
        let mut b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
        b.code_base = 0x8000;
        b.map = Some(MapBinding {
            handle: 1024,
            symbol: None,
            values_base: 0x6000,
        });
        b.lookup_target = Some(0x8100);
        let limits = Limits {
            packet_capacity: 1,
            map: Some(MapContract {
                id: 41,
                kind: MapKind::Hash,
                entries: 1,
                value_bytes: 4,
            }),
            ..Default::default()
        };
        let b = returns::leaf(&b, &limits, &code, &[8]);
        let pins = BTreeMap::from([
            ("map_key_0".into(), 42),
            ("map_present_0".into(), present),
            ("map_value_0".into(), 0x07000000),
        ]);
        let f = inference::infer(&code, None, &b, &limits, &pins)
            .unwrap()
            .forest;
        if ok {
            returned(&f, 7, &["map_read", "finish"]);
            let read = f
                .instances
                .iter()
                .flat_map(|i| &i.observations)
                .find(|o| o.event.kind == "map_read")
                .unwrap();
            prove(
                &read.relation.global,
                eq(term(&read.event.fields["key"]), bits64(42, 32)),
            );
        } else {
            rejected(&f);
        }
    }
}
