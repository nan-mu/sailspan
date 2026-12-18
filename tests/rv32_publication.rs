//! Only producer-bound, structurally checked pairs may turn an indirect
//! transfer into a known internal edge or a relocated helper call.
#[path = "rv32/common.rs"]
mod common;
#[path = "common/entries.rs"]
mod entries;
use common::{assemble, ends, eq, prove, retired_pcs, term};
use entries::Extra;
use isla_lib::smt::smtlib::bits64;
use sailspan::whole_model::{
    Binding, ExitSubject, Isa, Limits, LinkedPair, Rv32Format, TrustedOuterExits,
    inference::{self, Arm},
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn layout(mode: &str, size: usize, entry: u64, fixups: Value) -> String {
    json!({
        "schema":"libbpf-mcu.portable-image.v1", "program":"fixture",
        "mode":mode, "base":0, "entry_offset":entry, "alignment":4,
        "regions":[{"name":"text", "kind":"code", "offset":0, "size":size, "alignment":4}],
        "maps":[], "fixups":fixups,
    })
    .to_string()
}

fn jit(bytes: &[u8], layout: &str, jumps: Value) -> Binding {
    serde_json::from_value(json!({
        "isa":"rv32", "entry":"0", "code_base":0x8000,
        "rv32":{
            "mode":"jit", "format":"rv32im-le",
            "image_sha256":digest(bytes), "layout_sha256":digest(layout.as_bytes()),
            "internal_jumps":jumps
        }
    }))
    .unwrap()
}

fn jumps(at: u32, target: u32) -> Value {
    json!([{"kind":"auipc-jalr","at":at,"target":target,"rd":0}])
}

fn reject(bytes: &[u8], layout: &str, binding: &Binding, text: &str) {
    let err =
        inference::source_graph(bytes, Some(layout), binding, &Limits::default()).unwrap_err();
    assert!(err.contains(text), "{err}");
}

#[test]
fn a_published_target_changes_neither_the_sail_words_nor_the_step_count() {
    let code = assemble("auipc t1,0\njalr zero,12(t1)\nli a0,8\nli a0,2\nret");
    let layout = layout("jit", code.len(), 0, json!([]));
    let mut binding = jit(&code, &layout, jumps(0, 12));
    reject(&code, &layout, &binding, "offset 16");
    struct Leaf<'a>(&'a [u8]);
    impl TrustedOuterExits for Leaf<'_> {
        fn certify(&self, subject: &ExitSubject<'_>) -> Result<BTreeMap<u64, String>, String> {
            assert_eq!(subject.machine, self.0);
            assert_eq!(subject.entry, 0x8000);
            Ok(BTreeMap::from([(
                16,
                "the only route is 0,4,12,16 and none changes ra".into(),
            )]))
        }
    }
    for budget in 1..=4 {
        let limits = Limits {
            max_steps: budget,
            ..Default::default()
        };
        binding
            .bind_outer_exits(&code, Some(&layout), &limits, &Leaf(&code))
            .unwrap();
        let result =
            inference::infer(&code, Some(&layout), &binding, &limits, &BTreeMap::new()).unwrap();
        let g = &result.graph;
        assert_eq!(
            g.decode.linked_pairs[&0x8004],
            LinkedPair::Internal { target: 0x800c }
        );
        assert_eq!(g.sources[&0x8000].ir.len(), 1);
        assert_eq!(
            g.sources[&0x8000].ir[0].word,
            u32::from_le_bytes(code[..4].try_into().unwrap()) as u64
        );
        let step = &g.migrations[&0x8004];
        assert_eq!(
            step.instruction.word,
            u32::from_le_bytes(code[4..8].try_into().unwrap()) as u64
        );
        assert_eq!(step.edges.len(), 1);
        assert_eq!(
            (step.edges[0].arm, step.edges[0].target),
            (Arm::Jump, Some(0x800c))
        );
        assert!(g.source_at(0x8008).is_some(), "skipped instruction");
        let f = &result.forest;
        assert!(result.faults.is_empty());
        if budget < 4 {
            let [pending] = f.pending.as_slice() else {
                panic!("exactly one frontier")
            };
            assert_eq!(
                pending.location,
                [4, 12, 16][budget - 1],
                "{}",
                pending.detail
            );
            assert!(pending.detail.contains("step budget"), "{}", pending.detail);
            prove(
                &pending.condition.global,
                eq(
                    term(&pending.condition.global.state["x6"]),
                    bits64(0x8000, 32),
                ),
            );
        } else {
            assert!(result.pending.is_empty());
            let [end] = ends(f)[..] else {
                panic!("expected one return")
            };
            assert_eq!(retired_pcs(f, end), [0x8000, 0x8004, 0x800c, 0x8010]);
            let event = f.instances[end].observations.last().unwrap();
            prove(
                &event.relation.global,
                eq(term(&event.event.fields["action"]), bits64(2, 64)),
            );
        }
    }
}

#[test]
fn a_record_needs_the_exact_release_and_checked_displacement() {
    let code = assemble("jal zero,8\nnop\nauipc t1,0\njalr zero,-8(t1)");
    let layout = layout("jit", code.len(), 0, json!([]));
    let good = jit(&code, &layout, jumps(8, 0));
    let g = inference::source_graph(&code, Some(&layout), &good, &Limits::default()).unwrap();
    assert_eq!(g.migrations[&0x800c].edges[0].target, Some(0x8000));
    reject(&code, &layout, &jit(&code, &layout, json!([])), "offset 12");
    reject(&code, &format!("{layout} "), &good, "layout SHA-256");
    let mut stale = code.clone();
    stale[5] ^= 1;
    reject(&stale, &layout, &good, "image SHA-256");
    for bad in [
        jumps(8, 4),
        jumps(8, 2),
        jumps(0, 8),
        jumps(9, 0),
        jumps(u32::MAX - 3, 0),
        json!([jumps(8, 0)[0], jumps(8, 0)[0]]),
        json!([{"kind":"auipc-jalr","at":8,"target":0,"rd":1}]),
    ] {
        reject(
            &code,
            &layout,
            &jit(&code, &layout, bad),
            "invalid internal jump",
        );
    }
    for low in ["jalr zero,-7(t1)", "jalr zero,-8(t2)", "jalr ra,-8(t1)"] {
        let variant = assemble(&format!("jal zero,8\nnop\nauipc t1,0\n{low}"));
        reject(
            &variant,
            &layout,
            &jit(&variant, &layout, jumps(8, 0)),
            "invalid internal jump",
        );
    }
}

#[test]
fn rejected_records_do_not_hide_independent_instruction_errors() {
    let code = assemble(
        "auipc t1,0\njalr zero,8(t1)\nauipc t1,0\njalr zero,-8(t1)\nunimp\njalr zero,0(a0)",
    );
    let info = layout("jit", code.len(), 0, json!([]));
    let bad = jit(&code, &info, json!([jumps(0, 12)[0], jumps(8, 4)[0]]));
    let why = inference::source_graph(&code, Some(&info), &bad, &Limits::default()).unwrap_err();
    for part in [
        "invalid internal jump at offset 0:",
        "invalid internal jump at offset 8:",
        "offset 16 (pc",
        "offset 20 (pc",
    ] {
        assert!(why.contains(part), "{why}");
    }
}

#[test]
fn no_entry_or_control_edge_can_skip_the_upper_instruction() {
    for entry in [0, 8] {
        let code = assemble("jal zero,8\nauipc t1,0\njalr zero,8(t1)\njal zero,0");
        let info = layout("jit", code.len(), entry, json!([]));
        let mut binding = jit(&code, &info, jumps(4, 12));
        binding.entry = entry.to_string();
        let err =
            inference::source_graph(&code, Some(&info), &binding, &Limits::default()).unwrap_err();
        assert!(
            err.contains("offset 0") && err.contains("bypasses"),
            "{err}"
        );
        assert_eq!(err.contains("entry 0x8008 bypasses"), entry == 8);
    }
    // Naming a preexisting start as an additional entrance must not
    // evade the check against entry at the lower instruction.
    let pair = assemble("auipc t1,0\njalr zero,8(t1)\njal zero,0");
    let pair_layout = layout("jit", pair.len(), 0, json!([]));
    for (off, reason) in [(4, "bypasses"), (2, "misaligned"), (12, "outside code")] {
        let mut claimed = jit(&pair, &pair_layout, jumps(0, 8));
        let error = claimed
            .bind_rv32_entries(
                &pair,
                Some(&pair_layout),
                &Limits::default(),
                &Extra(&pair, Some(&pair_layout), off),
            )
            .unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    let code = assemble("auipc t1,0\njalr zero,12(t1)\nauipc t1,0\njalr zero,-8(t1)");
    let info = layout("jit", code.len(), 0, json!([]));
    let binding = jit(&code, &info, json!([jumps(0, 12)[0], jumps(8, 0)[0]]));
    reject(&code, &info, &binding, "bypasses");
}

#[test]
fn format_is_evidence_about_the_byte_stream_not_the_processor() {
    let code = assemble(".option rvc\nc.nop\nc.j 0");
    let limits = Limits::default();
    let raw = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let g = inference::source_graph(&code, None, &raw, &limits).unwrap();
    assert_eq!(g.decode.constructors.len(), 2);
    let raw_im = Binding::rv32_raw("0".into(), Rv32Format::Im);
    assert!(
        inference::source_graph(&code, None, &raw_im, &limits)
            .unwrap_err()
            .contains("UNIMP")
    );
    let unspecified = Binding::new(Isa::Rv32, "0".into());
    assert!(
        inference::source_graph(&code, None, &unspecified, &limits)
            .unwrap_err()
            .contains("format")
    );
    let info = layout("jit", code.len(), 0, json!([]));
    let mut job = serde_json::to_value(jit(&code, &info, json!([]))).unwrap();
    job["rv32"]["format"] = json!("rv32imc-le");
    reject(
        &code,
        &info,
        &serde_json::from_value(job).unwrap(),
        "mode, format",
    );
    reject(&code, &info, &raw, "mode, format");
    let tail = assemble(".option rvc\nc.j 0");
    assert!(
        inference::source_graph(&tail, None, &raw_im, &limits)
            .unwrap_err()
            .contains("truncated")
    );
}

#[test]
fn helper_pairs_are_separate_from_internal_jumps() {
    for jit_mode in [false, true] {
        let (code, kind, mode, at) = if jit_mode {
            (
                assemble("lui t1,0\njalr ra,0(t1)\njal zero,0"),
                "call-abs",
                "jit",
                0,
            )
        } else {
            (
                assemble(
                    ".option rvc\nc.nop\n.option norvc\nauipc ra,0\njalr ra,-2(ra)\njal zero,0",
                ),
                "call-pcrel",
                "llvm-aot",
                2,
            )
        };
        let info = layout(
            mode,
            code.len(),
            0,
            json!([{
                "kind":kind, "target":"helper_dispatcher","offset":at,"addend":0
            }]),
        );
        let mut b = jit(&code, &info, json!([]));
        if !jit_mode {
            b.rv32 = Some(
                serde_json::from_value(json!({
                    "mode":mode,"format":"rv32imc-le",
                    "image_sha256":digest(&code),"layout_sha256":digest(info.as_bytes())
                }))
                .unwrap(),
            );
        }
        for target in [0, 0x9000] {
            b.code_base = if target == 0 { 0 } else { 0x8000 };
            b.lookup_target = Some(target);
            let graph =
                inference::source_graph(&code, Some(&info), &b, &Limits::default()).unwrap();
            let site = b.code_base + at + 4;
            assert_eq!(
                graph.decode.linked_pairs[&site],
                LinkedPair::Dispatcher { target }
            );
            assert!(
                graph.decode.roles[&site]
                    .iter()
                    .any(|s| s.kind == "helper_call")
            );
            assert!(!graph.migrations.contains_key(&site));
        }
        if jit_mode {
            let mut forged = jit(&code, &info, jumps(0, 8));
            forged.lookup_target = Some(0x9000);
            reject(&code, &info, &forged, "conflicting record");
        }
    }
}
