//! The native decoder sees the whole executable table before any local
//! program or forward history is made available.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use assembly::assemble;
use sailspan::whole_model::{
    self, Binding, Limits, Rv32Format,
    inference::{self, Arm},
};
use std::collections::BTreeMap;

fn input() -> Binding {
    let mut b = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    b.code_base = 0x8000;
    b
}

fn rejected(code: &[u8], binding: &Binding) -> String {
    let limits = Limits::default();
    inference::source_graph(code, None, binding, &limits).unwrap_err()
}

fn rejected_everywhere(code: &[u8], binding: &Binding) -> String {
    let err = rejected(code, binding);
    let limits = Limits::default();
    let same = inference::with_sources::<()>(code, None, binding, &limits, None, |_| {
        panic!("a rejected image reached local compilation")
    })
    .unwrap_err();
    assert_eq!(same, err);
    let result = inference::infer(code, None, binding, &limits, &BTreeMap::new());
    assert!(matches!(result, Err(ref reason) if reason == &err));
    err
}

#[test]
fn an_embedded_halfword_is_not_an_instruction_or_an_entry() {
    let raw = assemble("lui t0, 0x82820\n.option rvc\nc.li a0,2\nc.jr ra");
    let b = input();
    let err = rejected_everywhere(&raw, &b);
    assert!(
        err.contains("1 error")
            && !err.contains("offset 2 ")
            && err.contains("offset 6 (pc 0x8006): C_JR: indirect return form"),
        "{err}"
    );
    let bound = returns::leaf(&b, &Limits::default(), &raw, &[6]);
    let graph = inference::source_graph(&raw, None, &bound, &Limits::default()).unwrap();
    assert_eq!(
        graph
            .decode
            .constructors
            .keys()
            .copied()
            .collect::<Vec<_>>(),
        [0x8000, 0x8004, 0x8006]
    );
    let mut middle = b;
    middle.entry = "2".into();
    assert!(rejected(&raw, &middle).contains("not an instruction start"));

    let raw = assemble(".option rvc\nc.jr t0\nc.jr ra");
    let err = rejected(&raw, &input());
    assert!(
        err.contains("2 errors") && err.matches("certified outer exit").count() == 1,
        "{err}"
    );
}

#[test]
fn proof_is_specific_to_the_prepared_program_and_never_decoded_from_json() {
    let raw = assemble(".option rvc\nc.li a0,2\nc.jr ra");
    let b = input();
    let limits = Limits::default();
    let bound = returns::bind(
        &b,
        &limits,
        &raw,
        &[2],
        "the sole predecessor writes only a0",
    );
    let graph = inference::source_graph(&raw, None, &bound, &limits).unwrap();
    assert_eq!(
        graph.decode.outer_exits[&2],
        "the sole predecessor writes only a0"
    );
    assert!(graph.migrations.is_empty());
    assert_eq!(graph.sources[&0x8000].ir.len(), 2);
    assert!(graph.sources[&0x8000].exits.is_empty());
    let result = inference::infer(&raw, None, &bound, &limits, &BTreeMap::new()).unwrap();
    assert!(result.pending.is_empty());
    assert_eq!(
        result
            .forest
            .instances
            .iter()
            .filter(|node| node.terminated)
            .count(),
        1
    );

    let bad = assemble(".option rvc\nc.li ra,4\nc.jr ra");
    assert!(rejected(&bad, &b).contains("offset 2 (pc 0x8002): C_JR"));
    assert!(rejected(&bad, &bound).contains("subject changed"));
    let mut moved = bound.clone();
    moved.code_base += 0x100;
    assert!(rejected(&raw, &moved).contains("subject changed"));
    let mut entered = bound.clone();
    entered.entry = "2".into();
    assert!(rejected(&raw, &entered).contains("subject changed"));
    let mut untrusted = serde_json::to_value(bound).unwrap();
    let ordinary: Binding = serde_json::from_value(untrusted.clone()).unwrap();
    assert!(rejected(&raw, &ordinary).contains("offset 2 "));
    untrusted["outer_exits"] = serde_json::json!([2]);
    assert!(serde_json::from_value::<Binding>(untrusted).is_err());
    // Even a mistaken trusted verifier cannot turn a non-return into one.
    for off in [0, 2] {
        let bad = assemble(".option rvc\nc.nop\nc.jr t0");
        let claimed = returns::bind(&b, &limits, &bad, &[off], "incorrect test premise");
        assert!(rejected(&bad, &claimed).contains("not a native outer return form"));
    }
}

#[test]
fn skipped_jumps_invalid_halfwords_and_truncation_are_reported_together() {
    let mut code = assemble(
        ".option rvc\nc.j 10\nc.jr t0\nc.jalr t1\nc.unimp\nc.nop\n.option norvc\naddi s6,zero,0\njalr zero,0(t0)\naddi a0,a0,1",
    );
    code.truncate(code.len() - 2);
    let err = rejected_everywhere(&code, &input());
    let errors = err.lines().skip(1).collect::<Vec<_>>();
    assert_eq!(errors.len(), 5, "{err}");
    assert!(!err.contains("offset 12 ") && !err.contains("offset 16 "));
    for (line, (offset, token)) in errors.iter().zip([
        (2, "C_JR:"),
        (4, "C_JALR:"),
        (6, "UNIMP"),
        (14, "JALR:"),
        (18, "truncated"),
    ]) {
        assert!(
            line.starts_with(&format!("offset {offset} ")) && line.contains(token),
            "{err}"
        );
    }
}

#[test]
fn a_register_jump_stays_indirect_even_after_a_constant_upper_instruction() {
    let raw = assemble("auipc t1,0\njalr zero,1812(t1)\n.option rvc\nc.j 0");
    assert!(rejected(&raw, &input()).contains("offset 4 (pc 0x8004): JALR:"));
}

#[test]
fn compressed_edges_keep_directions_and_do_not_materialize_empty_sources() {
    let raw = assemble(".option rvc\nc.beqz a0,2\nc.j 2\nc.li a0,2\nc.jr ra");
    let b = returns::bind(
        &input(),
        &Limits::default(),
        &raw,
        &[6],
        "both arms take a direct jump and only write a0",
    );
    let graph = inference::source_graph(&raw, None, &b, &Limits::default()).unwrap();
    let m = &graph.migrations[&0x8000];
    assert_eq!(m.edges.len(), 2);
    for arm in [Arm::Taken, Arm::Fallthrough] {
        assert!(
            m.edges
                .iter()
                .any(|e| e.arm == arm && e.target == Some(0x8002))
        );
    }
    assert_eq!(graph.migrations[&0x8002].edges[0].target, Some(0x8004));
    assert_eq!(graph.sources.keys().copied().collect::<Vec<_>>(), [0x8004]);
    assert_eq!(graph.sources[&0x8004].ir.len(), 2);
}

#[test]
fn ebpf_comparisons_and_static_ids_use_fixed_targets_but_tail_calls_do_not() {
    use object::{Object, ObjectSection};
    let mut object = assembly::xdp(
        "r0 = 2\nif r0 == r1 goto done\nr0 = 4294967296 ll\ncall 1\ndone:\nexit\nexit\nexit",
    );
    let (binding, _) = whole_model::ebpf::xdp_binding(&object).unwrap();
    let graph = inference::source_graph(&object, None, &binding, &Limits::default()).unwrap();
    let pcs = graph
        .decode
        .constructors
        .keys()
        .copied()
        .collect::<Vec<_>>();
    assert_eq!(pcs, [0, 8, 16, 32, 40, 48, 56]);
    let jump = &graph.migrations[&8].edges;
    assert_eq!(jump.len(), 2);
    for (arm, to) in [(Arm::Taken, 40), (Arm::Fallthrough, 16)] {
        assert!(jump.iter().any(|e| e.arm == arm && e.target == Some(to)));
    }
    assert!(
        graph.decode.roles[&32]
            .iter()
            .any(|site| site.kind == "helper_call")
    );
    // Replace two unreachable EXIT opcodes with the upstream model's
    // BPF_TAIL_CALL pseudo-jump. Tail_Call_Request selects via r2 and r3.
    let start = object::File::parse(object.as_slice())
        .unwrap()
        .section_by_name("xdp")
        .unwrap()
        .file_range()
        .unwrap()
        .0 as usize;
    for pc in [48, 56] {
        object[start + pc] = 0xf5;
    }
    let err = rejected_everywhere(&object, &binding);
    assert!(!err.contains("outer exit"), "{err}");
    for pc in [48, 56] {
        assert!(
            err.contains(&format!(
                "offset {} (pc {pc:#x}): BPF_TAIL_CALL: indirect",
                start + pc
            )),
            "{err}"
        );
    }
}

#[test]
fn symbolic_and_fixed_register_targets_fail_before_the_path_budget_matters() {
    let mut binding = input();
    binding.parameter_registers.insert("target".into(), 11);
    let code = assemble("lw t0,0(a0)\njalr zero,a1,0\n.option rvc\nc.li a0,2\nc.jr ra");
    for (steps, paths) in [(0, 0), (4, 1), (8, 256)] {
        let limits = Limits {
            packet_capacity: 1,
            parameters: BTreeMap::from([("target".into(), 32)]),
            max_steps: steps,
            max_paths: paths,
            ..Limits::default()
        };
        for pins in [
            BTreeMap::new(),
            BTreeMap::from([("arg_target".into(), 0x8008)]),
        ] {
            let result = inference::infer(&code, None, &binding, &limits, &pins);
            let Err(reason) = result else {
                panic!("register transfer was accepted")
            };
            assert!(
                reason.contains("offset 4 (pc 0x8004): JALR: indirect")
                    && reason.contains("offset 10 (pc 0x800a): C_JR"),
                "{reason}"
            );
        }
    }
}

#[test]
fn a_short_final_halfword_does_not_hide_an_earlier_error() {
    let mut raw = assemble(".option rvc\nc.jr a3\nc.nop");
    raw.pop();
    let err = rejected(&raw, &input());
    assert!(
        err.contains("offset 0 (pc 0x8000): C_JR")
            && err.contains("offset 2 (pc 0x8002): truncated"),
        "{err}"
    );
}

#[test]
fn an_invalid_outer_return_premise_cannot_override_the_native_target() {
    let machine = assemble("li ra,4\njalr zero,0(ra)");
    let limits = Limits {
        packet_capacity: 1,
        ..Default::default()
    };
    let binding = returns::bind(
        &input(),
        &limits,
        &machine,
        &[4],
        "deliberately false test premise",
    );
    let result = inference::infer(&machine, None, &binding, &limits, &BTreeMap::new());
    assert!(
        matches!(result,Err(detail) if detail.contains("outer exit contract conflict at offset 4"))
    );
}
