use super::*;
use crate::relation::tests::solve_path;

fn step(slot: usize, bytes: [u8; 8]) -> Step {
    Step {
        id: slot,
        slot,
        bytes: bytes.to_vec(),
        binding: None,
        addend: 0,
        symbolic_call_operand: false,
    }
}

#[test]
fn jumps_and_exits_have_no_predecessor_dependency() {
    let ir = std::fs::read_to_string("model/ebpf.ir").unwrap();
    // Three consecutive boundaries. The jump bypasses the first exit and has no ordinary predecessor.
    let items = [
        Item {
            boundary: true,
            steps: vec![step(0, [5, 0, 1, 0, 0, 0, 0, 0])],
        },
        Item {
            boundary: true,
            steps: vec![step(1, [0x95, 0, 0, 0, 0, 0, 0, 0])],
        },
        Item {
            boundary: true,
            steps: vec![step(2, [0x95, 0, 0, 0, 0, 0, 0, 0])],
        },
    ];
    let paths = analyze(&ir, &items)
        .unwrap()
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(paths[0].len(), 1);
    assert_eq!(paths[0][0].pc, Some(2));
    for exits in &paths[1..] {
        assert_eq!(exits.len(), 2);
        for path in exits {
            let rel = path.relation.as_ref().unwrap();
            let entry = &rel.inputs;
            if path.entry == "local" {
                assert_eq!(path.result, "Program_Exit");
                assert_eq!(
                    solve_path(
                        rel,
                        &[format!("(distinct {} {})", path.values["r0"], entry["r0"])]
                    ),
                    "unsat"
                );
            } else {
                assert_eq!(path.entry, "call_frame");
                assert_eq!(path.result, "Stack_Free_Request");
                let caller_at_37 = format!("(= {} (_ bv37 128))", entry["return_pc"]);
                assert_eq!(solve_path(rel, std::slice::from_ref(&caller_at_37)), "sat");
                assert_eq!(
                    solve_path(
                        rel,
                        &[
                            caller_at_37,
                            format!("(distinct {} (_ bv37 128))", path.values["return_pc"])
                        ]
                    ),
                    "unsat"
                );
                assert_eq!(
                    solve_path(
                        rel,
                        &[format!(
                            "(distinct {} {})",
                            path.values["stack_top"], entry["callee_stack_top"]
                        )]
                    ),
                    "unsat"
                );
            }
        }
    }
}

#[test]
fn jmp32_signed_comparison_uses_low_words() {
    // The operands differ in the high bit of the *other* width. An unsigned
    // comparison, or a signed 64-bit comparison, routes at least one witness incorrectly.
    let ir = std::fs::read_to_string("model/ebpf.ir").unwrap();
    let items = [Item {
        boundary: true,
        steps: vec![step(0, [0xce, 0x21, 1, 0, 0, 0, 0, 0])],
    }];
    let paths = analyze(&ir, &items).unwrap().pop().unwrap().unwrap();
    assert_eq!(paths.len(), 2);
    let mut slots = vec![];
    for path in paths {
        let slot = path.pc.unwrap();
        slots.push(slot);
        let r = path.relation.unwrap();
        let (r1, r2) = (&r.inputs["r1"], &r.inputs["r2"]);
        for (value, expected) in [("00000000ffffffff", 2), ("8000000000000001", 1)] {
            let premise = format!("(and (= {r1} #x{value}) (= {r2} #x0000000000000000))");
            assert_eq!(
                solve_path(&r, &[premise]),
                if slot == expected { "sat" } else { "unsat" }
            );
        }
    }
    slots.sort_unstable();
    assert_eq!(slots, [1, 2]);
}

#[test]
fn unresolved_call_keeps_a_symbolic_operand() {
    let ir = std::fs::read_to_string("model/ebpf.ir").unwrap();
    let mut call = step(3, [0x85, 0x10, 0, 0, 0xff, 0xff, 0xff, 0xff]);
    call.symbolic_call_operand = true;
    call.binding = Some(Binding {
        symbol_index: 7,
        name: "extern_fn".into(),
    });
    let paths = analyze(
        &ir,
        &[Item {
            boundary: true,
            steps: vec![call],
        }],
    )
    .unwrap()
    .pop()
    .unwrap()
    .unwrap();
    assert_eq!(paths.len(), 1);
    assert_eq!(paths[0].result, "Internal_Call_Request");
    assert!(paths[0].symbolic_call_operand);
    let r = paths[0].relation.as_ref().unwrap();
    // The -1 relocation placeholder cannot become a resolved offset. An arbitrary
    // positive binding must flow from the input into the model's internal-call request.
    let premise = format!("(= {} #x00000007)", r.inputs["call.7.extern_fn"]);
    assert_eq!(solve_path(r, std::slice::from_ref(&premise)), "sat");
    assert_eq!(
        solve_path(
            r,
            &[
                premise,
                format!(
                    "(distinct {} #x00000007)",
                    paths[0].values["relative_target"]
                )
            ]
        ),
        "unsat"
    );
}

#[test]
fn tail_call_limit_is_a_boundary_input() {
    let ir = std::fs::read_to_string("model/ebpf.ir").unwrap();
    let item = Item {
        boundary: true,
        steps: vec![step(4, [0xf5, 0, 0, 0, 0, 0, 0, 0])],
    };
    let paths = analyze(&ir, &[item]).unwrap().pop().unwrap().unwrap();
    assert_eq!(paths.len(), 2);
    // A local tail-call request depends on prior successful tail calls.
    // Both sides of the model's limit are legitimate boundary entries.
    for path in paths {
        let r = path.relation.unwrap();
        let count = &r.inputs["completed_tail_calls"];
        for (n, want_request) in [(32, true), (33, false)] {
            let premise = format!("(= {count} (_ bv{n} 128))");
            let is_request = path.result == "Tail_Call_Request";
            assert_eq!(
                solve_path(&r, &[premise]),
                if is_request == want_request {
                    "sat"
                } else {
                    "unsat"
                }
            );
        }
        match path.result.as_str() {
            "Tail_Call_Request" => assert_eq!(
                solve_path(
                    &r,
                    &[format!(
                        "(distinct {} {})",
                        path.values["map"], r.inputs["r2"]
                    )]
                ),
                "unsat"
            ),
            "Retire_Success" => assert_eq!(path.pc, Some(5)),
            other => panic!("unexpected tail-call outcome {other}"),
        }
    }
}
