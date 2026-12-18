// Focused differential for the unchanged wider path, on both generated IRs.
#[path = "rv32/common.rs"]
mod common;
use common::*;
use isla_lib::smt::smtlib::{Exp, bits64};
use sailspan::whole_model::{Binding, Limits, Rv32Format, access::ObjectId, inference};
use std::collections::BTreeMap;

#[test]
fn unaligned_halfword_keeps_fault_guard_and_little_endian_result() {
    let code = assemble(".option norvc\n lw a1, 0(a0)\n lhu a0, 1(a1)\n ret\n");
    let binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    let limits = Limits {
        packet_capacity: 3,
        ..Limits::default()
    };
    let binding = returns::leaf(&binding, &limits, &code, &[8]);
    let forest = inference::infer(&code, None, &binding, &limits, &BTreeMap::new())
        .unwrap()
        .forest;
    assert!(forest.pending.is_empty());
    let orig = &forest.entry.as_ref().unwrap().original;
    let mut counts = [0; 2];
    for end in ends(&forest) {
        let terminal = &forest.instances[end];
        let path = ancestry(&forest, end);
        let a = path.iter().flat_map(|n| &n.accesses).collect::<Vec<_>>();
        assert_eq!((a[0].object.clone(), a[0].width), (ObjectId::Context, 4));
        let len = term(&orig["packet_length"]);
        let tags = path
            .iter()
            .flat_map(|n| &n.observations)
            .map(|o| o.event.kind)
            .collect::<Vec<_>>();
        if let Some(f) = &terminal.fault {
            counts[0] += 1;
            assert_eq!(f.kind, "runtime_packet_bounds");
            assert_eq!(a.len(), 1);
            assert_eq!(tags, ["context_read"]);
            prove(
                &terminal.output.global,
                Exp::Bvult(Box::new(len), Box::new(bits64(3, 64))),
            );
        } else {
            counts[1] += 1;
            assert_eq!(a.len(), 2);
            assert_eq!((a[1].object.clone(), a[1].width), (ObjectId::Packet, 2));
            assert_eq!(tags, ["context_read", "packet_read", "finish"]);
            prove(&terminal.output.global, eq(len, bits64(3, 64)));
            let wide = Exp::ZeroExtend(
                48,
                Box::new(Exp::Concat(
                    Box::new(term(&orig["packet_2"])),
                    Box::new(term(&orig["packet_1"])),
                )),
            );
            for (e, key) in path
                .iter()
                .flat_map(|n| &n.observations)
                .skip(1)
                .zip(["value", "action"])
            {
                prove(
                    &e.relation.global,
                    eq(term(&e.event.fields[key]), wide.clone()),
                );
            }
        }
    }
    assert_eq!(counts, [1, 1]);
}
