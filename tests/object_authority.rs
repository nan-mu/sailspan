//! A physical pointer definition has one authority. Address checks, data
//! and storage versions still belong to the individual native operations.
#[allow(dead_code)]
#[path = "common/assembly.rs"]
mod assembly;
use isla_lib::{
    primop_util::smt_value,
    smt::{
        SmtResult,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::whole_model::{
    Limits,
    inference::{Inference, analyze_xdp},
};
use std::collections::BTreeMap;

fn run(body: &str, len: u64) -> Inference {
    let code = assembly::xdp(&format!(
        "r6=*(u32 *)(r1+0)\ngoto loaded\nloaded:\n{body}\nexit"
    ));
    let limits = Limits {
        packet_capacity: 2,
        ..Default::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), len)]);
    let result = analyze_xdp(&code, &limits, Some(&pins)).unwrap();
    assert!(result.pending.is_empty());
    result
}

fn check_finish(inference: &Inference, expected: u64) {
    let forest = &inference.forest;
    let returns = forest.query("finish").expect("confirmed observation");
    let mut refs = returns.references();
    let finish = forest.occurrence(refs.next().unwrap()).unwrap();
    assert!(refs.next().is_none());
    let value = smt_value(&finish.event.fields["action"], SourceLoc::unknown()).unwrap();
    assert_eq!(
        finish.relation.global.check(&Exp::Bool(true)).unwrap(),
        SmtResult::Sat
    );
    assert_eq!(
        finish
            .relation
            .global
            .check(&Exp::Neq(value.into(), bits64(expected, 64).into()))
            .unwrap(),
        SmtResult::Unsat
    );
}

#[test]
fn separate_checks_and_array_versions_for_repeated_uses() {
    let code = "r3=7\n*(u8 *)(r6+0)=r3\nr4=*(u8 *)(r6+0)\n*(u8 *)(r6+1)=r4\nr0=*(u8 *)(r6+1)";
    let result = run(code, 2);
    assert!(result.faults.is_empty());
    check_finish(&result, 7);
    let f = &result.forest;
    let segment = &f.program.sources[&16];
    let node = f.instances.iter().find(|n| n.source == 16).unwrap();
    let projection = segment.project(&node.factors).unwrap();
    let requests = projection
        .p
        .iter()
        .flat_map(|p| p.native.origin.memory_requests())
        .collect::<Vec<_>>();
    assert_eq!(requests.len(), 4);
    for pair in requests.windows(2) {
        assert_eq!(pair[0].version, pair[1].before);
        assert!(!std::ptr::eq(pair[0].event, pair[1].event));
    }
    assert_ne!(requests[0].before, requests[0].version);
    assert_ne!(requests[2].before, requests[2].version);
    // Check the object relation before binding it to this arrival. All
    // supported authorities remain possible on the first free operand.
    let first = segment.factors[1].relation.as_ref().unwrap();
    assert!(first.cases.contains_key(&1) && first.cases.contains_key(&3));
    for step in &segment.factors[2..5] {
        for (object, case) in &step.relation.as_ref().unwrap().cases {
            for arm in &case.exits {
                assert_eq!(*object, arm.origin.parent.unwrap().case);
            }
        }
    }
    let short = run(code, 1);
    assert_eq!(short.faults.len(), 1);
    assert_eq!(
        short
            .forest
            .query("packet_write")
            .expect("confirmed observation")
            .leaves
            .len(),
        1
    );
    assert_eq!(
        short
            .forest
            .query("packet_read")
            .expect("confirmed observation")
            .leaves
            .len(),
        1
    );
    assert!(short.forest.query("finish").is_none());
    let fault = short.forest.instances[short.faults[0]]
        .fault
        .as_ref()
        .unwrap();
    assert_eq!(fault.kind, "runtime_packet_bounds");
}

#[test]
fn rewriting_the_same_register_selects_its_new_origin() {
    let result = run(
        "r5=*(u8 *)(r6+0)\nr6=r1\nr6=*(u32 *)(r6+0)\nr3=9\n*(u8 *)(r6+1)=r3\nr0=*(u8 *)(r6+1)",
        2,
    );
    check_finish(&result, 9);
    let f = &result.forest;
    let node = f.instances.iter().find(|n| n.source == 16).unwrap();
    let kinds = node
        .observations
        .iter()
        .map(|o| o.event.kind)
        .collect::<Vec<_>>();
    assert_eq!(
        kinds,
        [
            "packet_read",
            "context_read",
            "packet_write",
            "packet_read",
            "finish"
        ]
    );
    let cases = node
        .factors
        .iter()
        .filter_map(|c| (c.case != 0).then_some(c.case))
        .collect::<Vec<_>>();
    assert_eq!(cases, [1, 2, 1, 1]);
}
