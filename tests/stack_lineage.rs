//! Separate runtime object identity, operation identity, and array version.
#[path = "common/assembly.rs"]
mod assembly;
#[path = "common/returns.rs"]
mod returns;
use isla_lib::smt::SmtResult;
use sailspan::whole_model::{
    self, Binding, Limits, Rv32Format,
    ebpf::xdp_binding,
    inference::{ByteSource, StackFrameId, infer},
};
use std::collections::BTreeMap;

fn versions(code: &[u8], binding: &Binding, limits: &Limits) -> StackFrameId {
    let result = infer(code, None, binding, limits, &BTreeMap::new()).unwrap();
    assert!(result.faults.is_empty() && result.pending.is_empty());
    let forest = &result.forest;
    let (id, node) = forest
        .instances
        .iter()
        .enumerate()
        .find(|(_, n)| n.terminated)
        .unwrap();
    let instance = forest.instance_ref(id).unwrap();
    assert_eq!(node.accesses.len(), 3);
    assert!(forest.locate_access(instance, 3).is_none());
    let [first, last, load] = [0, 1, 2].map(|i| forest.locate_access(instance, i).unwrap());
    assert_eq!(first.arrival, load.arrival);
    assert_ne!(first.index, last.index);
    assert_ne!(first.choice, last.choice);
    let frame = load.stack.unwrap().frame.unwrap();
    assert!(frame.is_entry());
    assert_eq!(first.stack.unwrap().frame.unwrap(), frame);
    assert_eq!(last.stack.unwrap().frame.unwrap(), frame);
    let [store1, store2, read] = [first.native, last.native, load.native].map(|e| {
        let mut operations = e.origin.memory_requests();
        let op = operations.next().unwrap();
        assert!(operations.next().is_none());
        op
    });
    assert!(store1.write && store2.write && !read.write);
    assert_eq!((store1.bytes, store2.bytes, read.bytes), (4, 4, 1));
    assert_eq!(store1.version, store2.before);
    assert_ne!(store1.version, store2.version);
    assert_eq!(read.before, store2.version);
    assert_eq!(read.version, read.before);
    let history = forest.access_history(instance, 2).unwrap();
    assert_eq!(history.stack.as_ref().unwrap().frame.unwrap(), frame);
    let (writer, byte) = history
        .byte_sources(0)
        .unwrap()
        .into_iter()
        .find_map(|s| match s {
            ByteSource::Write {
                access,
                byte,
                matches,
                ..
            } => match history.prefix.check(&matches).unwrap() {
                SmtResult::Sat => Some((access.instruction, byte)),
                SmtResult::Unsat => None,
                SmtResult::Unknown => panic!("unknown writer"),
            },
            ByteSource::Entry => None,
        })
        .unwrap();
    assert_eq!((writer, byte), (last.choice.pc, 1));
    frame
}

#[test]
fn identical_stores_commit_distinct_versions_in_one_frame() {
    let ebpf =
        assembly::xdp("r6=256\n*(u32 *)(r10-8)=r6\n*(u32 *)(r10-8)=r6\nr0=*(u8 *)(r10-7)\nexit");
    let (b, _) = xdp_binding(&ebpf).unwrap();
    let limits = Limits {
        packet_capacity: 1,
        ..Default::default()
    };
    let a = versions(&ebpf, &b, &limits);
    assert_ne!(a, versions(&ebpf, &b, &limits));
    let raw = assembly::assemble("li t0,256\nsw t0,-8(sp)\nsw t0,-8(sp)\nlbu a0,-7(sp)\nret");
    let mut b = Binding::rv32_raw("0".into(), Rv32Format::Im);
    b.stack_top = 0x4000;
    let b = returns::leaf(&b, &limits, &raw, &[16]);
    assert_ne!(a, versions(&raw, &b, &limits));
}

#[test]
fn restored_pointer_uses_the_last_complete_store() {
    let limits = Limits {
        packet_capacity: 1,
        ..Default::default()
    };
    for (between, offset, kind) in [
        ("", 0, "packet_read"),
        ("r5=7\n*(u8 *)(r10-9)=r5", 0, "packet_read"),
        ("*(u64 *)(r10-8)=r1", 8, "context_read"),
    ] {
        let ebpf = assembly::xdp(&format!(
            "r2=*(u32 *)(r1+0)\n*(u64 *)(r10-8)=r2\nr2=0\n{between}\ngoto again\nagain: r2=*(u64 *)(r10-8)\nr7=*(u8 *)(r2+{offset})\nr0=2\nexit"
        ));
        let (b, _) = xdp_binding(&ebpf).unwrap();
        let g = infer(
            &ebpf,
            None,
            &b,
            &limits,
            &BTreeMap::from([("packet_length".into(), 1)]),
        )
        .unwrap();
        assert_eq!(
            g.trees.keys().map(|s| s.kind).collect::<Vec<_>>(),
            ["context_read", kind, "finish"]
        );
        assert!(g.pending.is_empty() && g.faults.is_empty());
    }
}

#[test]
fn symbolic_displacement_survives_a_spill_and_cannot_alias_another_slot() {
    let program = assembly::xdp(
        "r2 = *(u32 *)(r1+0)
        r3 = *(u8 *)(r1+8)
        r3 &= 1
        *(u64 *)(r10-16) = r2
        r2 += r3
        *(u64 *)(r10-8) = r2
        goto reload
    reload:
        r4 = *(u64 *)(r10-8)
        r0 = 2
        *(u8 *)(r4+0) = r0
        goto read
    read:
        r5 = *(u64 *)(r10-16)
        r6 = *(u8 *)(r5+0)
        exit",
    );
    let l = Limits {
        packet_capacity: 2,
        ..Default::default()
    };
    let (b, _) = xdp_binding(&program).unwrap();
    let result = infer(
        &program,
        None,
        &b,
        &l,
        &BTreeMap::from([("packet_length".into(), 2)]),
    )
    .unwrap();
    assert!(result.pending.is_empty() && result.faults.is_empty());
    assert_eq!(
        result
            .trees
            .keys()
            .map(|s| (s.pc / 8, s.kind))
            .collect::<Vec<_>>(),
        [
            (0, "context_read"),
            (1, "context_read"),
            (9, "packet_write"),
            (12, "packet_read"),
            (13, "finish")
        ]
    );
    let history = result
        .forest
        .query("packet_read")
        .expect("confirmed observation");
    let r = history.references().next().unwrap();
    let read = result.forest.read_history(r).unwrap().pop().unwrap();
    let terms = read.byte_sources(0).unwrap();
    let matched = terms
        .into_iter()
        .find_map(|s| match s {
            ByteSource::Write { matches, .. } => Some(matches),
            _ => None,
        })
        .unwrap();
    assert_eq!(read.prefix.check(&matched).unwrap(), SmtResult::Sat);
    assert_eq!(
        read.prefix
            .check(&isla_lib::smt::smtlib::Exp::Not(matched.into()))
            .unwrap(),
        SmtResult::Sat
    );
}
