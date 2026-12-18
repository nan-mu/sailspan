//! Reusing an expansion cannot change the executions the forest describes.
#[path = "common/assembly.rs"]
mod assembly;
use assembly::{assemble, xdp};
use object::{Object, ObjectSection};
use sailspan::whole_model::{
    Binding, Limits, Rv32Format, inference,
    inference::{Inference, analyze_xdp},
    tree_verification::{InputContract, ObservationIndex, Verdict, verify},
};

fn infer(code: &str, max_steps: usize) -> Inference {
    let limits = Limits {
        packet_capacity: 1,
        max_steps,
        max_paths: 1,
        ..Limits::default()
    };
    let inference = analyze_xdp(
        &xdp(code),
        &limits,
        Some(&[("packet_length".into(), 1)].into()),
    )
    .unwrap();
    inference.validate().unwrap();
    inference
}

fn origins(inference: &Inference) -> Vec<usize> {
    let f = &inference.forest;
    (0..f.instances.len())
        .map(|i| {
            let here = f.instance_ref(i).unwrap();
            let origin = f.continuation_origin(here).unwrap();
            assert_eq!(f.continuation_origin(origin), Some(origin));
            assert_eq!(f.instances[i].source, f.instances[origin.index].source);
            origin.index
        })
        .collect()
}

#[test]
fn equal_revisits_share_work_but_preserve_prefixes_and_charge_each_instruction() {
    let code = "r2=*(u32*)(r1+0)\nr0=2\nloop:\nr0=2\nr0=2\ngoto loop";
    // Two instructions, six iterations of three instructions, then a strict prefix.
    let object = xdp(code);
    let (start, _) = object::File::parse(&object[..])
        .unwrap()
        .section_by_name("xdp")
        .unwrap()
        .file_range()
        .unwrap();
    let full = infer(code, 21);
    let f = &full.forest;
    let ids = origins(&full);
    assert!(
        ids.iter().enumerate().any(|(i, &k)| i != k),
        "no shared computation: {ids:?}"
    );
    let [pending] = f.pending.as_slice() else {
        panic!("one unfinished path")
    };
    let at = f.instances[pending.instance.unwrap()].source;
    assert_eq!(at, 16);
    assert_eq!(pending.location, start + 3 * 8);
    let mut path = Vec::new();
    let mut current = pending.instance;
    while let Some(i) = current {
        let step = &f.instances[i];
        path.push(step.arrival);
        if ids[i] != i {
            let old = &f.instances[ids[i]];
            assert_ne!(old.arrival, step.arrival);
            assert_ne!(
                old.predecessor.as_ref().unwrap().predecessor,
                step.predecessor.as_ref().unwrap().predecessor
            );
        }
        current = step.predecessor.as_ref().map(|edge| edge.predecessor);
        assert!(path.len() <= f.instances.len());
    }
    path.sort_unstable();
    path.dedup();
    assert_eq!(path.len(), 8);
    let mut jumps = 0;
    let mut link = pending.migrations.as_deref();
    while let Some(m) = link {
        if m.relation.is_some() {
            jumps += 1;
        }
        link = m.previous.as_deref();
    }
    assert_eq!(jumps, 6);
    assert_eq!(full.references().count(), 1);
    assert_eq!(
        verify(&full, &full, &InputContract::fixed_length(1)).verdict,
        Verdict::Unknown
    );
    let other = infer(code, 20);
    assert!(
        f.continuation_origin(other.forest.instance_ref(0).unwrap())
            .is_none()
    );
    assert_eq!(other.forest.pending[0].location, start + 2 * 8);
}

#[test]
fn same_control_location_does_not_erase_changing_machine_state() {
    let ebpf = infer("r0=0\nloop:\nr0+=1\ngoto loop", 17);
    let origins = origins(&ebpf);
    assert_eq!(origins, (0..origins.len()).collect::<Vec<_>>());
    assert_eq!(ebpf.forest.pending.len(), 1);
    let mut binding = Binding::rv32_raw("0".into(), Rv32Format::Imc);
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 17,
        max_paths: 1,
        ..Limits::default()
    };
    let rv = inference::infer(
        &assemble(".option rvc\nli a0,0\nloop:\naddi a0,a0,1\nj loop"),
        None,
        &binding,
        &limits,
        &[("packet_length".into(), 1)].into(),
    )
    .unwrap();
    rv.validate().unwrap();
    assert_eq!(rv.forest.pending.len(), 1);
    assert_eq!(
        self::origins(&rv),
        (0..rv.forest.instances.len()).collect::<Vec<_>>()
    );
    // Compare the architectural counter with its entry value independently
    // of segment length or of which applications used a local template.
    let entry = rv.forest.entry.as_ref().unwrap();
    let stop = &rv.forest.pending[0].condition.global;
    let term = |state: &inference::GlobalRelation| {
        isla_lib::primop_util::smt_value(
            &state.state["minstret"],
            isla_lib::source_loc::SourceLoc::unknown(),
        )
        .unwrap()
    };
    use isla_lib::smt::{
        SmtResult,
        smtlib::{Exp, bits64},
    };
    let expected = Exp::Bvadd(term(entry).into(), bits64(17, 64).into());
    assert_eq!(stop.check(&Exp::Bool(true)).unwrap(), SmtResult::Sat);
    assert_eq!(
        stop.check(&Exp::Neq(term(stop).into(), expected.into()))
            .unwrap(),
        SmtResult::Unsat
    );
    assert_eq!(
        verify(&ebpf, &rv, &InputContract::fixed_length(1)).verdict,
        Verdict::Unknown
    );
}

#[test]
fn constant_overwrites_recur_but_each_read_uses_its_own_latest_writer() {
    use isla_lib::{
        primop_util::smt_value,
        smt::{SmtResult, smtlib::bits64},
        source_loc::SourceLoc,
    };
    use sailspan::whole_model::inference::{ByteSource, Expression as E};

    let code = "r2=*(u32*)(r1+0)\nr0=7\nloop:\nr3=*(u8*)(r2+0)\n*(u8*)(r2+0)=r0\nr4=*(u8*)(r2+0)\ngoto loop";
    // Stop immediately after a read in the next iteration. Reaching the
    // same input cannot grant the rest of that iteration for free.
    let rounds = 8;
    let inference = infer(code, 2 + 4 * rounds + 1);
    let f = &inference.forest;
    let [cut] = f.pending.as_slice() else {
        panic!("one live loop")
    };
    let last = &f.instances[cut.instance.unwrap()];
    let [last_read] = last.observations.as_slice() else {
        panic!("a single partial read")
    };
    let history = f.history(last_read.reference).unwrap();
    let ids = origins(&inference);
    assert_eq!(history.len(), 1 + 3 * rounds + 1);
    let mut seen = std::collections::BTreeSet::new();
    let mut latest = None;
    let mut reused = false;
    for (index, r) in history.into_iter().enumerate() {
        assert!(seen.insert(r));
        let event = f.occurrence(r).unwrap();
        let here = r.instance;
        if index == 0 {
            assert_eq!(event.event.kind, "context_read");
            continue;
        }
        let prefix = &event.relation.global;
        let actual = smt_value(&event.event.fields["value"], SourceLoc::unknown()).unwrap();
        let expected = if index == 1 {
            smt_value(&prefix.original["packet_0"], SourceLoc::unknown()).unwrap()
        } else {
            bits64(7, 8)
        };
        let equal = E::Eq(Box::new(actual), Box::new(expected));
        assert_eq!(prefix.check(&equal).unwrap(), SmtResult::Sat);
        assert_eq!(
            prefix.check(&E::Not(Box::new(equal))).unwrap(),
            SmtResult::Unsat
        );
        if (index - 1) % 3 == 1 {
            assert_eq!(event.event.kind, "packet_write");
            latest = Some(here);
            reused |= ids[here] != here;
            continue;
        }
        assert_eq!(event.event.kind, "packet_read");
        let reads = f.read_history(r).unwrap();
        let sources = reads[0].byte_sources(0).unwrap();
        match (latest, &sources[0]) {
            (None, ByteSource::Entry) => (),
            (
                Some(writer),
                ByteSource::Write {
                    instance, matches, ..
                },
            ) => {
                assert_eq!(writer, *instance);
                assert_eq!(
                    prefix.check(&E::Not(Box::new(matches.clone()))).unwrap(),
                    SmtResult::Unsat
                );
            }
            _ => panic!("stale byte at observation {index}"),
        }
    }
    assert!(reused, "stable iterations never shared their effects");
    let tree = |pc, kind| {
        inference
            .trees
            .iter()
            .find(|(site, _)| site.pc == pc && site.kind == kind)
            .unwrap()
            .1
    };
    assert_eq!(tree(16, "packet_read").leaves.len(), rounds + 1);
    assert_eq!(tree(24, "packet_write").leaves.len(), rounds);
    assert_eq!(tree(32, "packet_read").leaves.len(), rounds);
}

#[test]
fn a_long_cycle_keeps_reusable_children_for_delayed_visits() {
    let blocks = 23;
    let mut code = String::from("r0=2\nring:\n");
    for i in 1..blocks {
        code.push_str(&format!("r0=2\ngoto next_{i}\nnext_{i}:\n"));
    }
    code.push_str("r0=2\ngoto ring");
    let rounds = 4;
    let result = infer(&code, 1 + 2 * blocks * rounds);
    let forest = &result.forest;
    let origins = origins(&result);
    let mut by_pc = std::collections::BTreeMap::<_, Vec<_>>::new();
    for (i, node) in forest.instances.iter().enumerate() {
        if node.source != 0 && !node.factors.is_empty() {
            by_pc.entry(node.source).or_default().push(origins[i]);
        }
    }
    assert_eq!(by_pc.len(), blocks);
    for (pc, sources) in by_pc {
        assert_eq!(sources.len(), rounds);
        assert!(
            sources
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
                < rounds,
            "did not reuse a visit at {pc}"
        );
    }
    assert_eq!(forest.pending.len(), 1);
    assert_eq!(result.references().count(), 0);
}
