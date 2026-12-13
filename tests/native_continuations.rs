//! Reusing an expansion cannot change the executions the forest describes.
#[path = "common/assembly.rs"]
mod assembly;
use assembly::{assemble, xdp};
use object::{Object, ObjectSection};
use sailspan::whole_model::{
    Binding, Isa, Limits,
    inference::{Inference, analyze_xdp},
    rv32,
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
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let limits = Limits {
        packet_capacity: 1,
        max_steps: 17,
        max_paths: 1,
        ..Limits::default()
    };
    let rv = rv32::infer(
        &assemble("li a0,0\nloop:\naddi a0,a0,1\nj loop"),
        None,
        &binding,
        &limits,
        &[("packet_length".into(), 1)].into(),
    )
    .unwrap();
    rv.validate().unwrap();
    assert_eq!(rv.forest.pending.len(), 1);
    for id in 0..rv.forest.migrations.len() {
        assert_eq!(rv.forest.continuation_origin(id), Some(id));
    }
    let path = rv.forest.result_history(rv.forest.pending[0]).unwrap();
    assert_eq!(
        path.iter()
            .filter(|&&id| rv.forest.migrations[id].step.is_some())
            .count(),
        17
    );
    assert_eq!(
        verify(&ebpf, &rv, &InputContract::fixed_length(1)).verdict,
        Verdict::Unknown
    );
}
