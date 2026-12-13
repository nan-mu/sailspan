//! One semantic test for both native producers, using LLVM at test time.
#![cfg(feature = "length-study")]
#[path = "common/assembly.rs"]
mod assembly;
use isla_lib::executor::TaskId;
use sailspan::whole_model::{
    Binding, Isa, Limits,
    inference::analyze_xdp,
    rv32,
    tree_verification::{
        InputContract, ObservationIndex,
        lengths::{Class, Coverage, Hull, cover, lower_bound, replay},
    },
};
use std::collections::BTreeMap;

fn actions<I: ObservationIndex>(p: &I, r: I::Ref) -> Class<'_, I::Scope, ()> {
    let event = p.occurrence(r).ok_or("missing exit")?;
    Ok(((), vec![(I::prefix(event), &I::fields(event)["action"])]))
}

fn check(p: &impl ObservationIndex) {
    let domain = InputContract::new(4);
    let start = TaskId::fresh().as_usize();
    let yes = cover(p, &domain, &[1, 2], 0, actions);
    assert!(matches!(yes, Coverage::Covered(_)), "{yes:?}");
    replay(p, &domain, &[2, 1], actions, &yes).unwrap();
    let mut examples = Vec::new();
    for (n, expected) in [(1, 3), (2, 2)] {
        let no = cover(p, &domain, &[n], 0, actions);
        let Coverage::Uncovered(gap) = &no else {
            panic!("{no:?}")
        };
        examples.push(gap.clone());
        assert_eq!(gap.fields, [(64, expected)]);
        assert_eq!(gap.source["packet_length"] < 2, expected == 2);
        replay(p, &domain, &[n], actions, &no).unwrap();
        assert!(replay(p, &domain, &[1, 2], actions, &no).is_err());
    }
    let bound = lower_bound(p, &domain, &examples, actions).unwrap();
    assert_eq!(
        bound.hulls,
        [Hull { first: 2, last: 4 }, Hull { first: 0, last: 1 }]
    );
    assert_eq!(bound.disjoint.len(), 2);
    assert_eq!(TaskId::fresh().as_usize(), start + 1);
}

#[test]
fn two_bytes_are_the_first_length_enabling_the_other_return() {
    let limits = Limits {
        packet_capacity: 4,
        ..Limits::default()
    };
    let object = assembly::xdp(
        "
        r0 = 2
        r2 = *(u32 *)(r1 + 4)
        r1 = *(u32 *)(r1 + 0)
        r1 += 2
        if r1 > r2 goto done
        r0 = 3
    done:
        exit",
    );
    let machine = assembly::assemble(
        "
        .option rvc
        lw a1, 0(a0)
        lw a2, 4(a0)
        addi a1, a1, 2
        li a0, 2
        bltu a2, a1, done
        li a0, 3
    done:
        ret",
    );
    let mut binding = Binding::new(Isa::Rv32, "0".into());
    binding.code_base = 0x8000;
    binding.ctx_base = 0x30000;
    binding.stack_top = 0x40000;
    let a = analyze_xdp(&object, &limits, None).unwrap();
    let b = rv32::infer(&machine, None, &binding, &limits, &BTreeMap::new()).unwrap();
    check(&a);
    check(&b);
}
