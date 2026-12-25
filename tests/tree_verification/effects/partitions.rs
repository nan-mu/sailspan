use super::*;
use effects::{Options, analyze_with, replay_with};

const PARTITION: Options = Options {
    maps: None,
    partition_packet_writes: true,
};

fn variable(offsets: [u64; 2], widths: [u64; 2]) -> Example {
    let mut p = program();
    let mut write = memory(0, 1, bits(42, 64));
    for (i, (field, values, width)) in [("offset", offsets, 64), ("width", widths, 8)]
        .into_iter()
        .enumerate()
    {
        let sym = Sym::from_u32(1100 + i as u32);
        p.entry.defs.push(Def::DefineConst(
            sym,
            E::Ite(
                p.entry.bit(0).into(),
                bits64(values[1], width).into(),
                bits64(values[0], width).into(),
            ),
        ));
        write.insert(field.into(), Value::Symbolic(sym));
    }
    p.append(site(1, "packet_write"), write);
    p.finish();
    p
}

fn branches(change: Option<u64>) -> Example {
    let mut p = program();
    for (offset, width, yes) in [(0, 1, false), (3, 2, true)] {
        let arm = p.entry.arm(p.entry.bit(0), yes);
        let value = if yes { change.unwrap_or(42) } else { 42 };
        let write = p.push(
            site(1, "packet_write"),
            None,
            arm.clone(),
            memory(offset, width, bits(value, 64)),
        );
        p.push(site(2, "finish"), Some(write), arm, action(1));
    }
    p
}

#[test]
fn disjoint_joint_tuples_are_exhaustive_and_bound_to_replay() {
    let p = variable([0, 3], [1, 2]);
    let q = branches(None);
    assert_eq!(analyze(&p, &q, &contract()).verdict, V::Review);
    let r = analyze_with(&p, &q, &contract(), PARTITION);
    assert_eq!(r.verdict, V::Equivalent, "{r:?}");
    // The split does not count prefix writes twice.
    assert_eq!(r.erased[0].folded_packet_writes, 1);
    let choices = &r.packet_partitions.as_ref().unwrap()[0][0].alternatives;
    assert_eq!(
        choices
            .iter()
            .map(|v| (v[0].offset, v[0].width))
            .collect::<Vec<_>>(),
        [(0, 1), (3, 2)]
    );
    let mut saved = serde_json::to_value(&r).unwrap();
    replay_with(&p, &q, &contract(), PARTITION, &saved).unwrap();
    assert!(replay(&p, &q, &contract(), &saved).is_err());
    saved["packet_partitions"][0][0]["alternatives"]
        .as_array_mut()
        .unwrap()
        .pop();
    assert!(replay_with(&p, &q, &contract(), PARTITION, &saved).is_err());
}

#[test]
fn the_pinned_witness_uses_the_active_partition_of_the_original_terminal() {
    let p = variable([0, 3], [1, 2]);
    let q = branches(Some(43));
    let r = analyze_with(&p, &q, &contract(), PARTITION);
    assert_eq!(r.verdict, V::Different, "{r:?}");
    assert_eq!(r.inputs[0]["packet_0"] & 1, 1);
    let w = r.witness.as_ref().unwrap();
    assert!(w.from_left && w.source_terminal == 1);
    assert_eq!(
        w.mismatch_kind,
        Mismatch::PacketByte {
            barrier: 0,
            offset: 3,
            left: 42,
            right: 43
        }
    );
    let saved = serde_json::to_value(&r).unwrap();
    replay_with(&p, &q, &contract(), PARTITION, &saved).unwrap();

    let missing = stores(&[(0, 1, 42)]);
    let r = analyze_with(&p, &missing, &contract(), PARTITION);
    assert_eq!(r.verdict, V::Different);
    assert_eq!(r.inputs[0]["packet_0"] & 1, 1);
}

#[test]
fn symbolically_out_of_range_and_overflowing_arms_do_not_disappear() {
    for (off, width) in [(7, 2), (u64::MAX, 1), (2, 3)] {
        let p = variable([0, off], [1, width]);
        let r = analyze_with(&p, &p, &contract(), PARTITION);
        assert_eq!(r.verdict, V::Review);
        assert!(
            r.reason
                .unwrap()
                .contains(if width == 3 { "width" } else { "bounds" })
        );
    }
}

fn choices(n: u32, independent: bool) -> Example {
    let mut p = program();
    for i in 0..n {
        let variable = Sym::from_u32(1100 + i);
        let b = p.entry.bit(if independent { i } else { 0 });
        p.entry.defs.push(Def::DefineConst(
            variable,
            E::Ite(b.into(), bits64(1, 64).into(), bits64(0, 64).into()),
        ));
    }
    for i in 0..n {
        let mut write = memory(0, 1, bits(u64::from(i), 64));
        write.insert("offset".into(), Value::Symbolic(Sym::from_u32(1100 + i)));
        p.append(site(3, "packet_write"), write);
    }
    p.finish();
    p
}

#[test]
fn the_budget_applies_to_feasible_tuples_not_the_cartesian_product() {
    let joined = choices(7, false);
    let r = analyze_with(&joined, &joined, &contract(), PARTITION);
    assert_eq!(r.verdict, V::Equivalent, "{r:?}");
    assert_eq!(r.packet_partitions.unwrap()[0][0].alternatives.len(), 2);
    let boundary = choices(6, true);
    let r = analyze_with(&boundary, &boundary, &contract(), PARTITION);
    assert_eq!(r.verdict, V::Equivalent);
    assert_eq!(
        r.packet_partitions.as_ref().unwrap()[0][0]
            .alternatives
            .len(),
        64
    );
    replay_with(
        &boundary,
        &boundary,
        &contract(),
        PARTITION,
        &serde_json::to_value(r).unwrap(),
    )
    .unwrap();
    let independent = choices(7, true);
    let r = analyze_with(&independent, &independent, &contract(), PARTITION);
    assert_eq!(r.verdict, V::Review);
    assert!(r.reason.unwrap().contains("partition budget"));
    assert!(r.inputs.is_empty() && r.witness.is_none());
}
