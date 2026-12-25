use super::*;
#[path = "effects/isolated.rs"]
mod isolated;
#[path = "effects/partitions.rs"]
mod partitions;
use sailspan::whole_model::tree_verification::effects::{
    self, Mismatch, Verdict as V, analyze, replay,
};

fn contract() -> InputContract {
    InputContract::fixed_length(8)
}

fn program() -> Example {
    let mut p = Example::new();
    p.exclusive = true;
    p
}

fn stores(writes: &[(u64, u64, u64)]) -> Example {
    let mut p = program();
    for &(offset, width, value) in writes {
        p.append(
            site(1, "packet_write"),
            memory(offset, width, bits(value, 64)),
        );
    }
    p.finish();
    p
}

fn expect(l: &Example, r: &Example, verdict: V) -> effects::Report {
    let c = contract();
    let report = analyze(l, r, &c);
    assert_eq!(report.verdict, verdict, "{report:?}");
    let saved = serde_json::to_value(&report).unwrap();
    let checked = replay(l, r, &c, &saved);
    if verdict == V::Review {
        assert!(report.reason.is_some() && checked.is_err());
        assert!(report.witness.is_none() && report.inputs.is_empty());
    } else {
        checked.unwrap();
    }
    report
}

#[test]
fn dead_header_and_extra_port_reads_disappear_under_a_length_range() {
    let mut p = program();
    for off in [0, 4, 4] {
        p.append(site(3, "packet_read"), memory(off, 2, bits(0, 16)));
    }
    p.finish();
    let mut c = InputContract::new(8);
    c.min_packet_length = 6;
    let plain = stores(&[]);
    let r = analyze(&p, &plain, &c);
    assert_eq!(r.verdict, V::Equivalent, "{r:?}");
    assert_eq!(r.erased[0].packet_reads, 3);
    c.min_packet_length = 5;
    assert_eq!(analyze(&p, &plain, &c).verdict, V::Review);
    p.events.last_mut().unwrap().fields = action(4);
    let mut redirect = program();
    redirect.append(site(10, "finish"), action(4));
    expect(&redirect, &p, V::Equivalent);
}

#[test]
fn each_context_slice_is_validated_independently() {
    let mut p = program();
    p.layout = Some((0x1000, 0x2000));
    p.append(site(1, "packet_read"), memory(0, 1, bits(0, 8)));
    for (off, value) in [(4, 0x1008), (0, 0x1000), (4, 0x1008)] {
        p.append(site(2, "context_read"), memory(off, 4, bits(value, 32)));
    }
    p.finish();
    let plain = stores(&[]);
    let r = expect(&p, &plain, V::Equivalent);
    assert_eq!(r.erased[0].context_reads, 3);
    p.layout = None;
    expect(&p, &plain, V::Review);
    p.layout = Some((0x1001, 0x2000));
    expect(&p, &plain, V::Review);
}

#[test]
fn last_writer_wins_in_little_endian_order() {
    let p = stores(&[(0, 2, 0x1234), (5, 1, 1), (5, 1, 2)]);
    let q = stores(&[(5, 1, 2), (1, 1, 0x12), (0, 1, 0x34)]);
    let r = expect(&p, &q, V::Equivalent);
    assert_eq!(r.erased[0].folded_packet_writes, 3);
    let mut noop = program();
    noop.append(
        site(2, "packet_write"),
        memory(5, 1, noop.entry.inputs["packet_5"].clone()),
    );
    noop.finish();
    expect(&noop, &stores(&[]), V::Equivalent);
    let r = expect(&stores(&[(5, 1, 0)]), &stores(&[]), V::Different);
    assert_ne!(r.inputs[0]["packet_5"], 0);
}

#[test]
fn byte_and_action_witnesses_are_bound_to_the_claim() {
    let l = stores(&[(3, 2, 0x3f00)]);
    let r = stores(&[(3, 2, 0x4000)]);
    let result = expect(&l, &r, V::Different);
    assert_eq!(
        result.witness.as_ref().unwrap().mismatch_kind,
        Mismatch::PacketByte {
            barrier: 0,
            offset: 4,
            left: 63,
            right: 64
        }
    );
    let mut changed = serde_json::to_value(result).unwrap();
    changed["witness"]["right"][0]["packet"]["4"] = 0.into();
    assert!(replay(&l, &r, &contract(), &changed).is_err());
    let mut tx = program();
    tx.append(site(1, "finish"), action(3));
    let r = expect(&tx, &stores(&[]), V::Different);
    assert_eq!(r.witness.unwrap().mismatch_kind, Mismatch::FinishAction);
}

fn lookup(p: &mut Example, key: u64) {
    p.append(
        site(20, "map_lookup"),
        BTreeMap::from([
            ("map_id".into(), bits(0, 64)),
            ("key".into(), bits(key, 32)),
            ("hit".into(), bits(1, 8)),
        ]),
    );
}

#[test]
fn barriers_observe_intermediate_state_and_preserve_payloads() {
    let mut l = program();
    let mut r = program();
    lookup(&mut r, 0);
    for p in [&mut l, &mut r] {
        p.append(site(10, "packet_write"), memory(1, 1, bits(7, 8)));
    }
    lookup(&mut l, 0);
    l.finish();
    r.finish();
    let w = expect(&l, &r, V::Different).witness.unwrap();
    assert!(matches!(
        w.mismatch_kind,
        Mismatch::PacketByte {
            barrier: 0,
            offset: 1,
            ..
        }
    ));
    let mut other = program();
    lookup(&mut other, 1);
    other.finish();
    assert_eq!(
        expect(&r, &other, V::Different)
            .witness
            .unwrap()
            .mismatch_kind,
        Mismatch::BarrierPayload { barrier: 0 }
    );
    let mut key = program();
    key.append(
        Site {
            ordinal: 1,
            ..site(3, "packet_read")
        },
        memory(0, 1, bits(0, 8)),
    );
    key.finish();
    assert_eq!(
        expect(&key, &stores(&[]), V::Different)
            .witness
            .unwrap()
            .mismatch_kind,
        Mismatch::BarrierSequence
    );
}

#[test]
fn incomplete_or_unsupported_histories_cannot_refute() {
    let plain = stores(&[]);
    let mut other = stores(&[(7, 2, 0)]);
    expect(&plain, &other, V::Review);
    other = stores(&[]);
    other.exclusive = false;
    expect(&plain, &other, V::Review);
    for kind in ["context_write", "rodata_read"] {
        let mut p = program();
        p.append(site(1, kind), memory(0, 1, bits(0, 8)));
        p.finish();
        expect(&plain, &p, V::Review);
    }
    let mut p = stores(&[]);
    p.pending = Some(p.entry.arm(p.entry.bit(0), true));
    expect(&plain, &p, V::Review);
    let mut c = contract();
    c.fixed_inputs.insert("packet_0".into(), 0);
    assert_eq!(analyze(&plain, &p, &c).verdict, V::Equivalent);
}

#[test]
fn no_guessing_a_symbolic_write_location() {
    let mut p = program();
    p.entry.defs.push(Def::DefineConst(
        local(),
        E::ZeroExtend(
            63,
            E::Extract(
                0,
                0,
                E::Var(match p.entry.inputs["packet_0"] {
                    Value::Symbolic(s) => s,
                    _ => unreachable!(),
                })
                .into(),
            )
            .into(),
        ),
    ));
    let mut fields = memory(0, 1, bits(0, 8));
    fields.insert("offset".into(), Value::Symbolic(local()));
    p.append(site(1, "packet_write"), fields);
    p.finish();
    let plain = stores(&[]);
    let r = expect(&p, &plain, V::Review);
    assert!(r.reason.unwrap().contains("symbolic packet write"));
    let mut c = contract();
    c.fixed_inputs.insert("packet_0".into(), 0);
    assert_eq!(analyze(&p, &plain, &c).verdict, V::Equivalent);
}

#[test]
fn every_active_alternative_needs_a_peer_in_both_directions() {
    let alternatives = |actions: &[u64]| {
        let mut p = program();
        for &a in actions {
            p.push(site(1, "finish"), None, p.entry.clone(), action(a));
        }
        p
    };
    let p = alternatives(&[1, 2]);
    expect(&p, &alternatives(&[2, 1, 2]), V::Equivalent);
    let q = alternatives(&[2, 1, 3]);
    let w = expect(&p, &q, V::Different).witness.unwrap();
    assert!(!w.from_left);
    assert_eq!(w.source_terminal, 2);
    assert!(expect(&q, &p, V::Different).witness.unwrap().from_left);
}

#[test]
fn an_ordered_store_remains_visible_and_supplies_later_bytes() {
    let mut p = program();
    let mut q = program();
    for side in [&mut p, &mut q] {
        side.append(
            Site {
                ordinal: 1,
                ..site(1, "packet_write")
            },
            memory(0, 1, bits(42, 8)),
        );
    }
    p.append(site(2, "packet_write"), memory(0, 1, bits(42, 8)));
    p.finish();
    q.finish();
    let r = expect(&p, &q, V::Equivalent);
    assert_eq!(r.erased[1].folded_packet_writes, 0);
    expect(&q, &stores(&[(0, 1, 42)]), V::Different);
}

#[test]
fn guards_can_select_different_peers_for_one_source() {
    let mut p = program();
    for yes in [true, false] {
        p.push(
            site(3, "finish"),
            None,
            p.entry.arm(p.entry.bit(0), yes),
            action(1),
        );
    }
    expect(&stores(&[]), &p, V::Equivalent);
    p.events[1].fields = action(2);
    let r = expect(&stores(&[]), &p, V::Different);
    assert_eq!(r.inputs[0]["packet_0"] & 1, 0);
}
