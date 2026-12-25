use super::*;
use effects::{MapIsolation, Options, analyze_with, replay_with};

const EXCLUSIVE: Options = Options {
    maps: Some(MapIsolation::EXCLUSIVE),
    partition_packet_writes: false,
};

fn domain(bytes: u32) -> InputContract {
    let mut c = contract();
    c.map = Some(MapContract {
        id: 7,
        kind: MapKind::Array,
        entries: 2,
        value_bytes: bytes,
    });
    c.fixed_inputs.insert("map_value_0".into(), 0x12345678);
    c.fixed_inputs.insert("map_value_1".into(), 0x01234567);
    c
}

fn start(c: &InputContract) -> Example {
    let mut p = program();
    for (name, &value) in &c.fixed_inputs {
        let width = if name.starts_with("map_value_") {
            c.map.as_ref().unwrap().value_bytes * 8
        } else if name.starts_with("map_present_") {
            1
        } else {
            32
        };
        p.entry.inputs.insert(name.clone(), bits(value, width));
    }
    p
}

fn pair(key: Value) -> Fields {
    Fields::from([("map_id".into(), bits(7, 64)), ("key".into(), key)])
}

fn request(p: &mut Example, key: Value, hit: bool) {
    let mut call = pair(key.clone());
    call.insert("helper_id".into(), bits(1, 64));
    p.append(site(12, "helper_call"), call);
    let mut result = pair(key);
    result.insert("hit".into(), bits(u64::from(hit), 8));
    p.append(
        Site {
            ordinal: 2,
            ..site(12, "map_lookup")
        },
        result,
    );
}

fn access(p: &mut Example, key: Value, write: bool, offset: u64, width: u64, value: u64) {
    let mut fields = pair(key);
    fields.extend(memory(offset, width, bits(value, 64)));
    p.append(
        site(20, if write { "map_write" } else { "map_read" }),
        fields,
    );
}

fn word(c: &InputContract, split: bool, value: u64) -> Example {
    let mut p = start(c);
    request(&mut p, bits(0, 32), true);
    let len = c.map.as_ref().unwrap().value_bytes as u64;
    for (write, v) in [(false, 0x12345678), (true, value)] {
        if split {
            for i in (0..len).rev() {
                access(&mut p, bits(0, 32), write, i, 1, (v >> (i * 8)) & 255);
            }
        } else {
            access(&mut p, bits(0, 32), write, 0, len, v);
        }
    }
    p.finish();
    p
}

fn checked(l: &Example, r: &Example, c: &InputContract, verdict: V) -> effects::Report {
    let report = analyze_with(l, r, c, EXCLUSIVE);
    assert_eq!(report.verdict, verdict, "{report:?}");
    let saved = serde_json::to_value(&report).unwrap();
    assert!(replay(l, r, c, &saved).is_err());
    let receipt = replay_with(l, r, c, EXCLUSIVE, &saved);
    if verdict == V::Review {
        assert!(receipt.is_err());
        assert!(report.reason.is_some() && report.witness.is_none() && report.inputs.is_empty());
    } else {
        assert_eq!(receipt.unwrap().verdict, verdict);
    }
    report
}

#[test]
fn groups_reuse_live_slot_validation_for_noninitial_nonincrementing_updates() {
    use sailspan::whole_model::tree_verification::paired::{
        self,
        Verdict::{Conditional, Review},
    };
    let c = domain(4);
    let make = |split: bool, stale: bool, wrong: bool| {
        let mut p = start(&c);
        request(&mut p, bits(0, 32), true);
        access(&mut p, bits(0, 32), true, 0, 4, 0x45012367);
        request(&mut p, bits(0, 32), true);
        for (write, value) in [
            (false, if stale { 0x12345678 } else { 0x45012367 }),
            (true, if wrong { 0x04030202 } else { 0x04030201 }),
        ] {
            if split {
                for i in 0..4 {
                    access(&mut p, bits(0, 32), write, i, 1, (value >> (i * 8)) & 255);
                }
            } else {
                access(&mut p, bits(0, 32), write, 0, 4, value);
            }
        }
        p.finish();
        p
    };
    let wide = make(false, false, false);
    let narrow = make(true, false, false);
    let opts = paired::GroupOptions {
        packet_bytes: false,
        maps: EXCLUSIVE.maps,
    };
    assert_eq!(paired::analyze(&wide, &narrow, &c).verdict, Review);
    checked(&wide, &narrow, &c, V::Equivalent);
    for (left, right) in [(&wide, &narrow), (&narrow, &wide)] {
        let r = paired::analyze_with(left, right, &c, opts);
        assert_eq!(r.verdict, Conditional, "{r:?}");
        let report = serde_json::to_value(r).unwrap();
        let blocks = &report["pairs"][0]["edges"];
        assert_eq!(blocks.to_string().matches("MapBytes").count(), 2);
        assert!(!blocks.to_string().contains("Counter32"));
    }
    // No pairing can justify two matching but stale reads.
    let stale = paired::analyze_with(
        &make(false, true, false),
        &make(true, true, false),
        &c,
        opts,
    );
    assert_eq!(stale.verdict, Review);
    assert!(stale.reason.unwrap().contains("read byte source"));
    assert_eq!(
        paired::analyze_with(&wide, &make(true, false, true), &c, opts).verdict,
        Review
    );
    let shared = paired::GroupOptions {
        maps: Some(MapIsolation {
            single_live_pointer: false,
            ..MapIsolation::EXCLUSIVE
        }),
        ..opts
    };
    assert_eq!(
        paired::analyze_with(&wide, &narrow, &c, shared).verdict,
        Review
    );
}

#[test]
fn arbitrary_word_updates_preserve_strict_audit_and_require_a_separate_grant() {
    for (width, value) in [(4, 0x8899aabb), (8, 0xfedcba9876543210)] {
        let c = domain(width);
        let wide = word(&c, false, value);
        let narrow = word(&c, true, value);
        let strict = analyze(&wide, &narrow, &c);
        assert_eq!(strict.verdict, V::Different);
        assert_eq!(
            strict.witness.as_ref().unwrap().mismatch_kind,
            Mismatch::BarrierSequence
        );
        assert!(strict.map_refinement.is_none());
        let strict = serde_json::to_value(strict).unwrap();
        replay(&wide, &narrow, &c, &strict).unwrap();
        assert!(replay_with(&wide, &narrow, &c, EXCLUSIVE, &strict).is_err());
        let result = checked(&wide, &narrow, &c, V::Equivalent);
        assert_eq!(result.erased[0].map_reads, 1);
        assert_eq!(result.erased[1].folded_map_writes, width as usize);
        let saved = serde_json::to_value(result).unwrap();
        for field in [
            "/map_refinement/grant/single_live_pointer",
            "/map_refinement/requires/0",
            "/map_refinement/contract/id",
            "/map_refinement/histories/0/0/barriers/1",
            "/map_refinement/histories/1/0/lookups/0/accesses/1/location/offset",
            "/erased/1/folded_map_writes",
        ] {
            let mut changed = saved.clone();
            *changed.pointer_mut(field).unwrap() = serde_json::Value::Null;
            assert!(replay_with(&wide, &narrow, &c, EXCLUSIVE, &changed).is_err());
        }
        checked(&narrow, &wide, &c, V::Equivalent);
    }
}

#[test]
fn a_missing_or_changed_byte_refutes_the_claim_at_finish() {
    let c = domain(4);
    let value = 0x88776655;
    let wide = word(&c, false, value);
    for missing in [false, true] {
        let mut narrow = word(&c, true, if missing { value } else { value ^ 1 });
        if missing {
            // The low byte is the last store in this descending split.
            narrow.events.truncate(9);
            narrow.trees.get_mut(&site(20, "map_write")).unwrap().pop();
            narrow.trees.remove(&site(900, "finish"));
            narrow.finish();
        }
        let result = checked(&wide, &narrow, &c, V::Different);
        assert_eq!(
            result.witness.as_ref().unwrap().mismatch_kind,
            Mismatch::MapByte {
                barrier: 2,
                map_id: 7,
                key: 0,
                offset: 0,
                left: 0x55,
                right: if missing { 0x78 } else { 0x54 }
            }
        );
        let mut saved = serde_json::to_value(result).unwrap();
        saved["witness"]["right"][2]["maps"][0]["bytes"][0] = 0x55.into();
        assert!(replay_with(&wide, &narrow, &c, EXCLUSIVE, &saved).is_err());
    }
}

#[test]
fn repeated_lookup_inherits_the_updated_bytes_but_observes_each_intermediate_state() {
    let c = domain(4);
    let make = |early: bool, stale: bool| {
        let mut p = start(&c);
        let key = bits(0, 32);
        request(&mut p, key.clone(), true);
        if early {
            access(&mut p, key.clone(), true, 0, 4, 0x44332211);
            access(&mut p, key.clone(), true, 1, 2, 0x8877);
            access(&mut p, key.clone(), false, 0, 4, 0x44887711);
        }
        request(&mut p, bits(1, 32), true);
        access(&mut p, bits(1, 32), false, 0, 4, 0x01234567);
        access(&mut p, bits(1, 32), true, 0, 1, 0x99);
        request(&mut p, key.clone(), true);
        if early {
            access(
                &mut p,
                key.clone(),
                false,
                1,
                2,
                if stale { 0x3456 } else { 0x8877 },
            );
        }
        access(&mut p, key.clone(), true, 0, 4, 0x12345678);
        access(&mut p, key, false, 0, 4, 0x12345678);
        p.finish();
        p
    };
    let l = make(true, false);
    checked(&l, &l, &c, V::Equivalent);
    let report = checked(&l, &make(false, false), &c, V::Different);
    assert!(matches!(
        report.witness.unwrap().mismatch_kind,
        Mismatch::MapByte {
            barrier: 2,
            key: 0,
            ..
        }
    ));
    let stale = checked(&l, &make(true, true), &c, V::Review);
    assert!(stale.reason.unwrap().contains("read byte source"));
}

#[test]
fn unauthorized_aliased_or_concurrent_storage_never_gets_a_ticket() {
    let c = domain(4);
    let p = word(&c, false, 0);
    let grant = MapIsolation::EXCLUSIVE;
    for maps in [
        MapIsolation {
            exclusive_storage: false,
            ..grant
        },
        MapIsolation {
            single_live_pointer: false,
            ..grant
        },
        MapIsolation {
            no_concurrent_modification: false,
            ..grant
        },
    ] {
        let options = Options {
            maps: Some(maps),
            ..EXCLUSIVE
        };
        let result = analyze_with(&p, &p, &c, options);
        assert_eq!(result.verdict, V::Review);
        assert!(result.reason.unwrap().contains("single live pointer"));
    }
    for (event, field, value) in [
        (0, "helper_id", bits(2, 64)),
        (1, "map_id", bits(8, 64)),
        (1, "key", bits(1, 32)),
        (1, "hit", bits(0, 8)),
        (2, "key", bits(1, 32)),
        (2, "value", bits(0, 64)),
        (3, "map_id", bits(8, 64)),
        (3, "key", bits(1, 32)),
        (3, "offset", bits(1, 64)),
        (3, "offset", bits(u64::MAX, 64)),
        (3, "width", bits(8, 8)),
    ] {
        let mut bad = word(&c, false, 0);
        bad.events[event].fields.insert(field.into(), value);
        checked(&bad, &p, &c, V::Review);
    }
    let mut q = start(&c);
    request(&mut q, bits(0, 32), true);
    request(&mut q, bits(1, 32), true);
    access(&mut q, bits(0, 32), true, 0, 1, 1);
    q.finish();
    checked(&q, &p, &c, V::Review);
}

#[test]
fn misses_are_ordered_and_revoke_the_previous_grant() {
    let c = domain(4);
    for access_after in [None, Some(false), Some(true)] {
        let mut p = start(&c);
        request(&mut p, bits(0, 32), true);
        request(&mut p, bits(2, 32), false);
        if let Some(write) = access_after {
            access(&mut p, bits(0, 32), write, 0, 4, 0x12345678);
        }
        p.finish();
        if access_after.is_some() {
            checked(&p, &p, &c, V::Review);
        } else {
            checked(&p, &p, &c, V::Equivalent);
            let mut q = start(&c);
            request(&mut q, bits(0, 32), true);
            q.finish();
            let result = checked(&p, &q, &c, V::Different);
            assert_eq!(
                result.witness.unwrap().mismatch_kind,
                Mismatch::BarrierSequence
            );
        }
    }
}

#[test]
fn symbolic_hash_key_tracks_the_unique_live_slot_and_proves_the_read_source() {
    let mut c = domain(4);
    c.map.as_mut().unwrap().kind = MapKind::Hash;
    for i in [0, 1] {
        c.fixed_inputs.insert(format!("map_present_{i}"), 1);
        c.fixed_inputs.insert(format!("map_key_{i}"), i);
    }
    let make = |split: bool, wrong: bool| {
        let mut p = start(&c);
        let choice = p.entry.bit(0);
        p.entry.defs.push(Def::DefineConst(
            local(),
            E::Ite(
                choice.clone().into(),
                bits64(1, 32).into(),
                bits64(0, 32).into(),
            ),
        ));
        let v = Sym::from_u32(1001);
        p.entry.defs.push(Def::DefineConst(
            v,
            E::Ite(
                choice.into(),
                bits64(if wrong { 0 } else { 0x01234567 }, 32).into(),
                bits64(0x12345678, 32).into(),
            ),
        ));
        let key = Value::Symbolic(local());
        request(&mut p, key.clone(), true);
        let mut fields = pair(key.clone());
        fields.extend(memory(0, 4, Value::Symbolic(v)));
        p.append(site(20, "map_read"), fields);
        if split {
            for i in 0..4 {
                access(&mut p, key.clone(), true, i, 1, i);
            }
        } else {
            access(&mut p, key, true, 0, 4, 0x03020100);
        }
        p.finish();
        p
    };
    let good = make(false, false);
    checked(&good, &make(true, false), &c, V::Equivalent);
    checked(&good, &make(true, true), &c, V::Review);
}

#[test]
fn optional_reads_and_noop_stores_require_the_exact_entry_and_live_key() {
    let c = domain(4);
    let mut plain = start(&c);
    request(&mut plain, bits(0, 32), true);
    plain.finish();
    let mut reads = start(&c);
    request(&mut reads, bits(0, 32), true);
    access(&mut reads, bits(0, 32), false, 1, 2, 0x3456);
    access(&mut reads, bits(0, 32), false, 3, 1, 0x12);
    access(&mut reads, bits(0, 32), true, 1, 2, 0x3456);
    reads.finish();
    let r = checked(&reads, &plain, &c, V::Equivalent);
    assert_eq!(
        (r.erased[0].map_reads, r.erased[0].folded_map_writes),
        (2, 1)
    );
    let mut other = start(&c);
    request(&mut other, bits(1, 32), true);
    other.finish();
    let r = checked(&plain, &other, &c, V::Different);
    assert_eq!(
        r.witness.unwrap().mismatch_kind,
        Mismatch::BarrierPayload { barrier: 0 }
    );
    let mut orphan = start(&c);
    access(&mut orphan, bits(0, 32), false, 0, 4, 0x12345678);
    orphan.finish();
    checked(&orphan, &orphan, &c, V::Review);
}

#[test]
fn all_splits_at_a_lookup_agree_with_the_concrete_intermediate_bytes() {
    let c = domain(4);
    let old = 0x12345678u32.to_le_bytes();
    // Two bytes change and two keep their entry values. Moving one of
    // the latter across the lookup leaves every visible snapshot intact.
    let new = 0x123d56a5u32.to_le_bytes();
    for wide_first in [false, true] {
        let mut wide = start(&c);
        for first in [true, false] {
            request(&mut wide, bits(0, 32), true);
            if first == wide_first {
                access(
                    &mut wide,
                    bits(0, 32),
                    true,
                    0,
                    4,
                    u32::from_le_bytes(new).into(),
                );
            }
        }
        wide.finish();
        let left = if wide_first { new } else { old };
        for mask in 0..16 {
            let mut narrow = start(&c);
            let mut right = old;
            for first in [true, false] {
                request(&mut narrow, bits(0, 32), true);
                for (i, &v) in new.iter().enumerate() {
                    if (mask & (1 << i) != 0) == first {
                        access(&mut narrow, bits(0, 32), true, i as u64, 1, v.into());
                        if first {
                            right[i] = v;
                        }
                    }
                }
            }
            narrow.finish();
            let result = analyze_with(&wide, &narrow, &c, EXCLUSIVE);
            if let Some(i) = (0..4).find(|&i| left[i] != right[i]) {
                assert_eq!(result.verdict, V::Different, "{mask}: {result:?}");
                assert_eq!(
                    result.witness.as_ref().unwrap().mismatch_kind,
                    Mismatch::MapByte {
                        barrier: 2,
                        map_id: 7,
                        key: 0,
                        offset: i,
                        left: left[i].into(),
                        right: right[i].into()
                    }
                );
            } else {
                assert_eq!(result.verdict, V::Equivalent, "{mask}: {result:?}");
            }
            replay_with(
                &wide,
                &narrow,
                &c,
                EXCLUSIVE,
                &serde_json::to_value(result).unwrap(),
            )
            .unwrap();
        }
    }
}

#[test]
fn ordered_packet_access_observes_the_map_before_a_restoring_store() {
    let c = domain(4);
    let make = |change: bool, ordinal| {
        let mut p = start(&c);
        request(&mut p, bits(0, 32), true);
        if change {
            access(&mut p, bits(0, 32), true, 1, 1, 0x80);
        }
        p.append(
            Site {
                ordinal,
                ..site(9, "packet_read")
            },
            memory(0, 1, p.entry.inputs["packet_0"].clone()),
        );
        access(&mut p, bits(0, 32), true, 1, 1, 0x56);
        p.finish();
        p
    };
    let r = checked(&make(true, 1), &make(false, 1), &c, V::Different);
    assert_eq!(
        r.witness.unwrap().mismatch_kind,
        Mismatch::MapByte {
            barrier: 2,
            map_id: 7,
            key: 0,
            offset: 1,
            left: 0x80,
            right: 0x56
        }
    );
    checked(&make(true, 0), &make(false, 0), &c, V::Equivalent);
}

#[test]
fn a_later_symbolic_lookup_may_alias_an_earlier_update_on_only_one_input_arm() {
    let c = domain(4);
    let make = |wrong: bool| {
        let mut p = start(&c);
        let choice = p.entry.bit(0);
        let selected = Value::Symbolic(local());
        let first = Sym::from_u32(1010);
        let last = Sym::from_u32(1011);
        for (sym, yes, no) in [
            (local(), 1, 0),
            (first, 0x01234567, 0xdeadbeef),
            (
                last,
                0xdeadbeef,
                if wrong { 0xdeadbeef } else { 0xdeadbe42 },
            ),
        ] {
            p.entry.defs.push(Def::DefineConst(
                sym,
                E::Ite(
                    choice.clone().into(),
                    bits64(yes, 32).into(),
                    bits64(no, 32).into(),
                ),
            ));
        }
        request(&mut p, bits(0, 32), true);
        access(&mut p, bits(0, 32), true, 0, 4, 0xdeadbeef);
        request(&mut p, selected.clone(), true);
        let read = |p: &mut Example, key: Value, sym| {
            let mut fields = pair(key);
            fields.extend(memory(0, 4, Value::Symbolic(sym)));
            p.append(site(20, "map_read"), fields);
        };
        read(&mut p, selected.clone(), first);
        access(&mut p, selected, true, 0, 1, 0x42);
        request(&mut p, bits(0, 32), true);
        read(&mut p, bits(0, 32), last);
        p.finish();
        p
    };
    let good = make(false);
    checked(&good, &good, &c, V::Equivalent);
    checked(&good, &make(true), &c, V::Review);
}

#[test]
fn varying_map_offsets_are_not_authorized_by_packet_partitions() {
    let c = domain(4);
    let mut p = start(&c);
    p.entry.defs.push(Def::DefineConst(
        local(),
        E::Ite(
            p.entry.bit(0).into(),
            bits64(1, 64).into(),
            bits64(0, 64).into(),
        ),
    ));
    request(&mut p, bits(0, 32), true);
    access(&mut p, bits(0, 32), true, 0, 1, 1);
    p.events[2]
        .fields
        .insert("offset".into(), Value::Symbolic(local()));
    p.finish();
    let r = analyze_with(
        &p,
        &p,
        &c,
        Options {
            partition_packet_writes: true,
            ..EXCLUSIVE
        },
    );
    assert_eq!(r.verdict, V::Review);
    assert!(r.reason.unwrap().contains("symbolic map access"));
}
