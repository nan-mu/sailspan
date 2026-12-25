use super::*;
use sailspan::whole_model::tree_verification::paired::{self, Verdict::*, analyze};

fn analyze_packet_bytes(l: &Example, r: &Example, c: &InputContract) -> paired::Report {
    paired::analyze_with(
        l,
        r,
        c,
        paired::GroupOptions {
            packet_bytes: true,
            maps: None,
        },
    )
}

fn transfers(kind: &'static str, ops: &[(u64, u64, u64)]) -> Example {
    let mut p = Example::new();
    p.exclusive = true;
    for &(off, n, v) in ops {
        p.append(site(1, kind), memory(off, n, bits(v, 64)));
    }
    p.finish();
    p
}

#[test]
fn ordered_packet_bytes_use_a_separate_alphabet_and_consume_whole_transfers() {
    let c = InputContract::fixed_length(8);
    for kind in ["packet_read", "packet_write"] {
        for n in [2, 4, 8] {
            let bytes = (0..n).map(|i| (i, 1, 0xa0 + i)).collect::<Vec<_>>();
            let value = bytes.iter().map(|(i, _, b)| b << (8 * i)).sum();
            let wide = transfers(kind, &[(0, n, value)]);
            let narrow = transfers(kind, &bytes);
            for (l, r) in [(&wide, &narrow), (&narrow, &wide)] {
                let old = analyze(l, r, &c);
                let legacy = kind == "packet_read" && n == 2;
                assert_eq!(old.verdict, if legacy { Conditional } else { Review });
                let r = analyze_packet_bytes(l, r, &c);
                assert_eq!(r.verdict, Conditional, "{r:?}");
                let report = serde_json::to_value(r).unwrap();
                assert_eq!(report["projection"], "ordered-contiguous-groups-v2");
                let block = &report["pairs"][0]["edges"][0]["block"];
                if legacy {
                    assert!(block.get("Packet16").is_some());
                } else {
                    assert_eq!(block["PacketBytes"]["width"], n);
                    assert_eq!(block["PacketBytes"]["write"], kind == "packet_write");
                }
            }
        }
    }
}

#[test]
fn split_stores_cannot_cross_a_read_or_reuse_a_byte() {
    let c = InputContract::fixed_length(8);
    let wide = transfers("packet_write", &[(0, 4, 0x04030201)]);
    let pieces = [(0, 1, 1), (1, 1, 2), (2, 1, 3), (3, 1, 4)];
    let check = |p: &Example| assert_eq!(analyze_packet_bytes(&wide, p, &c).verdict, Review);
    let mut bad = pieces;
    bad[1].0 = 0;
    check(&transfers("packet_write", &bad));
    bad = pieces;
    bad[0].2 = 4;
    bad[3].2 = 1;
    check(&transfers("packet_write", &bad));
    check(&transfers("packet_write", &pieces[..3]));
    check(&transfers("packet_read", &pieces));
    let mut shared = transfers("packet_write", &pieces);
    shared.exclusive = false;
    check(&shared);
    let mut p = Example::new();
    p.exclusive = true;
    for (off, width, v) in pieces {
        if off == 2 {
            p.append(site(3, "packet_read"), memory(1, 1, bits(2, 8)));
        }
        p.append(site(1, "packet_write"), memory(off, width, bits(v, 64)));
    }
    p.finish();
    check(&p);
    for offset in [6, u64::MAX] {
        let word = transfers("packet_write", &[(offset, 4, 0x04030201)]);
        let bytes = transfers(
            "packet_write",
            &pieces.map(|(i, n, v)| (offset.wrapping_add(i), n, v)),
        );
        assert_eq!(analyze_packet_bytes(&word, &bytes, &c).verdict, Review);
    }
}

fn reads(paths: &[&[(u64, u64, u64)]]) -> Example {
    let mut p = Example::new();
    p.exclusive = true;
    for (index, accesses) in paths.iter().enumerate() {
        let mut prev = None;
        for &(off, width, value) in *accesses {
            prev = Some(p.push(
                site(10 + index as u64, "packet_read"),
                prev,
                p.entry.clone(),
                memory(off, width, bits(value, 64)),
            ));
        }
        p.push(site(900, "finish"), prev, p.entry.clone(), action(1));
    }
    p
}

const W: &[(u64, u64, u64)] = &[(3, 2, 513)];
const N: &[(u64, u64, u64)] = &[(3, 1, 1), (4, 1, 2)];

#[test]
fn one_source_needs_different_plans_for_two_peer_histories() {
    let a = reads(&[W]);
    let b = reads(&[W, N]);
    let c = InputContract::fixed_length(8);
    for (l, r) in [(&a, &b), (&b, &a)] {
        let result = analyze(l, r, &c);
        assert_eq!(result.verdict, Conditional, "{result:?}");
        let v = serde_json::to_value(result).unwrap();
        assert_eq!(v["pairs"].as_array().unwrap().len(), 2);
        for pair in v["pairs"].as_array().unwrap() {
            // One read block and the finish, no impossible wide-to-byte Keep.
            assert_eq!(pair["edges"].as_array().unwrap().len(), 2);
        }
        assert!(v.to_string().contains("Packet16"));
    }
    // The original deterministic comparator must still reject overlapping guards.
    assert_eq!(verify(&a, &b, &c).verdict, Unknown);
}

#[test]
fn no_partial_witness_or_missing_alternative() {
    let c = InputContract::fixed_length(8);
    let a = reads(&[W]);
    for mut b in [reads(&[W, N]), reads(&[N, W])] {
        b.events[1].fields = action(7);
        assert_eq!(analyze(&a, &b, &c).verdict, Review);
        assert_eq!(analyze(&b, &a, &c).verdict, Review);
    }
    let mut b = reads(&[N]);
    b.exclusive = false;
    assert_eq!(analyze(&a, &b, &c).verdict, Review);
    b.exclusive = true;
    b.pending = Some(b.entry.clone());
    assert_eq!(analyze(&a, &b, &c).verdict, Review);
    let mut b = reads(&[N]);
    b.events[0].fields.insert("extra".into(), bits(1, 8));
    assert_eq!(analyze(&a, &b, &c).verdict, Review);
}

#[test]
fn exact_footprints_and_little_endian_only() {
    let c = InputContract::fixed_length(8);
    for bad in [
        &[(3, 1, 2), (4, 1, 1)][..],
        &[(3, 1, 1), (3, 1, 2)],
        &[(3, 1, 1), (4, 1, 2), (4, 1, 2)],
        &[(4, 1, 2), (3, 1, 1)],
        &[(3, 1, 1)],
        &[(3, 1, 257), (4, 1, 2)],
    ] {
        assert_eq!(analyze(&reads(&[W]), &reads(&[bad]), &c).verdict, Review);
    }
    for off in [7, u64::MAX] {
        assert_eq!(
            analyze(
                &reads(&[&[(off, 2, 513)]]),
                &reads(&[&[(off, 1, 1), (off.wrapping_add(1), 1, 2)]]),
                &c
            )
            .verdict,
            Review
        );
    }
}

#[test]
fn coverage_is_over_all_inputs_not_one_satisfying_model() {
    let c = InputContract::fixed_length(8);
    let mut b = reads(&[N]);
    b.events[0]
        .fields
        .insert("value".into(), b.entry.inputs["packet_0"].clone());
    assert_eq!(analyze(&reads(&[W]), &b, &c).verdict, Review);
    let mut pinned = c;
    pinned.fixed_inputs.insert("packet_0".into(), 1);
    assert_eq!(analyze(&reads(&[W]), &b, &pinned).verdict, Conditional);
}

#[test]
fn counter_requires_bound_input_and_contiguous_wrapping_update() {
    let mut c = InputContract::fixed_length(8);
    c.map = Some(MapContract {
        id: 1,
        kind: MapKind::Array,
        entries: 1,
        value_bytes: 4,
    });
    c.fixed_inputs.insert("map_value_0".into(), u32::MAX.into());
    let word = counter_example(1, false, &c);
    let bytes = counter_example(4, false, &c);
    for (l, r) in [(&word, &bytes), (&bytes, &word)] {
        let report = analyze(l, r, &c);
        assert_eq!(report.verdict, Conditional, "{report:?}");
    }
    for (id, name, v) in [
        (1, "hit", bits(0, 8)),
        (3, "key", bits(1, 32)),
        (7, "value", bits(1, 8)),
        (8, "offset", bits(3, 64)),
    ] {
        let mut b = counter_example(4, false, &c);
        b.events[id].fields.insert(name.into(), v);
        assert_eq!(analyze(&word, &b, &c).verdict, Review);
    }
    assert_eq!(
        analyze(&word, &counter_example(4, true, &c), &c).verdict,
        Review
    );
}
pub(super) fn counter_example(parts: u64, interrupt: bool, domain: &InputContract) -> Example {
    let mut p = Example::new();
    for (name, &value) in &domain.fixed_inputs {
        p.entry.inputs.insert(
            name.clone(),
            bits(
                value,
                if name.starts_with("map_present_") {
                    1
                } else {
                    32
                },
            ),
        );
    }
    let key = Fields::from([("map_id".into(), bits(1, 64)), ("key".into(), bits(0, 32))]);
    let mut request = key.clone();
    request.insert("helper_id".into(), bits(1, 64));
    p.append(site(10, "helper_call"), request);
    let mut lookup = key.clone();
    lookup.insert("hit".into(), bits(1, 8));
    p.append(
        Site {
            pc: 10,
            ordinal: 2,
            kind: "map_lookup",
        },
        lookup,
    );
    for n in 0..2 * parts {
        if interrupt && n == parts {
            p.append(site(50, "packet_read"), memory(0, 1, bits(0, 8)));
        }
        let width = (32 / parts) as u32;
        let v = if n < parts { (1u64 << width) - 1 } else { 0 };
        let mut fields = memory(n % parts, 4 / parts, bits(v, width));
        fields.extend(key.clone());
        p.append(
            site(100 - n, if n < parts { "map_read" } else { "map_write" }),
            fields,
        );
    }
    p.finish();
    p
}

use sailspan::whole_model::tree_verification::paired::{Role, analyze_fixed};

fn same_site_edges(a: &Example) -> Vec<[Role; 2]> {
    a.trees.keys().map(|s| [(*s).into(), (*s).into()]).collect()
}

#[test]
fn fixed_relation_preserves_many_to_many_reads_but_not_crossed_writes() {
    let c = InputContract::fixed_length(8);
    let mut p = Example::new();
    p.exclusive = true;
    for pc in [1, 2] {
        p.append(site(pc, "packet_read"), memory(0, 1, bits(7, 8)));
    }
    p.finish();
    let mut m = same_site_edges(&p);
    let first = Role::from(site(1, "packet_read"));
    let second = Role::from(site(2, "packet_read"));
    m.extend([[first.clone(), second.clone()], [second, first]]);
    assert_eq!(analyze_fixed(&p, &p, &c, &m).verdict, Conditional);
    assert_eq!(analyze_fixed(&p, &p, &c, &m[0..1]).verdict, Review);
    let mut other = m.clone();
    other[0][1].pc = 99;
    assert_eq!(analyze_fixed(&p, &p, &c, &other).verdict, Review);

    let mut q = Example::new();
    q.exclusive = true;
    for (pc, kind) in [
        (1, "packet_read"),
        (3, "packet_write"),
        (4, "packet_write"),
        (2, "packet_read"),
    ] {
        q.append(site(pc, kind), memory(0, 1, bits(7, 8)));
    }
    q.finish();
    let mut edges = same_site_edges(&q);
    assert_eq!(analyze_fixed(&q, &q, &c, &edges).verdict, Conditional);
    // The second read sees a different last writer despite equal values.
    edges.push(m.last().unwrap().clone());
    assert_eq!(analyze_fixed(&q, &q, &c, &edges).verdict, Review);
    edges.pop();
    for edge in &mut edges {
        if edge[0].kind == "packet_write" {
            edge[1].pc = 7 - edge[0].pc;
        }
    }
    assert_eq!(analyze_fixed(&q, &q, &c, &edges).verdict, Review);
}

fn choices(outs: &[(u64, u64)]) -> Example {
    let mut p = Example::new();
    for &(value, out) in outs {
        let read = p.push(
            site(1, "packet_read"),
            None,
            p.entry.clone(),
            memory(0, 1, bits(value, 8)),
        );
        p.push(site(2, "finish"), Some(read), p.entry.clone(), action(out));
    }
    p
}

#[test]
fn all_edges_share_a_single_peer_history_and_the_same_input() {
    let c = InputContract::fixed_length(8);
    let a = choices(&[(0, 0), (1, 1)]);
    let b = choices(&[(0, 1), (1, 0)]);
    let m = same_site_edges(&a);
    assert_eq!(analyze_fixed(&a, &a, &c, &m).verdict, Conditional);
    assert_eq!(analyze_fixed(&a, &b, &c, &m).verdict, Review);
    let short = choices(&[(0, 0)]);
    assert_eq!(analyze_fixed(&short, &a, &c, &m).verdict, Review);
    let p = partitioned(0, 10);
    let q = partitioned(1, 10);
    assert_eq!(
        analyze_fixed(&p, &q, &c, &same_site_edges(&p)).verdict,
        Review
    );
}

#[test]
fn a_symbolic_word_can_use_different_edges_for_different_inputs() {
    let mut a = Example::new();
    a.exclusive = true;
    let mut b = Example::new();
    b.exclusive = true;
    // Both sides execute three reads. Depending on the input, they
    // either keep all three, or split opposite ends in opposite directions.
    for (p, reverse) in [(&mut a, false), (&mut b, true)] {
        for yes in [false, true] {
            let prefix = p.entry.arm(p.entry.bit(0), yes);
            let word = if !yes {
                [(0, 1, 1), (1, 1, 2), (2, 1, 3)]
            } else if reverse {
                [(0, 1, 1), (1, 1, 2), (2, 2, 1027)]
            } else {
                [(0, 2, 513), (2, 1, 3), (3, 1, 4)]
            };
            let mut prev = None;
            for (i, (off, width, value)) in word.into_iter().enumerate() {
                prev = Some(p.push(
                    site(i as u64, "packet_read"),
                    prev,
                    prefix.clone(),
                    memory(off, width, bits(value, 64)),
                ));
            }
            p.push(site(9, "finish"), prev, prefix, action(1));
        }
    }
    assert_eq!(
        analyze(&a, &b, &InputContract::fixed_length(8)).verdict,
        Conditional
    );
}

#[test]
fn a_single_terminal_pair_needs_the_union_of_two_product_paths() {
    let mut both = [Example::new(), Example::new()];
    for (side, p) in both.iter_mut().enumerate() {
        p.exclusive = true;
        let split = if side == 0 {
            [[0, 2, 513], [2, 1, 3], [3, 1, 4]]
        } else {
            [[0, 1, 1], [1, 1, 2], [2, 2, 1027]]
        };
        let mut payloads = vec![];
        for (i, yes) in split.into_iter().enumerate() {
            let no = [i as u64, 1, i as u64 + 1];
            let mut fields = Fields::new();
            for (j, (name, width)) in [("offset", 64), ("width", 8), ("value", 64)]
                .into_iter()
                .enumerate()
            {
                let sym = Sym::from_u32(1200 + (i * 3 + j) as u32);
                let chosen = E::Ite(
                    p.entry.bit(0).into(),
                    bits64(yes[j], width).into(),
                    bits64(no[j], width).into(),
                );
                p.entry.defs.push(Def::DefineConst(sym, chosen));
                fields.insert(name.into(), Value::Symbolic(sym));
            }
            payloads.push(fields);
        }
        for fields in payloads {
            p.append(site(10, "packet_read"), fields);
        }
        p.finish();
    }
    let result = analyze(&both[0], &both[1], &InputContract::fixed_length(8));
    assert_eq!(result.verdict, Conditional, "{result:?}");
    let v = serde_json::to_value(result).unwrap();
    assert_eq!(v["pairs"].as_array().unwrap().len(), 1);
    // Three Keeps or two opposing Packet16 blocks, then a shared finish.
    assert_eq!(v["pairs"][0]["edges"].as_array().unwrap().len(), 6);
}
