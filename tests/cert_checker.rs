//! Run from the root or via tools/cert-check/Cargo.toml (no solver build).
use sailspan_cert_check::{Event::*, Mode::*, *};
use std::{path::PathBuf, process::Command};

fn proof_dir() -> PathBuf {
    PathBuf::from(file!())
        .canonicalize()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("proof/checker")
}

const K: Key = Key {
    map_id: 12,
    key: 0x04030201,
};

fn input(len: usize) -> Input {
    Input {
        packet_len: len,
        entry: Memory {
            packet: vec![0; len],
            table: vec![],
        },
        left_base: 0x1000,
        right_base: 0x2000,
    }
}

fn occ(id: usize, event: Event) -> Occurrence {
    Occurrence {
        id,
        pc: id as u64,
        ordinal: 0,
        via: None,
        event,
    }
}

fn store(id: usize, offset: usize, bytes: &[u8]) -> Occurrence {
    occ(
        id,
        PacketWrite {
            offset,
            bytes: bytes.to_vec(),
        },
    )
}

fn read(id: usize, offset: usize, bytes: &[u8]) -> Occurrence {
    occ(
        id,
        PacketRead {
            offset,
            bytes: bytes.to_vec(),
        },
    )
}

fn done(id: usize) -> Occurrence {
    occ(id, Finish { action: 3 })
}

fn request(id: usize, hit: bool) -> Word {
    vec![
        occ(id, HelperCall { helper: 1, key: K }),
        Occurrence {
            pc: id as u64,
            ordinal: 2,
            ..occ(id + 1, MapLookup { key: K, hit })
        },
    ]
}

fn map_access(id: usize, via: usize, write: bool, offset: usize, data: &[u8]) -> Occurrence {
    let bytes = data.to_vec();
    let event = if write {
        MapWrite {
            key: K,
            offset,
            bytes,
        }
    } else {
        MapRead {
            key: K,
            offset,
            bytes,
        }
    };
    Occurrence {
        via: Some(via),
        ..occ(id, event)
    }
}

fn pair(assignment: Input, left: Word, right: Word) -> Certificate {
    Certificate {
        assignment,
        lhs: vec![left],
        rhs: vec![right],
        verdict: Claim::Equivalent {},
    }
}

fn different(w: Witness) -> Claim {
    Claim::Different {
        from_right: false,
        row: 0,
        evidence: vec![w],
    }
}

fn group(left: &[usize], right: &[usize]) -> Group {
    Group {
        left: left.to_vec(),
        right: right.to_vec(),
    }
}

fn joint(plan: Plan) -> Claim {
    Claim::JointV6 {
        edges: vec![Edge {
            left: 0,
            right: 0,
            proof: plan,
        }],
    }
}

fn plan(c: &mut Certificate) -> &mut Plan {
    let Claim::JointV6 { edges } = &mut c.verdict else {
        unreachable!()
    };
    &mut edges[0].proof
}

// Concrete reductions of the archived site patterns, with chosen input values.
// The native PCs and ordinals are from docs/stage1-observations/sites.csv.
fn mark_swap() -> Certificate {
    let mut c = pair(
        input(82),
        vec![
            Occurrence {
                pc: 608,
                ..store(0, 77, &[1])
            },
            Occurrence { pc: 840, ..done(1) },
        ],
        vec![
            Occurrence {
                pc: 1248,
                ..store(0, 77, &[2])
            },
            Occurrence {
                pc: 1676,
                ..done(1)
            },
        ],
    );
    c.verdict = different(Witness::Byte {
        index: 0,
        region: Region::Packet,
        offset: 77,
        left: 1,
        right: 2,
    });
    c
}

fn firewall() -> Certificate {
    let mut i = input(82);
    i.entry.packet[12] = 8;
    i.entry.packet[26..30].copy_from_slice(&K.key.to_le_bytes());
    let old = [255, 18, 52, 0];
    let new = [0, 19, 52, 0];
    i.entry.table.push(Slot {
        key: K,
        bytes: old.to_vec(),
    });
    let side = |jit: bool| {
        let mut w = vec![];
        let base = if jit { i.right_base } else { i.left_base };
        let ctx = [base.to_le_bytes(), (base + 82).to_le_bytes()].concat();
        let pcs: &[u64] = if jit {
            &[84, 92, 104, 116, 144, 152, 164, 176]
        } else {
            &[8, 16]
        };
        let width = if jit { 1 } else { 4 };
        for (id, &pc) in pcs.iter().enumerate() {
            let offset = (4 + id * width) % 8;
            let bytes = ctx[offset..offset + width].to_vec();
            w.push(Occurrence {
                pc,
                ..occ(id, ContextRead { offset, bytes })
            });
        }
        if jit {
            w.push(Occurrence {
                pc: 256,
                ..read(10, 12, &[8])
            });
            w.push(Occurrence {
                pc: 264,
                ..read(11, 13, &[0])
            });
        } else {
            w.push(Occurrence {
                pc: 48,
                ..read(10, 12, &[8, 0])
            });
        }
        let pc = if jit { 432 } else { 112 };
        w.push(Occurrence {
            pc,
            ..occ(12, HelperCall { helper: 1, key: K })
        });
        w.push(Occurrence {
            pc,
            ordinal: 1,
            ..read(13, 26, &K.key.to_le_bytes())
        });
        w.push(Occurrence {
            pc,
            ordinal: 2,
            ..occ(14, MapLookup { key: K, hit: true })
        });
        for (write, data, pc, step, id) in [
            (false, old, if jit { 500 } else { 144 }, 8, 20),
            (true, new, if jit { 568 } else { 160 }, 12, 30),
        ] {
            for (j, bs) in data.chunks(width).enumerate() {
                w.push(Occurrence {
                    pc: pc + j as u64 * step,
                    ..map_access(id + j, 14, write, j * width, bs)
                });
            }
        }
        w.push(Occurrence {
            pc: if jit { 664 } else { 176 },
            ..occ(40, Finish { action: 1 })
        });
        w
    };
    let (l, r) = (side(false), side(true));
    let mut c = pair(i, l, r);
    c.verdict = different(Witness::Count { left: 6, right: 12 });
    c
}

fn firewall_plan() -> Claim {
    joint(Plan {
        left_moves: vec![],
        right_moves: vec![],
        groups: vec![
            group(&[10], &[10, 11]),
            group(&[12], &[12]),
            group(&[13], &[13]),
            group(&[14], &[14]),
            group(&[20], &[20, 21, 22, 23]),
            group(&[30], &[30, 31, 32, 33]),
            group(&[40], &[40]),
        ],
    })
}

#[test]
fn strict_packet_writes_fold_little_endian_until_each_barrier() {
    let mut c = pair(
        input(3),
        vec![
            store(0, 0, &[1, 2]),
            store(1, 1, &[3, 4]),
            read(2, 0, &[1, 3]),
            done(3),
        ],
        vec![
            store(0, 0, &[1]),
            store(1, 1, &[3]),
            store(2, 2, &[4]),
            done(3),
        ],
    );
    assert!(cert_check(Strict, &c));
    c.rhs[0].remove(2);
    assert!(!cert_check(Strict, &c), "missing the last byte");
    c.verdict = different(Witness::Byte {
        index: 0,
        region: Region::Packet,
        offset: 2,
        left: 4,
        right: 0,
    });
    assert!(cert_check(Strict, &c));
}

#[test]
fn firewall_jit_strict_six_vs_twelve_isolated_and_joint() {
    let mut c = firewall();
    assert!(cert_check(Strict, &c));
    assert!(!cert_check(Isolated, &c));
    c.verdict = different(Witness::Count { left: 6, right: 11 });
    assert!(!cert_check(Strict, &c));
    c.verdict = Claim::Equivalent {};
    assert!(!cert_check(Strict, &c));
    assert!(cert_check(Isolated, &c));
    c.verdict = firewall_plan();
    assert!(cert_check(Isolated, &c));
    assert!(!cert_check(Strict, &c));
}

#[test]
fn case_mark_case_swap_pins_both_values_and_the_offset() {
    let mut c = mark_swap();
    assert!(cert_check(Strict, &c));
    c.rhs[0][0] = store(0, 77, &[3]);
    assert!(!cert_check(Strict, &c));
    c.verdict = different(Witness::Byte {
        index: 0,
        region: Region::Packet,
        offset: 76,
        left: 1,
        right: 3,
    });
    assert!(!cert_check(Strict, &c));
    c.verdict = Claim::Equivalent {};
    assert!(!cert_check(Strict, &c));
}

#[test]
fn pinned_json_exports_and_recomputed_digest() {
    for (bytes, c, digest) in [
        (
            include_bytes!("../proof/checker/fixtures/offset77.json").as_slice(),
            mark_swap(),
            "c9e2ae42c23eea3e322de5475dfce3cb41beac3bbfd429ad488438de8d14cf58",
        ),
        (
            include_bytes!("../proof/checker/fixtures/firewall-jit.json").as_slice(),
            firewall(),
            "aed24691c122811e3168d63efba5037fd55b2880bca91bc6c83a7913f2d99c31",
        ),
    ] {
        assert_eq!(check_json(Strict, bytes, Some(digest)).unwrap(), c);
        assert_eq!(
            export_json(Strict, c.clone()).unwrap(),
            bytes.trim_ascii_end()
        );
        assert!(check_json(Strict, bytes, Some("other")).is_err());
        assert!(check_json(Isolated, bytes, None).is_err());
        let mut json: serde_json::Value = serde_json::from_slice(bytes).unwrap();
        json["certificate"]["lhs"][0][0]["pc"] = 987.into();
        assert!(check_json(Strict, &serde_json::to_vec(&json).unwrap(), None).is_err());
    }
    let mut invalid = mark_swap();
    invalid.lhs[0][0] = store(0, 77, &[4]);
    let bad = export_json(Strict, invalid).unwrap();
    assert_eq!(
        check_json(Strict, &bad, None).unwrap_err(),
        "invalid finite certificate"
    );
}

#[test]
fn json_refuses_unchecked_fields_and_invalid_byte_values() {
    let bytes = export_json(Strict, mark_swap()).unwrap();
    let c = String::from_utf8(bytes).unwrap();
    for bad in [
        c.replace("\"format\":", "\"isolated\":true,\"format\":"),
        c.replace("\"action\":3", "\"action\":3,\"extra\":1"),
        c.replace("\"action\":3", "\"action\":3,\"action\":3"),
        c.replace("\"bytes\":[1]", "\"bytes\":[256]"),
        c.replace("sailspan-cert-v1", "sailspan-cert-v0"),
    ] {
        assert_ne!(bad, c);
        assert!(check_json(Strict, bad.as_bytes(), None).is_err());
    }
}

fn split_case(n: usize, map: bool, wide_left: bool) -> Certificate {
    let mut assignment = input(n);
    let mut wide = vec![];
    let mut groups = vec![];
    if map {
        assignment.entry.table.push(Slot {
            key: K,
            bytes: vec![0; 8],
        });
        wide = request(0, true);
        groups.extend([group(&[0], &[0]), group(&[1], &[1])]);
    }
    let mut narrow = wide.clone();
    let mut moves = vec![];
    let data: Vec<_> = (1..=n as u8).collect();
    let transfer = |id, write, offset, data: &[u8]| {
        if map {
            map_access(id, 1, write, offset, data)
        } else if write {
            store(id, offset, data)
        } else {
            read(id, offset, data)
        }
    };
    for (write, id, start) in [(true, 10, 20), (false, 11, 40)] {
        wide.push(transfer(id, write, 0, &data));
        let base = narrow.len();
        let ids: Vec<_> = (start..start + n).collect();
        for j in (0..n).rev() {
            narrow.push(transfer(ids[j], write, j, &data[j..=j]));
        }
        // Adjacent moves are indices into the CURRENT word, including lookups.
        for end in (1..n).rev() {
            moves.extend(base..base + end);
        }
        groups.push(if wide_left {
            group(&[id], &ids)
        } else {
            group(&ids, &[id])
        });
    }
    wide.push(done(60));
    narrow.push(done(60));
    groups.push(group(&[60], &[60]));
    let mut c = pair(assignment, wide, narrow);
    let mut p = Plan {
        left_moves: vec![],
        right_moves: moves,
        groups,
    };
    if !wide_left {
        std::mem::swap(&mut c.lhs, &mut c.rhs);
        std::mem::swap(&mut p.left_moves, &mut p.right_moves);
    }
    c.verdict = joint(p);
    c
}

#[test]
fn joint_v6_orders_loads_and_stores_with_mapped_byte_sources() {
    for n in [2, 4, 8] {
        for left in [false, true] {
            assert!(cert_check(Strict, &split_case(n, false, left)));
            let c = split_case(n, true, left);
            assert!(cert_check(Isolated, &c));
            assert!(!cert_check(Strict, &c));
        }
    }
}

fn bad_plans() -> Vec<Certificate> {
    let good = split_case(4, false, true);
    let mut bad = vec![];
    let mut change = |f: fn(&mut Plan)| {
        let mut c = good.clone();
        f(plan(&mut c));
        bad.push(c);
    };
    change(|p| p.groups[0].right[1] = p.groups[0].right[0]);
    change(|p| p.groups[1].left[0] = p.groups[0].left[0]);
    change(|p| p.groups[0].right.swap(0, 1));
    change(|p| {
        p.groups.pop();
    });
    change(|p| p.groups.push(group(&[], &[])));
    change(|p| {
        p.right_moves.pop();
    });
    change(|p| p.left_moves = vec![12]);
    change(|p| p.left_moves = vec![0, 0]); // store and dependent load
    change(|p| p.left_moves = vec![1, 1]); // finish barrier
    let mut duplicate = good;
    duplicate.rhs[0][0].id = duplicate.rhs[0][1].id;
    bad.push(duplicate);
    let mut helper = firewall();
    helper.verdict = firewall_plan();
    plan(&mut helper).left_moves = vec![0, 0];
    bad.push(helper);
    bad
}

#[test]
fn joint_refuses_reuse_partial_groups_overlaps_and_barrier_crossing() {
    let mut overflow = split_case(4, false, true);
    plan(&mut overflow).left_moves = vec![usize::MAX];
    assert!(!cert_check(Strict, &overflow));
    for (i, bad) in bad_plans().iter().enumerate() {
        assert!(!cert_check(Isolated, bad), "bad plan {i}");
    }
}

#[test]
fn overlapping_reads_may_move_but_equal_valued_writes_may_not() {
    let raw = vec![read(0, 0, &[0, 0]), read(1, 1, &[0]), done(2)];
    let mut c = pair(input(2), raw.clone(), raw);
    c.rhs[0].swap(0, 1);
    c.verdict = joint(Plan {
        left_moves: vec![0],
        right_moves: vec![],
        groups: vec![group(&[1], &[1]), group(&[0], &[0]), group(&[2], &[2])],
    });
    assert!(cert_check(Strict, &c));
    c.lhs[0][0] = store(0, 0, &[0, 0]);
    c.rhs[0][1] = store(0, 0, &[0, 0]);
    assert!(!cert_check(Strict, &c));
    c.verdict = Claim::Equivalent {};
    assert!(cert_check(Strict, &c));
}

#[test]
fn no_cross_region_moves_even_with_disjoint_offsets() {
    let mut c = split_case(2, true, true);
    c.lhs[0].insert(2, read(9, 1, &[0]));
    c.rhs[0].insert(2, read(9, 1, &[0]));
    let p = plan(&mut c);
    p.groups.insert(2, group(&[9], &[9]));
    p.right_moves.iter_mut().for_each(|i| *i += 1);
    assert!(cert_check(Isolated, &c));
    plan(&mut c).left_moves = vec![2, 2];
    assert!(!cert_check(Isolated, &c));
}

#[test]
fn joint_coverage_uses_the_same_edges_for_both_directions() {
    let mut c = split_case(2, false, true);
    let proof = plan(&mut c).clone();
    c.rhs.push(c.rhs[0].clone());
    assert!(!cert_check(Strict, &c));
    let Claim::JointV6 { edges } = &mut c.verdict else {
        unreachable!()
    };
    edges.push(Edge {
        left: 0,
        right: 1,
        proof,
    });
    assert!(cert_check(Strict, &c));
    let Claim::JointV6 { edges } = &mut c.verdict else {
        unreachable!()
    };
    edges[1].left = usize::MAX;
    assert!(!cert_check(Strict, &c));
}

fn overlap(n: u8) -> Word {
    let mut w = request(0, true);
    w.extend([
        map_access(2, 1, true, 0, &[7, 8, 9, 10]),
        map_access(3, 1, true, 1, &[n, 11]),
        map_access(4, 1, false, 0, &[7, n, 11, 10]),
    ]);
    w.extend(request(5, true));
    w.extend([
        map_access(7, 6, false, 0, &[7, n, 11, 10]),
        map_access(8, 6, true, 1, &[19]),
        done(9),
    ]);
    w
}

fn map_input() -> Input {
    let mut i = input(0);
    i.entry.table.push(Slot {
        key: K,
        bytes: vec![0; 4],
    });
    i
}

#[test]
fn snapshots_retain_intermediate_map_bytes_after_a_later_overwrite() {
    let mut c = pair(map_input(), overlap(12), overlap(13));
    assert!(!cert_check(Isolated, &c));
    c.verdict = different(Witness::Byte {
        index: 2,
        region: Region::Slot(K),
        offset: 1,
        left: 12,
        right: 13,
    });
    assert!(cert_check(Isolated, &c));
    assert!(!cert_check(Strict, &c));
    c.verdict = different(Witness::Byte {
        index: 4,
        region: Region::Slot(K),
        offset: 1,
        left: 12,
        right: 13,
    });
    assert!(!cert_check(Isolated, &c), "by finish both have written 19");
}

#[test]
fn miss_is_an_observable_barrier_and_never_a_grant() {
    let mut miss = request(0, false);
    miss.push(done(3));
    let mut c = pair(input(0), miss.clone(), vec![done(3)]);
    c.verdict = different(Witness::Count { left: 3, right: 1 });
    assert!(cert_check(Isolated, &c));
    c.rhs[0] = miss;
    c.verdict = Claim::Equivalent {};
    assert!(cert_check(Isolated, &c));
    for write in [true, false] {
        let mut bad = c.clone();
        for w in [&mut bad.lhs[0], &mut bad.rhs[0]] {
            w.insert(2, map_access(2, 1, write, 0, &[0]));
        }
        assert!(!cert_check(Isolated, &bad));
        assert!(!cert_check(Strict, &bad));
    }
}

fn bad_map_words() -> Vec<Certificate> {
    let mut out = vec![];
    let mut change = |f: fn(&mut Input, &mut Word)| {
        let mut i = map_input();
        let mut w = overlap(12);
        f(&mut i, &mut w);
        out.push(pair(i, w.clone(), w));
    };
    change(|_, w| w[7].via = Some(1)); // same key, revoked pointer
    change(|_, w| w[7].via = None);
    change(|_, w| w[4] = map_access(4, 1, false, 0, &[7, 8, 9, 10]));
    change(|_, w| w[2] = map_access(2, 1, true, 3, &[7, 8]));
    change(|_, w| w[3] = map_access(3, 1, true, 12, &[7]));
    change(|_, w| w[1].pc = 123);
    change(|_, w| w[1].ordinal = 0);
    change(|_, w| w[1].event = MapLookup { key: K, hit: false });
    change(|_, w| w[5].event = HelperCall { helper: 2, key: K });
    change(|_, w| {
        w.remove(6);
    });
    change(|_, w| w[0].via = Some(1));
    change(|i, _| i.entry.table.push(i.entry.table[0].clone()));
    change(|i, _| i.entry.table[0].bytes.push(0));
    change(|i, w| {
        let other = Key { key: 2, ..K };
        i.entry.table.push(Slot {
            key: other,
            bytes: vec![0; 4],
        });
        w[5].event = HelperCall {
            helper: 1,
            key: other,
        };
        w[6].event = MapLookup {
            key: other,
            hit: true,
        };
        // A second valid key is live, but the access still names the first.
    });
    change(|_, w| {
        let absent = Key { map_id: 2, ..K };
        w[5].event = HelperCall {
            helper: 1,
            key: absent,
        };
        w[6].event = MapLookup {
            key: absent,
            hit: false,
        };
        w[7].via = Some(1);
    });
    out
}

#[test]
fn reject_invalid_map_histories_even_when_identical() {
    let c = pair(map_input(), overlap(12), overlap(12));
    assert!(cert_check(Isolated, &c));
    assert!(cert_check(Strict, &c));
    for (i, bad) in bad_map_words().iter().enumerate() {
        assert!(!cert_check(Isolated, bad), "bad map history {i}");
        assert!(!cert_check(Strict, bad), "bad map history {i}");
    }
}

#[test]
fn public_key_and_native_context_are_checked_before_erasure() {
    let mut c = firewall();
    c.verdict = Claim::Equivalent {};
    for f in [
        (|c: &mut Certificate| c.assignment.left_base += 1) as fn(&mut Certificate),
        |c| c.assignment.right_base += 1,
        |c| c.lhs[0][4].pc += 1,
        |c| c.lhs[0][4].ordinal = 0,
        |c| c.assignment.entry.packet[26] = 9,
        |c| {
            c.assignment.entry.packet[26] = 9;
            c.lhs[0][4].event = PacketRead {
                offset: 26,
                bytes: vec![9, 2, 3, 4],
            };
        },
        |c| {
            let extra = Occurrence {
                id: 100,
                ..c.lhs[0][4].clone()
            };
            c.lhs[0].insert(4, extra);
        },
    ] {
        let mut bad = c.clone();
        f(&mut bad);
        assert!(!cert_check(Isolated, &bad));
    }
}

#[test]
fn ordered_store_is_visible_before_update_then_supplies_later_reads() {
    let ordered = Occurrence {
        ordinal: 3,
        ..store(1, 0, &[7])
    };
    let mut c = pair(
        input(1),
        vec![
            store(0, 0, &[5]),
            ordered.clone(),
            read(2, 0, &[7]),
            done(3),
        ],
        vec![ordered, done(3)],
    );
    assert!(!cert_check(Strict, &c));
    c.verdict = different(Witness::Byte {
        index: 0,
        region: Region::Packet,
        offset: 0,
        left: 5,
        right: 0,
    });
    assert!(cert_check(Strict, &c));
    c.verdict = different(Witness::Byte {
        index: 1,
        region: Region::Packet,
        offset: 0,
        left: 5,
        right: 0,
    });
    assert!(!cert_check(Strict, &c));
}

fn action_witness(left: u64, right: u64) -> Witness {
    let label = |action| Label {
        ordinal: 0,
        event: Finish { action },
    };
    Witness::Barrier {
        index: 0,
        left: label(left),
        right: label(right),
    }
}

fn action(n: u64) -> Word {
    vec![occ(0, Finish { action: n })]
}

fn reverse_refutation() -> Certificate {
    let mut c = pair(input(0), action(1), action(1));
    c.lhs.push(action(2));
    c.rhs.push(action(3));
    c.verdict = Claim::Different {
        from_right: true,
        row: 1,
        evidence: vec![action_witness(1, 3), action_witness(2, 3)],
    };
    c
}

#[test]
fn reverse_refutation_must_pin_each_left_terminal_in_order() {
    let mut c = reverse_refutation();
    assert!(cert_check(Strict, &c));
    c.verdict = Claim::Different {
        from_right: true,
        row: 1,
        evidence: vec![action_witness(1, 3)],
    };
    assert!(!cert_check(Strict, &c));
    c.verdict = Claim::Different {
        from_right: true,
        row: 1,
        evidence: vec![action_witness(2, 3), action_witness(1, 3)],
    };
    assert!(!cert_check(Strict, &c));
    let mut c = reverse_refutation();
    c.lhs.push(action(3));
    assert!(!cert_check(Strict, &c), "a later peer matches the source");
}

#[test]
fn equivalent_uses_both_inclusions_and_validates_even_unselected_rows() {
    let mut c = pair(input(0), action(1), action(1));
    c.rhs.push(action(2));
    assert!(!cert_check(Strict, &c));
    c.lhs.extend([action(2), action(1)]);
    assert!(cert_check(Strict, &c));
    c.lhs.push(action(3));
    assert!(!cert_check(Strict, &c));
    c.verdict = Claim::Different {
        from_right: false,
        row: 3,
        evidence: vec![action_witness(3, 1), action_witness(3, 2)],
    };
    assert!(cert_check(Strict, &c));
    c.lhs[1].clear();
    assert!(!cert_check(Strict, &c));
}

#[test]
fn invalid_structures_bounds_and_nonterminal_words_fail_closed() {
    for w in [
        vec![],
        vec![read(0, 0, &[0])],
        vec![done(0), done(1)],
        vec![store(0, usize::MAX, &[1]), done(1)],
        vec![store(0, 0, &[]), done(1)],
        vec![read(0, 0, &[0, 0, 0]), done(1)],
        vec![read(0, 3, &[0, 0]), done(1)],
        vec![store(0, 0, &[2]), read(1, 0, &[0]), done(2)],
        vec![done(1), read(2, 0, &[0])],
    ] {
        assert!(!cert_check(Strict, &pair(input(4), w.clone(), w)));
    }
    for mutate in [
        (|c: &mut Certificate| c.assignment.packet_len += 1) as fn(&mut Certificate),
        |c| c.assignment.left_base = 0,
        |c| c.assignment.right_base = u32::MAX,
        |c| c.lhs.clear(),
        |c| c.rhs.clear(),
    ] {
        let mut bad = pair(input(4), action(1), action(1));
        mutate(&mut bad);
        assert!(!cert_check(Strict, &bad));
    }
}

#[test]
#[ignore = "requires Rocq 9.2 and Stdlib"]
fn kernel_and_assumptions() {
    let output = Command::new(proof_dir().join("check.sh")).output().unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[path = "cert_checker/extracted.rs"]
mod extracted;

#[test]
fn typed_core_compiles_without_any_external_crate() {
    let out = tempfile::tempdir().unwrap();
    let src = proof_dir().join("../../tools/cert-check/src/lib.rs");
    let result = Command::new("rustc")
        .args([
            "--edition=2024",
            "--crate-name=sailspan_cert_check",
            "--crate-type=lib",
            "--emit=metadata",
            "--out-dir",
        ])
        .arg(out.path())
        .arg(src)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
