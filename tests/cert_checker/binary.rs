//! Synthetic probes of the full unsigned domain, context and terminal rules.
use super::*;

fn context_input() -> Input {
    Input {
        left_base: 0x8000_0000,
        right_base: 0x1_0000,
        ctx_extra: [1, 2, 3, 4, 5, 6, 7, 8],
        ..input(8)
    }
}

fn context_word(base: u32) -> Word {
    vec![
        Occurrence {
            pc: 0x8000_0000,
            ..occ(
                0x1_0000,
                ContextRead {
                    offset: 4,
                    bytes: [(base + 8).to_le_bytes(), [1, 2, 3, 4]].concat(),
                },
            )
        },
        occ(
            1,
            ContextRead {
                offset: 8,
                bytes: (1..=8).collect(),
            },
        ),
        occ(
            2,
            ContextWrite {
                offset: 14,
                bytes: vec![9, 10],
            },
        ),
        occ(
            3,
            ContextRead {
                offset: 15,
                bytes: vec![10],
            },
        ),
        Occurrence {
            pc: u64::MAX,
            ..occ(
                usize::MAX,
                OutFault {
                    code: 4,
                    offset: 8,
                    width: 1,
                },
            )
        },
    ]
}

fn context_write_cases() -> Vec<(bool, Certificate)> {
    let i = context_input();
    let write = |id, offset, bytes: &[u8]| {
        occ(
            id,
            ContextWrite {
                offset,
                bytes: bytes.to_vec(),
            },
        )
    };
    let read_back = |bytes: [u8; 8]| {
        occ(
            2,
            ContextRead {
                offset: 8,
                bytes: bytes.to_vec(),
            },
        )
    };
    let fresh = 0x8877_6655_4433_2211_u64.to_le_bytes();
    let merged = [0x11, 0x22, 0xaa, 0xbb, 0xcc, 0xdd, 0x77, 0x88];
    let first = write(0, 8, &fresh);
    let second = write(1, 10, &0xddcc_bbaa_u32.to_le_bytes());
    let mut cases = Vec::new();
    for (expected, mut w) in [
        (true, vec![first.clone(), read_back(fresh)]),
        (false, vec![first.clone(), read_back(i.ctx_extra)]),
        (true, vec![first.clone(), second.clone(), read_back(merged)]),
        (false, vec![first, second, read_back(fresh)]),
        // No subsequent read can mask a missing bounds check.
        (false, vec![write(0, 7, &[1])]),
        (false, vec![write(0, 15, &[1, 2])]),
        (false, vec![write(0, 16, &[1])]),
    ] {
        w.push(done(3));
        cases.push((expected, pair(i.clone(), w.clone(), w)));
    }
    cases
}

fn high_map() -> Certificate {
    let key = Key {
        map_id: u64::MAX,
        key: u32::MAX,
    };
    let mut i = context_input();
    i.entry.table.push(Slot {
        key,
        bytes: vec![0; 4],
    });
    let w = vec![
        Occurrence {
            pc: u64::MAX,
            ..occ(0x8000_0000, HelperCall { helper: 1, key })
        },
        Occurrence {
            pc: u64::MAX,
            ordinal: 2,
            ..occ(usize::MAX, MapLookup { key, hit: true })
        },
        Occurrence {
            via: Some(usize::MAX),
            ..occ(
                2,
                MapRead {
                    key,
                    offset: 0,
                    bytes: vec![0; 4],
                },
            )
        },
        occ(3, Finish { action: u64::MAX }),
    ];
    let mut c = pair(i, w.clone(), w);
    c.verdict = joint(Plan {
        left_moves: vec![],
        right_moves: vec![],
        groups: c.lhs[0].iter().map(|x| group(&[x.id], &[x.id])).collect(),
    });
    c
}

pub(super) fn cases() -> Vec<(bool, Certificate)> {
    let i = context_input();
    let mut c = pair(
        i.clone(),
        context_word(i.left_base),
        context_word(i.right_base),
    );
    let mut v = vec![(true, c.clone()), (true, high_map())];
    v.extend(context_write_cases());
    // Each word starts with a fresh native context even after a write.
    c.lhs.push(c.lhs[0].clone());
    v.push((true, c.clone()));
    for mutation in [
        (|w: &mut Word| {
            w[3].event = ContextRead {
                offset: 15,
                bytes: vec![8],
            }
        }) as fn(&mut Word),
        |w| {
            w[1].event = ContextRead {
                offset: 16,
                bytes: vec![0],
            }
        },
        |w| {
            w[1].event = ContextRead {
                offset: usize::MAX,
                bytes: vec![1],
            }
        },
        |w| {
            w[2].event = ContextWrite {
                offset: 7,
                bytes: vec![1, 2],
            }
        },
        |w| {
            w[2].event = ContextWrite {
                offset: usize::MAX,
                bytes: vec![1],
            }
        },
        |w| w[4].via = Some(usize::MAX),
        |w| w[4].ordinal = u32::MAX,
        |w| w.push(done(5)),
        |w| w.insert(4, done(5)),
        |w| w[0] = read(0, usize::MAX, &[0]),
        |w| w[0] = store(0, usize::MAX, &[0]),
    ] {
        let mut bad = c.clone();
        mutation(&mut bad.lhs[0]);
        v.push((false, bad));
    }
    for (code, offset, width, accepted) in [
        (4, 7, 1, false),
        (4, 7, 2, true),
        (4, u64::MAX, 8, true),
        (10, u64::MAX - 3, 4, true),
        (5, 8, 1, false),
        (4, 8, 0, false),
        (4, 8, 3, false),
        (4, 8, u64::MAX, false),
    ] {
        let w = vec![occ(
            0,
            OutFault {
                code,
                offset,
                width,
            },
        )];
        v.push((accepted, pair(i.clone(), w.clone(), w)));
    }
    let fault = OutFault {
        code: 10,
        offset: u64::MAX - 3,
        width: 4,
    };
    for other in [
        Finish { action: u64::MAX },
        OutFault {
            code: 4,
            offset: u64::MAX - 3,
            width: 4,
        },
        OutFault {
            code: 10,
            offset: u64::MAX - 7,
            width: 4,
        },
        OutFault {
            code: 10,
            offset: u64::MAX - 3,
            width: 2,
        },
    ] {
        let mut d = pair(
            i.clone(),
            vec![occ(0, fault.clone())],
            vec![occ(0, other.clone())],
        );
        v.push((false, d.clone()));
        d.verdict = different(Witness::Barrier {
            index: 0,
            left: Label {
                ordinal: 0,
                event: fault.clone(),
            },
            right: Label {
                ordinal: 0,
                event: other,
            },
        });
        v.push((true, d));
    }
    let mut bad = high_map();
    plan(&mut bad).left_moves.push(usize::MAX);
    v.push((false, bad));
    let mut bad = high_map();
    bad.lhs[0][1].pc ^= 1 << 63;
    v.push((false, bad));
    let mut bad = high_map();
    bad.assignment.entry.table[0].key.map_id ^= 1 << 63;
    v.push((false, bad));
    let mut bad = high_map();
    if let Claim::JointV6 { edges } = &mut bad.verdict {
        edges[0].right = usize::MAX;
    }
    v.push((false, bad));
    let high = 1 << 63;
    let mut d = pair(i.clone(), action(0), action(high));
    v.push((false, d.clone()));
    d.verdict = different(action_witness(0, high));
    v.push((true, d.clone()));
    if let Claim::Different { row, .. } = &mut d.verdict {
        *row = usize::MAX;
    }
    v.push((false, d));
    let mut bad = synthetic_difference();
    bad.verdict = different(Witness::Count {
        left: usize::MAX,
        right: 1,
    });
    v.push((false, bad));
    let mut bad = synthetic_difference();
    bad.verdict = different(Witness::Byte {
        index: 0,
        region: Region::Packet,
        offset: usize::MAX,
        left: 1,
        right: 2,
    });
    v.push((false, bad));
    let mut bad = synthetic_difference();
    bad.assignment.packet_len = usize::MAX;
    v.push((false, bad));
    v
}

#[test]
fn binary_values_context_and_faults_are_checked_in_both_modes() {
    for (idx, (expected, c)) in cases().into_iter().enumerate() {
        for mode in [Strict, Isolated] {
            assert_eq!(cert_check(mode, &c), expected, "{mode:?} case {idx}");
            let bytes = export_json(mode, c.clone()).unwrap();
            assert_eq!(
                check_json(mode, &bytes, None).is_ok(),
                expected,
                "JSON case {idx}"
            );
        }
    }
}
