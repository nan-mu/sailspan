use super::*;
use std::collections::HashSet;

fn write(pc: u64, offset: u64, width: u8, value: &str) -> Observation {
    Observation {
        kind: "packet_write".into(),
        pc,
        fields: BTreeMap::from([
            ("offset".into(), format!("#x{offset:016x}")),
            ("width".into(), format!("#x{width:02x}")),
            ("value".into(), value.into()),
        ]),
    }
}

#[test]
fn normal_forms_exactly_partition_the_adjacent_swap_graph() {
    // The oracle uses hand-written byte masks and graph reachability only.
    // Two labels write different data to byte zero. Reusing a label repeats
    // the entire event, even its PC. The final label is a read barrier.
    let alphabet = [
        (write(0, 0, 1, "#x00"), 0b001),
        (write(1, 0, 1, "#x01"), 0b001),
        (write(2, 1, 1, "#x00"), 0b010),
        (write(3, 2, 1, "#x00"), 0b100),
        (write(4, 0, 2, "#x0000"), 0b011),
        (write(5, 1, 2, "#x0000"), 0b110),
        (
            Observation {
                kind: "packet_read".into(),
                ..write(6, 0, 1, "#x00")
            },
            0b111,
        ),
    ];
    let canonical = |word: &[usize]| {
        let input = word.iter().map(|&i| alphabet[i].0.clone()).collect();
        normalize(input, 3)
            .unwrap()
            .into_iter()
            .map(|e| alphabet.iter().position(|(a, _)| *a == e).unwrap())
            .collect::<Vec<_>>()
    };
    let mut visited = HashSet::new();
    let mut representatives = HashSet::new();
    for len in 0..=5 {
        for mut n in 0..alphabet.len().pow(len) {
            let seed: Vec<_> = (0..len)
                .map(|_| {
                    let label = n % alphabet.len();
                    n /= alphabet.len();
                    label
                })
                .collect();
            if !visited.insert(seed.clone()) {
                continue;
            }
            let normal = canonical(&seed);
            assert!(
                representatives.insert(normal.clone()),
                "merged classes at {seed:?}"
            );
            let mut pending = vec![seed];
            let mut reachable = false;
            while let Some(word) = pending.pop() {
                reachable |= word == normal;
                assert_eq!(canonical(&word), normal, "split class at {word:?}");
                for i in 1..word.len() {
                    if alphabet[word[i - 1]].1 & alphabet[word[i]].1 == 0 {
                        let mut next = word.clone();
                        next.swap(i - 1, i);
                        if visited.insert(next.clone()) {
                            pending.push(next);
                        }
                    }
                }
            }
            assert!(reachable);
        }
    }
    assert_eq!(visited.len(), 19_608);
}

#[test]
fn layers_use_every_byte_and_keep_repeated_writes_and_payloads() {
    let a = write(10, 2, 1, "#x01");
    let b = write(11, 1, 2, "v12");
    let c = write(12, 0, 2, "#x0101");
    let d = write(13, 3, 1, "v13");
    // Layers 1,2,3,4,1. Each overlap is on just one byte.
    let word = vec![a.clone(), a.clone(), b.clone(), c.clone(), d.clone()];
    assert_eq!(normalize(word, 4).unwrap(), [a.clone(), d, a, b, c]);
}

#[test]
fn every_other_kind_separates_runs() {
    let a = write(1, 1, 1, "#x00");
    let b = write(2, 0, 1, "#x01");
    for kind in [
        "packet_read",
        "context_read",
        "context_write",
        "map_read",
        "map_write",
        "rodata_read",
        "helper_call",
        "map_lookup",
        "runtime_packet_bounds",
        "runtime_uninitialized_stack",
        "finish",
        "future_event",
    ] {
        let barrier = Observation {
            kind: kind.into(),
            pc: 3,
            fields: BTreeMap::new(),
        };
        // A stale layer for byte 0 would put byte 1 first in the second run.
        let word = vec![b.clone(), barrier.clone(), a.clone(), b.clone()];
        assert_eq!(
            normalize(word, 2).unwrap(),
            [b.clone(), barrier.clone(), b.clone(), a.clone()]
        );
        let split = vec![a.clone(), barrier, b.clone()];
        assert_eq!(normalize(split.clone(), 2).unwrap(), split);
    }
}

#[test]
fn reject_even_one_uncertain_or_invalid_interval() {
    for (field, term) in [
        ("offset", "v1"),
        ("offset", "(bvadd v1 #x0000000000000001)"),
        ("offset", "#x00"),
        ("offset", "#x+000000000000001"),
        ("width", "v2"),
        ("width", "#x00"),
        ("width", "#x03"),
        ("width", "#x10"),
        ("width", "#x0001"),
    ] {
        let mut w = write(1, 0, 1, "v3");
        w.fields.insert(field.into(), term.into());
        assert!(normalize(vec![w], 8).is_err(), "{field} {term}");
    }
    for field in ["offset", "width"] {
        let mut w = write(1, 0, 1, "v3");
        w.fields.remove(field);
        assert!(normalize(vec![w], 8).is_err());
    }
    assert!(normalize(vec![write(1, u64::MAX, 1, "v3")], usize::MAX).is_err());
    assert!(normalize(vec![write(1, 7, 2, "v3")], 8).is_err());
    for width in [1, 2, 4, 8] {
        let mut w = write(1, 0, width, "v3");
        w.fields
            .insert("offset".into(), format!("#b{:064b}", 8 - width));
        w.fields.insert("width".into(), format!("#b{width:08b}"));
        assert_eq!(normalize(vec![w.clone()], 8).unwrap(), [w]);
    }
}
