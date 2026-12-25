//! Independent finite oracle. Generate every word first, enumerate all
//! adjacent exchanges, then try every contiguous grouping of every word.
//! The analyzer under test instead counts physical suppliers and orders
//! the resulting blocks by preceding writes.
use super::super::super::footprint::Projection;
use super::*;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Op {
    Read(u8),
    Wide(u8),
    Write(u8),
}
use Op::*;
const OPS: [Op; 8] = [
    Read(0),
    Read(1),
    Read(2),
    Wide(0),
    Wide(1),
    Write(0),
    Write(1),
    Write(2),
];

impl Op {
    fn bytes(self) -> Vec<Op> {
        match self {
            Wide(i) => vec![Read(i), Read(i + 1)],
            _ => vec![self],
        }
    }
    fn commutes(self, b: Op) -> bool {
        match (self, b) {
            (Write(i), other) | (other, Write(i)) => {
                !other.bytes().contains(&Read(i)) && other != Write(i)
            }
            _ => true,
        }
    }
}

fn groupings(w: &[Op], prefix: &mut Vec<Op>, answers: &mut BTreeSet<Vec<Op>>) {
    let Some((&first, rest)) = w.split_first() else {
        answers.insert(prefix.clone());
        return;
    };
    prefix.push(first);
    groupings(rest, prefix, answers);
    prefix.pop();
    if let [Read(a), Read(b), tail @ ..] = w
        && *a + 1 == *b
    {
        prefix.push(Wide(*a));
        groupings(tail, prefix, answers);
        prefix.pop();
    }
}

fn forms(raw: &[Op]) -> BTreeSet<Vec<Op>> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![raw.to_vec()];
    let mut result = BTreeSet::new();
    while let Some(mut w) = pending.pop() {
        if !seen.insert(w.clone()) {
            continue;
        }
        groupings(&w, &mut vec![], &mut result);
        for i in 1..w.len() {
            if w[i - 1] != w[i] && w[i - 1].commutes(w[i]) {
                w.swap(i - 1, i);
                pending.push(w.clone());
                w.swap(i - 1, i);
            }
        }
    }
    result
}

struct Word {
    raw: Vec<Op>,
    keys: Vec<Access>,
    forms: BTreeSet<Vec<Op>>,
}

impl Word {
    fn new(raw: Vec<Op>) -> Self {
        let mut ranks = Ranks::default();
        let keys = raw
            .iter()
            .map(|&op| {
                let (Read(off) | Write(off) | Wide(off)) = op;
                let width = op.bytes().len();
                // A constant per byte makes equal-value overwrites unavoidable.
                let value = u64::from(off)
                    + 11
                    + if width == 2 {
                        (u64::from(off) + 12) << 8
                    } else {
                        0
                    };
                let fields = BTreeMap::from([
                    ("offset".into(), u64::from(off)),
                    ("value".into(), value),
                    ("width".into(), width as u64),
                ]);
                let write = matches!(op, Write(_));
                Access {
                    write,
                    bytes: ranks.visit(write, &fields).unwrap(),
                }
            })
            .collect();
        Self {
            forms: forms(&raw),
            raw,
            keys,
        }
    }
}

fn check_steps(words: [&Word; 2], steps: &[Step]) {
    let mut pending = words.map(|w| (0..w.raw.len()).collect::<Vec<_>>());
    for step in steps {
        let [a, b] = [0, 1].map(|s| {
            let raw = &words[s].raw;
            step.positions[s]
                .iter()
                .map(|&id| {
                    let at = pending[s].iter().position(|&k| k == id).unwrap();
                    for &k in &pending[s][..at] {
                        assert!(raw[k] != raw[id] && raw[k].commutes(raw[id]));
                    }
                    pending[s].remove(at);
                    raw[id]
                })
                .collect::<Vec<_>>()
        });
        match step.block {
            Block::Keep => {
                assert_eq!(a.len(), 1);
                assert_eq!(a, b);
            }
            Block::Packet16 { wide_left } => {
                let (wide, narrow) = if wide_left { (a, b) } else { (b, a) };
                assert!(matches!(wide.as_slice(), [Wide(_)]));
                assert_eq!(wide[0].bytes(), narrow);
            }
            Block::Counter32 { .. } => panic!("no maps in this alphabet"),
        }
    }
    assert!(pending.iter().all(Vec::is_empty));
}

fn sweep(max_len: usize) -> [usize; 4] {
    let mut bags = BTreeMap::<Vec<Op>, Vec<Word>>::new();
    for n in 1..=max_len {
        for mut mask in 0..OPS.len().pow(n as u32) {
            let word: Vec<_> = (0..n)
                .map(|_| {
                    let op = OPS[mask % OPS.len()];
                    mask /= OPS.len();
                    op
                })
                .collect();
            let mut bag: Vec<_> = word.iter().copied().flat_map(Op::bytes).collect();
            bag.sort_unstable();
            bags.entry(bag).or_default().push(Word::new(word));
        }
    }
    let mut counts = [0; 4];
    for words in bags.values() {
        for left in words {
            for right in words {
                if !left
                    .raw
                    .iter()
                    .chain(&right.raw)
                    .any(|op| matches!(op, Wide(_)))
                {
                    continue;
                }
                let expected = !left.forms.is_disjoint(&right.forms);
                let mut projection = Projection::default();
                let mut queues = Queues::new();
                for (s, word) in [left, right].into_iter().enumerate() {
                    for (i, k) in word.keys.iter().enumerate() {
                        projection.record(s, i, k.write, &k.bytes, true);
                        queues.entry(k.clone()).or_default()[s].push_back(i);
                    }
                }
                let refusal = projection.difference(0);
                assert_eq!(
                    refusal.is_none(),
                    expected,
                    "{:?} vs {:?}",
                    left.raw,
                    right.raw
                );
                let plan = groups(&queues).and_then(|g| materialize(queues, &g));
                assert_eq!(
                    plan.is_some(),
                    expected,
                    "{:?} vs {:?}",
                    left.raw,
                    right.raw
                );
                if let Some(steps) = plan {
                    check_steps([left, right], &steps);
                }
                let bucket = match refusal {
                    None => 0,
                    Some(d) if d.shortage.is_some() => 2,
                    Some(d) if d.crossing.is_some() => 3,
                    Some(_) => 1,
                };
                counts[bucket] += 1;
            }
        }
    }
    counts
}

#[test]
fn four_access_words() {
    assert_eq!(sweep(4), [35_610, 38_572, 7_340, 0]);
}

#[test]
#[ignore = "exhaustive five-access oracle, run in release mode"]
fn five_access_words() {
    assert_eq!(sweep(5), [917_438, 1_939_020, 190_952, 4]);
}
