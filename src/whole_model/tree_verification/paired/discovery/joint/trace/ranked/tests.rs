//! Independent finite oracle. Generate every word first, enumerate all
//! adjacent exchanges, then try every contiguous grouping of every word.
//! The analyzer under test instead counts physical suppliers and orders
//! the resulting blocks by preceding writes.
use super::super::super::footprint::Projection;
use super::*;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Op {
    Read(u8, u8),
    Write(u8, u8),
}
use Op::*;
const OPS: [Op; 8] = [
    Read(0, 1),
    Read(1, 1),
    Read(2, 1),
    Read(0, 2),
    Read(1, 2),
    Write(0, 1),
    Write(1, 1),
    Write(2, 1),
];

impl Op {
    fn range(self) -> std::ops::Range<u8> {
        let (Read(off, n) | Write(off, n)) = self;
        off..off + n
    }
    fn write(self) -> bool {
        matches!(self, Write(..))
    }
    fn bytes(self) -> Vec<Op> {
        self.range()
            .map(|i| {
                if self.write() {
                    Write(i, 1)
                } else {
                    Read(i, 1)
                }
            })
            .collect()
    }
    fn commutes(self, b: Op) -> bool {
        !(self.write() || b.write()) || self.range().all(|i| !b.range().contains(&i))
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
    for width in [2, 4, 8] {
        if w.len() < width || first.range().len() != 1 {
            break;
        }
        let wide = if first.write() {
            Write(first.range().start, width as u8)
        } else {
            Read(first.range().start, width as u8)
        };
        if w[..width] == wide.bytes() {
            prefix.push(wide);
            groupings(&w[width..], prefix, answers);
            prefix.pop();
        }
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
                let off = op.range().start;
                let width = op.range().len();
                // A constant per byte makes equal-value overwrites unavoidable.
                let value = op
                    .range()
                    .rev()
                    .fold(0, |v, i| (v << 8) + u64::from(i) + 11);
                let fields = BTreeMap::from([
                    ("offset".into(), u64::from(off)),
                    ("value".into(), value),
                    ("width".into(), width as u64),
                ]);
                let write = op.write();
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
                assert!(matches!(wide.as_slice(), [Read(_, 2)]));
                assert_eq!(wide[0].bytes(), narrow);
            }
            Block::PacketBytes {
                wide_left,
                width,
                write,
            } => {
                let (wide, narrow) = if wide_left { (a, b) } else { (b, a) };
                assert_eq!(wide.len(), 1);
                assert_eq!(wide[0].write(), write);
                assert_eq!(wide[0].range().len(), usize::from(width));
                assert_eq!(wide[0].bytes(), narrow);
            }
            _ => panic!("unexpected block in this alphabet"),
        }
    }
    assert!(pending.iter().all(Vec::is_empty));
}

fn sweep(ops: &[Op], max_len: usize, version: Version) -> [usize; 5] {
    let mut bags = BTreeMap::<Vec<Op>, Vec<Word>>::new();
    for n in 1..=max_len {
        for mut mask in 0..ops.len().pow(n as u32) {
            let word: Vec<_> = (0..n)
                .map(|_| {
                    let op = ops[mask % ops.len()];
                    mask /= ops.len();
                    op
                })
                .collect();
            let mut bag: Vec<_> = word.iter().copied().flat_map(Op::bytes).collect();
            bag.sort_unstable();
            bags.entry(bag).or_default().push(Word::new(word));
        }
    }
    let mut counts = [0; 5];
    for words in bags.values() {
        for left in words {
            for right in words {
                if !left
                    .raw
                    .iter()
                    .chain(&right.raw)
                    .any(|op| op.range().len() > 1)
                {
                    continue;
                }
                let expected = !left.forms.is_disjoint(&right.forms);
                let mut projection = Projection::default();
                let mut queues = Queues::new();
                for (s, word) in [left, right].into_iter().enumerate() {
                    for (i, k) in word.keys.iter().enumerate() {
                        projection.record(s, i, k.write, &k.bytes, version);
                        queues.entry(k.clone()).or_default()[s].push_back(i);
                    }
                }
                let refusal = projection.difference(0);
                assert!(
                    refusal.is_none() || !expected,
                    "{:?} vs {:?}",
                    left.raw,
                    right.raw
                );
                let plan =
                    groups(&queues, Space::Packet, version).and_then(|g| materialize(queues, &g));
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
                    None if expected => 0,
                    None => 4,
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
    assert_eq!(sweep(&OPS, 4, Version::V5), [35_610, 38_572, 7_340, 0, 0]);
}

#[test]
fn mixed_reads_and_writes_in_v6() {
    let mut ops = OPS.to_vec();
    ops.extend([
        Read(3, 1),
        Write(3, 1),
        Write(0, 2),
        Write(1, 2),
        Read(0, 4),
        Write(0, 4),
    ]);
    // Plans, byte differences, physical shortages, crossings, unknowns.
    assert_eq!(
        sweep(&ops, 4, Version::V6),
        [262_270, 595_424, 157_716, 1_292, 0]
    );
}

#[test]
#[ignore = "exhaustive five-access oracle, run in release mode"]
fn five_access_words() {
    assert_eq!(
        sweep(&OPS, 5, Version::V5),
        [917_438, 1_939_020, 190_952, 4, 0]
    );
}
