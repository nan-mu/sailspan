//! Enumerate *original* adjacent exchanges and contiguous groupings,
//! independently of the interval, rank and capacity tests. A single
//! indivisible map action always expands 2:8 after its helper and lookup.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Op {
    Read(u64, u64),
    Write(u64),
    Update,
}
use Op::*;

type Word = Vec<Op>;

fn independent(x: Op, y: Op) -> bool {
    match (x, y) {
        (Update, _) | (_, Update) => false,
        (Read(..), Read(..)) => true,
        (Write(i), Write(j)) => i != j,
        (Read(i, n), Write(j)) | (Write(j), Read(i, n)) => !(i..i + n).contains(&j),
    }
}

fn forms(w: &Word) -> BTreeSet<Word> {
    let mut pending = vec![w.clone()];
    let mut seen = BTreeSet::new();
    let mut forms = BTreeSet::new();
    while let Some(mut a) = pending.pop() {
        if !seen.insert(a.clone()) {
            continue;
        }
        forms.insert(a.clone());
        for i in 1..a.len() {
            // With at most three packet operations at most one merge
            // fits. Never perform an exchange on a newly merged event.
            if let (Read(x, 1), Read(y, 1)) = (a[i - 1], a[i])
                && x + 1 == y
            {
                let mut b = a.clone();
                b.splice(i - 1..=i, [Read(x, 2)]);
                forms.insert(b);
            }
            if independent(a[i - 1], a[i]) {
                a.swap(i - 1, i);
                pending.push(a.clone());
                a.swap(i - 1, i);
            }
        }
    }
    forms
}

fn history(w: &Word, parts: u64) -> Example {
    let mut p = start();
    for (i, &op) in w.iter().enumerate() {
        let pc = 200 + i as u64;
        match op {
            Update => counter(&mut p, parts, false),
            Write(x) => p.append(site(pc, W), memory(x, 1, bits(0, 8))),
            Read(x, n) => p.append(site(pc, R), memory(x, n, bits(0, 16))),
        }
    }
    p.finish();
    p
}

fn counts(w: &Word) -> [usize; 6] {
    let mut totals = [0; 6];
    for &op in w {
        match op {
            Read(i, n) => {
                for b in i..i + n {
                    totals[b as usize] += 1;
                }
            }
            Write(i) => totals[i as usize + 3] += 1,
            Update => (),
        }
    }
    totals
}

#[test]
#[ignore = "52,337 ordered history pairs with symbolic checking and replay"]
fn all_positions_of_a_split_update() {
    let symbols = [
        Read(0, 1),
        Read(1, 1),
        Read(2, 1),
        Read(0, 2),
        Read(1, 2),
        Write(0),
        Write(1),
        Write(2),
    ];
    let mut buckets = BTreeMap::<_, Vec<_>>::new();
    let mut words = 0;
    for n in 0..=3 {
        for mut k in 0..symbols.len().pow(n as u32) {
            let w: Word = (0..n)
                .map(|_| {
                    let op = symbols[k % symbols.len()];
                    k /= symbols.len();
                    op
                })
                .collect();
            for i in 0..=n {
                let mut v = w.clone();
                v.insert(i, Update);
                buckets.entry(counts(&v)).or_default().push((forms(&v), v));
                words += 1;
            }
        }
    }
    assert_eq!(words, 2257);
    let mut c = domain();
    for i in 0..8 {
        c.fixed_inputs.insert(format!("packet_{i}"), 0);
    }
    let mut results = [0usize; 3];
    for bucket in buckets.values() {
        for (fa, a) in bucket {
            let left = history(a, 1);
            for (fb, b) in bucket {
                let right = history(b, 4);
                let possible = !fa.is_disjoint(fb);
                let report = analyze(&left, &right, &c);
                let t = report.refinement.as_ref().unwrap();
                assert_eq!(
                    possible,
                    t.verdict == Verdict::Conditional,
                    "{a:?} vs {b:?}"
                );
                assert_eq!(!possible, t.no_plan.is_some(), "{a:?} vs {b:?}");
                let index = t
                    .no_plan
                    .as_ref()
                    .map_or(0, |n| 1 + usize::from(n.against[0].segment.is_some()));
                results[index] += 1;
                replay(&left, &right, &c, &serde_json::to_value(report).unwrap()).unwrap();
            }
        }
    }
    eprintln!("plans, global exclusions, interval exclusions: {results:?}");
    assert_eq!(results.iter().sum::<usize>(), 52337);
}
