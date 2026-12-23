//! Reachable ideals of the two occurrence orders, at block boundaries.
//! Ang & Mathur (POPL 2024, pp. 9–10), specialized to one input. A node
//! is a pair of consumed sets. We generate reachable nodes on demand and
//! retain a predecessor for each. The final symbolic check uses the actual
//! original indices, never a representative for a group of equal values.
use super::*;
use crate::whole_model::tree_verification::paired::independence::packet;
use std::collections::BTreeSet;

struct Word<'a> {
    side: &'a Side,
    ids: &'a [usize],
    events: &'a BTreeMap<usize, evidence::Event>,
    length: u64,
    exclusive: bool,
}

impl Word<'_> {
    fn site(&self, i: usize) -> Site {
        self.side.events[self.ids[i]].0
    }
    fn fields(&self, i: usize) -> &Input {
        &self.events[&self.ids[i]].fields
    }
    fn independent(&self, a: usize, b: usize) -> bool {
        let (s, t) = (self.site(a), self.site(b));
        if !self.exclusive || !packet(s) || !packet(t) {
            return false;
        }
        let (x, y) = (self.fields(a), self.fields(b));
        if x.len() != 3 || y.len() != 3 {
            return false;
        }
        let end = |f: &Input| u128::from(f["offset"]) + u128::from(f["width"]);
        if end(x) > self.length.into() || end(y) > self.length.into() {
            return false;
        }
        if s.kind == "packet_read" && t.kind == "packet_read" {
            return x != y; // preserve occurrence rank within each exact letter
        }
        end(x) <= y["offset"].into() || end(y) <= x["offset"].into()
    }

    fn available(&self, used: &[bool], room: &mut usize) -> Result<Vec<usize>, String> {
        let mut choices = vec![];
        for (i, &done) in used.iter().enumerate() {
            if done {
                continue;
            }
            spend(room, i + 1)?;
            if (0..i).all(|j| used[j] || self.independent(j, i)) {
                choices.push(i);
            }
            if !packet(self.site(i)) || !self.exclusive {
                break;
            }
        }
        Ok(choices)
    }

    fn chunk(&self, at: usize, parts: usize, used: &[bool]) -> bool {
        at + 2 * parts <= used.len()
            && (0..2 * parts).all(|j| {
                let i = at + j;
                !used[i]
                    && self.site(i).ordinal == 0
                    && self.site(i).kind == if j < parts { "map_read" } else { "map_write" }
                    && self.fields(i)["width"] == 4 / parts as u64
            })
    }
}

#[derive(Debug, Clone)]
pub(super) struct Step {
    pub block: Block,
    pub positions: [Vec<usize>; 2],
}

fn extend(
    words: &[Word<'_>; 2],
    used: &[Vec<bool>; 2],
    room: &mut usize,
) -> Result<Vec<Step>, String> {
    let choices = [
        words[0].available(&used[0], room)?,
        words[1].available(&used[1], room)?,
    ];
    let mut edges = vec![];
    for &i in &choices[0] {
        for &j in &choices[1] {
            spend(room, 1)?;
            let (l, r) = (words[0].site(i), words[1].site(j));
            if (l.kind, l.ordinal) != (r.kind, r.ordinal) {
                continue;
            }
            let (a, b) = (words[0].fields(i), words[1].fields(j));
            if a == b {
                edges.push(Step {
                    block: Block::Keep,
                    positions: [vec![i], vec![j]],
                });
                continue;
            }
            if l.ordinal != 0 || !matches!(l.kind, "packet_read" | "map_read") {
                continue;
            }
            let (wide, w, n) = if a["width"] > b["width"] {
                (0, i, j)
            } else {
                (1, j, i)
            };
            let thin = 1 - wide;
            let (word, bytes) = (&words[wide], &words[thin]);
            let wide_left = wide == 0;
            if l.kind == "map_read" {
                if word.chunk(w, 1, &used[wide]) && bytes.chunk(n, 4, &used[thin]) {
                    let mut positions = [(w..w + 2).collect(), (n..n + 8).collect()];
                    positions.swap(0, wide);
                    edges.push(Step {
                        block: Block::Counter32 { wide_left },
                        positions,
                    });
                }
                continue;
            }
            let (whole, lo) = (word.fields(w), bytes.fields(n));
            if !word.exclusive
                || whole["width"] != 2
                || lo["width"] != 1
                || whole["offset"] != lo["offset"]
                || whole["value"] & 255 != lo["value"]
                || whole["offset"]
                    .checked_add(2)
                    .is_none_or(|end| end > word.length)
                || whole.len() != 3
                || lo.len() != 3
            {
                continue;
            }
            let mut after = used[thin].clone();
            after[n] = true;
            for k in bytes.available(&after, room)? {
                let s = bytes.site(k);
                if s.kind != "packet_read" || s.ordinal != 0 {
                    continue;
                }
                let hi = bytes.fields(k);
                if hi.len() == 3
                    && hi["width"] == 1
                    && hi["offset"] == whole["offset"] + 1
                    && hi["value"] == whole["value"] >> 8
                {
                    let mut positions = [vec![w], vec![n, k]];
                    positions.swap(0, wide);
                    edges.push(Step {
                        block: Block::Packet16 { wide_left },
                        positions,
                    });
                }
            }
        }
    }
    Ok(edges)
}

type Ideal = [Vec<bool>; 2];

// Traces.v: take/accepts. With whole events alone, the first equal
// remaining letter must be usable: a later copy cannot cross it. This
// needs no enumeration of the other independent prefixes. Failure here
// says nothing about a plan that splits a wide access on either side.
fn whole(
    words: &[Word<'_>; 2],
    start: [usize; 2],
    room: &mut usize,
) -> Result<Option<Vec<Step>>, String> {
    let [left, right] = words;
    if left.ids.len() - start[0] != right.ids.len() - start[1] {
        return Ok(None);
    }
    let mut remaining = (start[1]..right.ids.len()).collect::<Vec<_>>();
    let mut plan = Vec::with_capacity(remaining.len());
    for i in start[0]..left.ids.len() {
        let a = left.site(i);
        spend(room, remaining.len())?;
        let Some(position) = remaining.iter().position(|&j| {
            let b = right.site(j);
            (a.kind, a.ordinal) == (b.kind, b.ordinal) && left.fields(i) == right.fields(j)
        }) else {
            return Ok(None);
        };
        let j = remaining[position];
        if !remaining[..position]
            .iter()
            .all(|&k| right.independent(k, j))
        {
            return Ok(None);
        }
        remaining.remove(position);
        plan.push(Step {
            block: Block::Keep,
            positions: [vec![i], vec![j]],
        });
    }
    Ok(Some(plan))
}

pub(super) fn find(
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    policy: &Policy<'_>,
    room: &mut usize,
) -> Result<Option<Vec<Step>>, String> {
    let words = [0, 1].map(|s| Word {
        side: &sides[s],
        ids: paths[s],
        events: &sample.events[s],
        length: sample.input["packet_length"],
        exclusive: policy.exclusive_packet,
    });
    let start = [0, 1].map(|s| sides[s].prefix_len(paths[s]));
    if (start[0] == 0) != (start[1] == 0) {
        return Ok(None);
    }
    let last = [0, 1].map(|s| words[s].fields(paths[s].len() - 1));
    if last[0] != last[1] {
        return Ok(None);
    }
    if let Some(plan) = whole(&words, start, room)? {
        return Ok(Some(plan));
    }
    let initial: Ideal = [0, 1].map(|s| (0..paths[s].len()).map(|i| i < start[s]).collect());
    let mut seen = BTreeSet::new();
    let mut pending = vec![(initial, None::<usize>)];
    let mut links: Vec<(Option<usize>, Step)> = vec![];
    while let Some((used, mut from)) = pending.pop() {
        if used.iter().flatten().all(|v| *v) {
            let mut plan = vec![];
            while let Some(n) = from {
                let (parent, step) = &links[n];
                plan.push(step.clone());
                from = *parent;
            }
            plan.reverse();
            return Ok(Some(plan));
        }
        if !seen.insert(used.clone()) {
            continue;
        }
        for step in extend(&words, &used, room)?.into_iter().rev() {
            spend(room, 1 + used[0].len() + used[1].len())?;
            let mut next = used.clone();
            for (taken, ids) in next.iter_mut().zip(&step.positions) {
                for &i in ids {
                    taken[i] = true;
                }
            }
            pending.push((next, Some(links.len())));
            links.push((from, step));
        }
    }
    Ok(None)
}
