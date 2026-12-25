//! Reachable ideals of the two occurrence orders, at block boundaries.
//! Ang & Mathur (POPL 2024, pp. 9–10), specialized to one input. A node
//! is a pair of consumed sets. We generate reachable nodes on demand and
//! retain a predecessor for each. The final symbolic check uses the actual
//! original indices, never a representative for a group of equal values.
use super::*;
use std::collections::BTreeSet;

struct Word<'a> {
    side: &'a Side,
    ids: &'a [usize],
    events: &'a BTreeMap<usize, evidence::Event>,
    length: u64,
    permissions: Permissions,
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
        let Some(space) = self.permissions.space(s) else {
            return false;
        };
        if self.permissions.space(t) != Some(space) {
            return false;
        }
        let (x, y) = (self.fields(a), self.fields(b));
        let end = |f: &Input| u128::from(f["offset"]) + u128::from(f["width"]);
        match space {
            Space::Packet
                if x.len() == 3
                    && y.len() == 3
                    && end(x) <= self.length.into()
                    && end(y) <= self.length.into() => {}
            Space::Map
                if x.len() == 5
                    && y.len() == 5
                    && x["map_id"] == y["map_id"]
                    && x["key"] == y["key"] => {}
            _ => return false,
        }
        if independence::read(s) && independence::read(t) {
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
            if self.permissions.space(self.site(i)).is_none() {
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

    // The next matching single is unique among the available occurrences:
    // identical reads keep their rank, and overlapping writes cannot swap.
    // Recompute availability after *each* take, including the last byte.
    fn singles(
        &self,
        used: &[bool],
        first: usize,
        site: Site,
        whole: &Input,
        room: &mut usize,
    ) -> Result<Option<Vec<usize>>, String> {
        let width = whole["width"];
        let fields = match self.permissions.space(site) {
            Some(Space::Packet)
                if whole["offset"]
                    .checked_add(width)
                    .is_some_and(|end| end <= self.length) =>
            {
                3
            }
            Some(Space::Map) => 5,
            _ => return Ok(None),
        };
        let matches = |i, byte: u64| {
            let s = self.site(i);
            let f = self.fields(i);
            s.kind == site.kind
                && s.ordinal == 0
                && f.len() == fields
                && f["width"] == 1
                && whole["offset"].checked_add(byte) == Some(f["offset"])
                && (whole["value"] >> (8 * byte)) & 255 == f["value"]
                && ["map_id", "key"].iter().all(|k| whole.get(*k) == f.get(*k))
        };
        if whole.len() != fields || !matches(first, 0) {
            return Ok(None);
        }
        let mut after = used.to_vec();
        let mut positions = vec![first];
        after[first] = true;
        for byte in 1..width {
            let Some(i) = self
                .available(&after, room)?
                .into_iter()
                .find(|&i| matches(i, byte))
            else {
                return Ok(None);
            };
            after[i] = true;
            positions.push(i);
        }
        Ok(Some(positions))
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
    policy: &Rules<'_>,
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
            if l.ordinal != 0
                || !matches!(
                    l.kind,
                    "packet_read" | "map_read" | "packet_write" | "map_write"
                )
            {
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
            if l.kind == "map_read" && !policy.permissions.map {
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
            let whole = word.fields(w);
            if let Some(block) = policy.transfer(l, wide_left, whole["width"] as u8)
                && let Some(singles) = bytes.singles(&used[thin], n, l, whole, room)?
            {
                let mut positions = [vec![w], singles];
                positions.swap(0, wide);
                edges.push(Step { block, positions });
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
    end: [usize; 2],
    room: &mut usize,
) -> Result<Option<Vec<Step>>, String> {
    let [left, right] = words;
    if end[0] - start[0] != end[1] - start[1] {
        return Ok(None);
    }
    let mut remaining = (start[1]..end[1]).collect::<Vec<_>>();
    let mut plan = Vec::with_capacity(remaining.len());
    for i in start[0]..end[0] {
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

// Both sides are at a prefix cut. An immovable head has exactly one
// possible original position. Reuse the ordinary extension predicates
// for it (including the optional key read between helper and lookup).
// In particular a counter stays a single 2:8 block and cannot borrow a
// later map operation. All positions are absolute in the unsliced path.
pub(super) fn segments(
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    mut at: [usize; 2],
    policy: &Rules<'_>,
    room: &mut usize,
) -> Option<Vec<Step>> {
    let words = [0, 1].map(|s| Word {
        side: &sides[s],
        ids: paths[s],
        events: &sample.events[s],
        length: sample.input["packet_length"],
        permissions: policy.permissions,
    });
    let ends = paths.map(<[usize]>::len);
    let mut used: Ideal = [0, 1].map(|s| (0..ends[s]).map(|i| i < at[s]).collect());
    let mut plan = Vec::new();
    while at != ends {
        if (0..2).any(|s| at[s] >= ends[s]) {
            return None;
        }
        let mut next = at;
        let space = policy.permissions.space(words[0].site(at[0]));
        if space != policy.permissions.space(words[1].site(at[1])) {
            return None;
        }
        for s in 0..2 {
            while space.is_some()
                && next[s] < ends[s]
                && policy.permissions.space(words[s].site(next[s])) == space
            {
                next[s] += 1;
            }
        }
        if next == at {
            let mut choices = extend(&words, &used, policy, room).ok()?;
            if choices.len() != 1 {
                return None;
            }
            let step = choices.pop()?;
            for s in 0..2 {
                next[s] += step.positions[s].len();
            }
            plan.push(step);
        } else {
            if at[0] == next[0] || at[1] == next[1] {
                return None;
            }
            let steps = whole(&words, at, next, room)
                .ok()?
                .or_else(|| ranked::interval(sides, paths, sample, at, next, policy))?;
            plan.extend(steps);
        }
        for s in 0..2 {
            used[s][at[s]..next[s]].fill(true);
        }
        at = next;
    }
    plan.iter()
        .any(|s| !matches!(s.block, Block::Keep))
        .then_some(plan)
}

pub(super) fn find(
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    policy: &Rules<'_>,
    room: &mut usize,
) -> Result<Option<Vec<Step>>, String> {
    let words = [0, 1].map(|s| Word {
        side: &sides[s],
        ids: paths[s],
        events: &sample.events[s],
        length: sample.input["packet_length"],
        permissions: policy.permissions,
    });
    let start = [0, 1].map(|s| sides[s].prefix_len(paths[s]));
    if (start[0] == 0) != (start[1] == 0) {
        return Ok(None);
    }
    let last = [0, 1].map(|s| words[s].fields(paths[s].len() - 1));
    if last[0] != last[1] {
        return Ok(None);
    }
    if let Some(plan) = whole(&words, start, paths.map(<[usize]>::len), room)? {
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
        for step in extend(&words, &used, policy, room)?.into_iter().rev() {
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
