//! Construct plans within a single packet or live map interval before
//! exploring pairs of ideals.
//! Failure here has no evidentiary value. The caller checks the real swaps,
//! fields, sources and symbolic guards and retains the original fallback.
use super::super::footprint::{Byte, Ranks};
use super::{
    Block, Rules, Side, Space, Version, evidence,
    ideals::{self, Step},
};
use std::collections::{BTreeMap, VecDeque};
#[cfg(test)]
mod tests;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Access {
    write: bool,
    bytes: Vec<Byte>,
}

impl Access {
    fn single(write: bool, b: Byte) -> Self {
        Self {
            write,
            bytes: vec![b],
        }
    }
}

type Queues = BTreeMap<Access, [VecDeque<usize>; 2]>;

// Keep the common multiplicity of each wide label. Reserve a distinct
// set of singles for every excess wide transfer *before* pairing singles.
// Read and write queues are disjoint even at identical byte ranks.
fn groups(queues: &Queues, space: Space, version: Version) -> Option<Vec<(Block, Access)>> {
    let general = version >= Version::V6;
    let mut singles = BTreeMap::new();
    let mut groups = vec![];
    for (access, ids) in queues {
        if (general || !access.write)
            && let [b] = access.bytes.as_slice()
        {
            singles.insert((access.write, *b), ids.each_ref().map(VecDeque::len));
        }
    }
    for (access, ids) in queues {
        if (general || !access.write) && access.bytes.len() == 1 {
            continue;
        }
        let [l, r] = ids.each_ref().map(VecDeque::len);
        groups.extend(std::iter::repeat_n((Block::Keep, access.clone()), l.min(r)));
        if l == r {
            continue;
        }
        if !general && (access.write || access.bytes.len() != 2) {
            return None;
        }
        let kind = match (space, access.write) {
            (Space::Packet, false) => "packet_read",
            (Space::Packet, true) => "packet_write",
            (Space::Map, false) => "map_read",
            (Space::Map, true) => "map_write",
        };
        let block = Block::transfer(kind, l > r, access.bytes.len() as u8)?;
        let thin = usize::from(l > r);
        let n = l.abs_diff(r);
        for byte in &access.bytes {
            let free = &mut singles.get_mut(&(access.write, *byte))?[thin];
            *free = free.checked_sub(n)?;
        }
        groups.extend(std::iter::repeat_n((block, access.clone()), n));
    }
    for ((write, byte), [l, r]) in singles {
        if l != r {
            return None;
        }
        groups.extend(std::iter::repeat_n(
            (Block::Keep, Access::single(write, byte)),
            l,
        ));
    }
    Some(groups)
}

// Each byte gives a chain of writes. Every reading block lies after the
// previous write and before the next, for *every* byte in that block.
fn schedule(groups: &[(Block, Access)]) -> Option<Vec<usize>> {
    let mut writers = BTreeMap::new();
    for (i, (_, access)) in groups.iter().enumerate() {
        if access.write {
            for b in &access.bytes {
                if writers.insert((b.address, b.prior_writes), i).is_some() {
                    return None;
                }
            }
        }
    }
    let mut predecessors = vec![0usize; groups.len()];
    let mut successors = vec![vec![]; groups.len()];
    let mut edge = |from: usize, to: usize| {
        successors[from].push(to);
        predecessors[to] += 1;
    };
    for (i, (_, access)) in groups.iter().enumerate() {
        for b in &access.bytes {
            if b.prior_writes > 0 {
                edge(*writers.get(&(b.address, b.prior_writes - 1))?, i);
            }
            if !access.write
                && let Some(&next) = writers.get(&(b.address, b.prior_writes))
            {
                edge(i, next);
            }
        }
    }
    let mut ready: VecDeque<_> = predecessors
        .iter()
        .enumerate()
        .filter_map(|(i, &degree)| (degree == 0).then_some(i))
        .collect();
    let mut order = Vec::with_capacity(groups.len());
    while let Some(i) = ready.pop_front() {
        order.push(i);
        for &j in &successors[i] {
            predecessors[j] -= 1;
            if predecessors[j] == 0 {
                ready.push_back(j);
            }
        }
    }
    (order.len() == groups.len()).then_some(order)
}

pub(super) fn propose(
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    room: &mut usize,
    policy: &Rules<'_>,
) -> Option<Vec<Step>> {
    let start = [0, 1].map(|s| sides[s].prefix_len(paths[s]));
    let end = paths.map(|p| p.len() - 1);
    if (start[0] == 0) != (start[1] == 0) {
        return None;
    }
    // A proposal can induce quadratically many adjacent swaps. Reserve
    // space for the complete proposal without starving the general search.
    let n = end[0]
        .checked_sub(start[0])?
        .checked_add(end[1].checked_sub(start[1])?)?;
    let cost = n.checked_mul(n)?;
    if cost > *room / 2 {
        return None;
    }
    if policy.version >= Version::V4
        && (0..2).any(|s| {
            paths[s][start[s]..end[s]]
                .iter()
                .any(|&id| policy.permissions.space(sides[s].events[id].0) != Some(Space::Packet))
        })
    {
        // A pointwise Keep or Counter32 can have different lengths on
        // the two sides. Only advance after checking the original chunk.
        let mut extra = *room / 2 - cost;
        let initial = extra;
        let steps = ideals::segments(sides, paths, sample, start, policy, &mut extra)?;
        *room -= cost + (initial - extra);
        return Some(steps);
    }
    let mut steps = interval(sides, paths, sample, start, end, policy)?;
    steps.push(Step {
        block: Block::Keep,
        positions: end.map(|i| vec![i]),
    });
    *room -= cost;
    Some(steps)
}

// Only swaps inside this interval are proposed. Local writer indices
// therefore start at zero. The caller checks sources on the entire word.
pub(super) fn interval(
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    sample: &evidence::Sample,
    start: [usize; 2],
    end: [usize; 2],
    policy: &Rules<'_>,
) -> Option<Vec<Step>> {
    let mut queues = Queues::new();
    let space = policy
        .permissions
        .space(sides[0].events[*paths[0].get(start[0])?].0)?;
    let mut slot = None;
    for s in 0..2 {
        let mut ranks = Ranks::default();
        for (i, &case) in paths[s].iter().enumerate().take(end[s]).skip(start[s]) {
            let site = sides[s].events[case].0;
            let f = &sample.events[s][&case].fields;
            if policy.permissions.space(site) != Some(space) {
                return None;
            }
            match space {
                Space::Packet
                    if f.len() == 3
                        && f["offset"].checked_add(f["width"])?
                            <= sample.input["packet_length"] => {}
                Space::Map if f.len() == 5 => {
                    let key = (f["map_id"], f["key"]);
                    if *slot.get_or_insert(key) != key {
                        return None;
                    }
                }
                _ => return None,
            }
            let write = site.kind.ends_with("_write");
            let bytes = ranks.visit(write, f)?;
            queues.entry(Access { write, bytes }).or_default()[s].push_back(i);
        }
    }
    let groups = groups(&queues, space, policy.version)?;
    // Pure Keep words already have a cheaper, stable greedy test.
    if groups.iter().all(|(b, _)| matches!(b, Block::Keep)) {
        return None;
    }
    materialize(queues, &groups)
}

fn materialize(mut queues: Queues, groups: &[(Block, Access)]) -> Option<Vec<Step>> {
    let order = schedule(groups)?;
    let mut steps = Vec::with_capacity(order.len() + 1);
    for i in order {
        let (block, access) = &groups[i];
        let mut positions = [vec![], vec![]];
        for (s, ids) in positions.iter_mut().enumerate() {
            if block.lengths()[s] > 1 {
                for &b in &access.bytes {
                    ids.push(queues.get_mut(&Access::single(access.write, b))?[s].pop_front()?);
                }
            } else {
                ids.push(queues.get_mut(access)?[s].pop_front()?);
            }
        }
        steps.push(Step {
            block: *block,
            positions,
        });
    }
    if queues.values().flatten().any(|q| !q.is_empty()) {
        return None;
    }
    Some(steps)
}
