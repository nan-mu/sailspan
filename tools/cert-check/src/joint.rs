//! Replay whole-occurrence moves before expanding any byte lanes.
use super::{Event, Group, Mode, Occurrence, Plan, Region, Transfer};
use std::collections::BTreeMap;

fn body(w: &[Occurrence]) -> Vec<&Occurrence> {
    w.iter()
        .skip_while(|x| matches!(x.event, Event::ContextRead { .. }))
        .collect()
}

fn movable(mode: Mode, x: &Occurrence) -> Option<Transfer<'_>> {
    let t = x.event.access()?;
    (x.ordinal == 0 && (t.region == Region::Packet || mode == Mode::Isolated)).then_some(t)
}

fn apart(mode: Mode, x: &Occurrence, y: &Occurrence) -> bool {
    let (Some(a), Some(b)) = (movable(mode, x), movable(mode, y)) else {
        return false;
    };
    // Replay has already checked both nonempty half-open intervals.
    x.id != y.id
        && a.region == b.region
        && ((!a.write && !b.write)
            || a.offset + a.bytes.len() <= b.offset
            || b.offset + b.bytes.len() <= a.offset)
}

fn execute<'a>(mode: Mode, moves: &[usize], raw: &[&'a Occurrence]) -> Option<Vec<&'a Occurrence>> {
    let mut w = raw.to_vec();
    for &i in moves {
        let j = i.checked_add(1)?;
        if !apart(mode, w.get(i)?, w.get(j)?) {
            return None;
        }
        w.swap(i, j);
    }
    Some(w)
}

fn split(mode: Mode, wide: &[&Occurrence], narrow: &[&Occurrence]) -> bool {
    let [x] = wide else { return false };
    let Some(t) = movable(mode, x) else {
        return false;
    };
    matches!(t.bytes.len(), 2 | 4 | 8)
        && t.bytes.len() == narrow.len()
        && narrow.iter().enumerate().all(|(j, y)| {
            movable(mode, y).is_some_and(|u| {
                u.region == t.region
                    && u.write == t.write
                    && u.offset == t.offset + j
                    && u.bytes == [t.bytes[j]]
            })
        })
}

fn grouped(mode: Mode, gs: &[Group], mut l: &[&Occurrence], mut r: &[&Occurrence]) -> bool {
    for g in gs {
        let (Some((a, xs)), Some((b, ys))) = (
            l.split_at_checked(g.left.len()),
            r.split_at_checked(g.right.len()),
        ) else {
            return false;
        };
        let keep = matches!((a, b), ([x], [y]) if x.ordinal == y.ordinal && x.event == y.event);
        if !a.iter().map(|x| x.id).eq(g.left.iter().copied())
            || !b.iter().map(|y| y.id).eq(g.right.iter().copied())
            || !(keep || split(mode, a, b) || split(mode, b, a))
        {
            return false;
        }
        (l, r) = (xs, ys);
    }
    l.is_empty() && r.is_empty()
}

type Tag = (usize, usize);

#[derive(Eq, PartialEq)]
enum Lane<'a> {
    Byte(u32, Region, bool, usize, u8),
    Other(u32, &'a Event),
}

struct Atom<'a> {
    tag: Tag,
    lane: Lane<'a>,
    source: Option<Tag>,
}

// Index the last writer to each cell instead of rescanning each prefix.
// The write itself also records its predecessor, even for identical values.
fn atoms<'a>(w: &[&'a Occurrence]) -> Vec<Atom<'a>> {
    let mut out = Vec::new();
    let mut last = BTreeMap::new();
    for x in w {
        if let Some(t) = x.event.access() {
            for (j, &byte) in t.bytes.iter().enumerate() {
                let tag = (x.id, j);
                let a = t.offset + j;
                let cell = (t.region, a);
                out.push(Atom {
                    tag,
                    lane: Lane::Byte(x.ordinal, t.region, t.write, a, byte),
                    source: last.get(&cell).copied(),
                });
                if t.write {
                    last.insert(cell, tag);
                }
            }
        } else {
            out.push(Atom {
                tag: (x.id, 0),
                lane: Lane::Other(x.ordinal, &x.event),
                source: None,
            });
        }
    }
    out
}

fn original_sources(w: &[&Occurrence]) -> BTreeMap<Tag, Option<Tag>> {
    atoms(w).into_iter().map(|x| (x.tag, x.source)).collect()
}

fn sources_ok(a: &[&Occurrence], b: &[&Occurrence], l: &[&Occurrence], r: &[&Occurrence]) -> bool {
    let (l, r) = (atoms(l), atoms(r));
    if l.len() != r.len() {
        return false;
    }
    let left = original_sources(a);
    let right = original_sources(b);
    let pairs: BTreeMap<_, _> = l.iter().zip(&r).map(|(x, y)| (x.tag, y.tag)).collect();
    l.iter().zip(&r).all(|(x, y)| {
        x.lane == y.lane
            && left.get(&x.tag) == Some(&x.source)
            && right.get(&y.tag) == Some(&y.source)
            && match (x.source, y.source) {
                (None, None) => true,
                (Some(u), Some(v)) => pairs.get(&u) == Some(&v),
                _ => false,
            }
    })
}

pub(super) fn check(mode: Mode, p: &Plan, a: &[Occurrence], b: &[Occurrence]) -> bool {
    let (a, b) = (body(a), body(b));
    let (Some(l), Some(r)) = (
        execute(mode, &p.left_moves, &a),
        execute(mode, &p.right_moves, &b),
    ) else {
        return false;
    };
    grouped(mode, &p.groups, &l, &r) && sources_ok(&a, &b, &l, &r)
}
