use super::super::super::independence::{exchange, past_conflict, writer};
use super::*;
use crate::whole_model::tree_verification::compare::overlap;

pub(super) type Targets = [BTreeSet<Site>; 2];
type Visit = (usize, [usize; 2]);

fn aligns(x: &Path<'_>, y: &Path<'_>, edges: &[Edge]) -> (Vec<Visit>, Vec<usize>) {
    let ranks = [fixed::visits(x), fixed::visits(y)];
    let mut visits = vec![];
    let mut absent = vec![];
    for (e, [a, b]) in edges.iter().enumerate() {
        let (xs, ys) = (ranks[0].get(a), ranks[1].get(b));
        if xs.map(Vec::len) != ys.map(Vec::len) {
            absent.push(e);
            continue;
        }
        for (&i, &j) in xs.into_iter().flatten().zip(ys.into_iter().flatten()) {
            visits.push((e, [i, j]));
        }
    }
    (visits, absent)
}

// No projection across a missing barrier. The conservative frame test
// also protects chains of dependencies through omitted operations.
fn swap(
    engine: &Engine<'_>,
    p: &Path<'_>,
    i: usize,
    j: usize,
    targets: &BTreeSet<Site>,
    permissions: Permissions,
) -> Option<E> {
    let independent = |a, b| exchange(engine, p.side, p.ids[a], p.ids[b], permissions);
    let mut terms = vec![independent(i, j)?];
    for k in i.min(j) + 1..i.max(j) {
        if !targets.contains(&p.event(k).0) {
            terms.push(independent(i, k)?);
            terms.push(independent(k, j)?);
        }
    }
    Some(combine(terms, true))
}

fn supported(p: &Path<'_>, at: usize, targets: &BTreeSet<Site>) -> E {
    let (s, r) = p.event(at);
    let Some(kind) = writer(s.kind) else {
        return E::Bool(true);
    };
    let mut checks = vec![];
    for i in 0..at {
        let (t, w) = p.event(i);
        if targets.contains(t) {
            continue;
        }
        if t.kind == kind {
            checks.push(not(past_conflict(r, w)));
        }
        if matches!(t.kind, "helper_call" | "map_lookup") {
            return E::Bool(false);
        }
    }
    combine(checks, true)
}

fn entry(p: &Path<'_>, at: usize) -> Vec<E> {
    let (site, read) = p.event(at);
    let Some(kind) = writer(site.kind) else {
        return vec![];
    };
    let writes = (0..at)
        .filter_map(|i| {
            let (s, c) = p.event(i);
            (s.kind == kind).then_some(c)
        })
        .collect::<Vec<_>>();
    if writes.is_empty() {
        return vec![];
    }
    (0..8)
        .map(|k| super::super::super::independence::entry_byte(read, k, &writes))
        .collect()
}

pub(super) struct Order<'a> {
    pub edges: &'a [Edge],
    pub targets: &'a Targets,
    pub permissions: Permissions,
}

impl Order<'_> {
    // The two projections have a common occurrence alphabet (edge, rank).
    // An edge crossing is conditional on *both* selectors. Shared endpoints
    // are one visit, never two separate effects on that side.
    pub fn build(
        &self,
        engine: &mut Engine<'_>,
        x: &Path<'_>,
        y: &Path<'_>,
        room: &mut usize,
        necessary_only: bool,
    ) -> Result<Option<Match>, String> {
        let enabled = engine.bind(and(x.side.guard(x.ids), y.side.guard(y.ids)));
        if !engine.residual(&enabled)? {
            return Ok(None);
        }
        let (visits, absent) = aligns(x, y, self.edges);
        let mut valid: Vec<_> = absent.into_iter().map(|e| (e, E::Bool(false))).collect();
        let mut constraints = BTreeMap::<[usize; 2], Vec<E>>::new();
        for (at, &(e, [a, b])) in visits.iter().enumerate() {
            let same = x.event(a).1.same_payload(engine, &y.event(b).1, false)?;
            let mut left = if necessary_only { vec![] } else { entry(x, a) };
            let mut right = if necessary_only { vec![] } else { entry(y, b) };
            let bytes = left.len().max(right.len());
            left.resize(bytes, E::Bool(true));
            right.resize(bytes, E::Bool(true));
            let origins = combine(
                left.into_iter().zip(right).map(|(p, q)| eq(p, q)).collect(),
                true,
            );
            let guard = if necessary_only {
                same
            } else {
                combine(
                    vec![
                        same,
                        origins,
                        supported(x, a, &self.targets[0]),
                        supported(y, b, &self.targets[1]),
                    ],
                    true,
                )
            };
            valid.push((e, engine.bind(guard)));
            spend(room, at)?;
            for &(f, [c, d]) in &visits[..at] {
                if a.cmp(&c) == b.cmp(&d) {
                    continue;
                }
                let ok = if necessary_only {
                    // Lack of a swap licence or a supporting proof is not
                    // evidence that two operations actually conflict.
                    if a == c || b == d {
                        continue;
                    }
                    let (Some(l), Some(r)) = (collision(x, a, c), collision(y, b, d)) else {
                        continue;
                    };
                    Some(not(and(l, r)))
                } else if a == c || b == d {
                    if self.edges[e][0].kind != "packet_read" {
                        None
                    } else if a == c {
                        swap(engine, y, b, d, &self.targets[1], self.permissions)
                    } else {
                        swap(engine, x, a, c, &self.targets[0], self.permissions)
                    }
                } else {
                    swap(engine, x, a, c, &self.targets[0], self.permissions)
                        .zip(swap(engine, y, b, d, &self.targets[1], self.permissions))
                        .map(|(l, r)| and(l, r))
                };
                constraints
                    .entry([f, e])
                    .or_default()
                    .push(ok.unwrap_or(E::Bool(false)));
            }
        }
        let compatible = constraints
            .into_iter()
            .map(|(pair, tests)| (pair, engine.bind(combine(tests, true))))
            .collect();
        Ok(Some(Match {
            terminals: [*x.ids.last().unwrap(), *y.ids.last().unwrap()],
            enabled,
            required: vec![],
            valid,
            compatible,
        }))
    }
}

#[derive(Debug, Serialize)]
pub struct Veto {
    pub edge: Edge,
    pub anchor: Edge,
    pub sample: usize,
    /// Anchor and rejected occurrence on each side, as original case IDs.
    pub cases: [[usize; 2]; 2],
}

fn collision(x: &Path<'_>, i: usize, j: usize) -> Option<E> {
    let ((a, p), (b, q)) = (x.event(i), x.event(j));
    match (a.kind, b.kind) {
        ("packet_write", "packet_read" | "packet_write")
        | ("packet_read", "packet_write")
        | ("map_write", "map_read" | "map_write")
        | ("map_read", "map_write") => overlap(p, q),
        _ => None,
    }
}

// A definite conflict with a mutually forced edge can refute an optional
// pairing. Restrict the witness to unique active histories at this input.
// The surviving anchors must themselves pass the subsequent joint proof.
pub(super) fn veto(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    edges: &mut Vec<Edge>,
    samples: &mut Samples<'_>,
    room: &mut usize,
) -> Result<Vec<Veto>, String> {
    let forced: Vec<_> = edges
        .iter()
        .map(|pair| {
            edges
                .iter()
                .all(|other| pair == other || (pair[0] != other[0] && pair[1] != other[1]))
        })
        .collect();
    if forced.iter().all(|&b| b) || !forced.iter().any(|&b| b) {
        return Ok(vec![]);
    }
    for side in sides {
        spend(room, side.paths.len().saturating_mul(side.paths.len()))?;
    }
    let unique = |side: &Side| {
        side.paths
            .iter()
            .map(|p| {
                let others = side
                    .paths
                    .iter()
                    .filter(|q| q.last() != p.last())
                    .map(|q| side.guard(q))
                    .collect();
                and(side.guard(p), not(combine(others, false)))
            })
            .collect::<Vec<_>>()
    };
    let [xs, ys] = sides.each_ref().map(unique);
    let mut rejected = BTreeMap::new();
    for (px, g) in sides[0].paths.iter().zip(xs) {
        for (py, h) in sides[1].paths.iter().zip(&ys) {
            spend(room, 1 + edges.len())?;
            let x = Path {
                side: &sides[0],
                ids: px,
            };
            let y = Path {
                side: &sides[1],
                ids: py,
            };
            let (visits, _) = aligns(&x, &y, edges);
            let mut both = None;
            for &(e, [a, b]) in &visits {
                if forced[e] || rejected.contains_key(&e) {
                    continue;
                }
                spend(room, visits.len())?;
                for &(f, [c, d]) in &visits {
                    if !forced[f] || a.cmp(&c) == b.cmp(&d) {
                        continue;
                    }
                    let Some(l) = collision(&x, a, c) else {
                        continue;
                    };
                    let Some(r) = collision(&y, b, d) else {
                        continue;
                    };
                    let on = both.get_or_insert_with(|| engine.bind(and(g.clone(), h.clone())));
                    let query = and(on.clone(), and(l, r));
                    if !engine.residual(&query)? {
                        continue;
                    }
                    let sample = samples.capture(engine, sides, &query)?;
                    rejected.insert(
                        e,
                        Veto {
                            edge: edges[e],
                            anchor: edges[f],
                            sample,
                            cases: [[px[c], px[a]], [py[d], py[b]]],
                        },
                    );
                    break;
                }
            }
        }
    }
    let mut iter = 0;
    edges.retain(|_| {
        let keep = !rejected.contains_key(&iter);
        iter += 1;
        keep
    });
    Ok(rejected.into_values().collect())
}
/// A role with an unaccounted-for possible source cannot stand in for
/// an independent earlier read. Its failed support is not a refutation.
pub(super) fn unsupported(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    edges: &[Edge],
    room: &mut usize,
) -> Result<Vec<Edge>, String> {
    let mut removed = BTreeSet::new();
    // Only readers can lose support. Neither a writing role nor a
    // helper/lookup role depends on this pruning pass.
    for s in 0..2 {
        let targets = edges.iter().map(|p| p[s]).collect::<BTreeSet<_>>();
        let mut checked = BTreeSet::new();
        for ids in &sides[s].paths {
            let p = Path {
                side: &sides[s],
                ids,
            };
            for (i, &id) in ids.iter().enumerate() {
                let (site, c) = p.event(i);
                if writer(site.kind).is_none() || !targets.contains(site) || !checked.insert(id) {
                    continue;
                }
                spend(room, 1 + i)?;
                let ok = supported(&p, i, &targets);
                if !matches!(ok, E::Bool(true))
                    && engine.residual(&and(c.guard.clone(), not(ok)))?
                {
                    removed.extend(edges.iter().filter(|e| e[s] == *site).copied());
                }
            }
        }
    }
    Ok(removed.into_iter().collect())
}

#[derive(Debug, Serialize)]
pub struct Alignment {
    pub terminals: [usize; 2],
    /// Each triple is an edge number and two original case IDs in rank order.
    pub links: Vec<[usize; 3]>,
    /// Indices in links, with the earlier left occurrence first.
    pub inversions: Vec<[usize; 2]>,
    /// Prefix lengths. All links, including shared endpoints, stay on one side.
    pub cuts: Vec<[usize; 2]>,
}

pub(super) fn alignments(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    edges: &[Edge],
    example: &[usize],
    problem: &Problem,
    room: &mut usize,
) -> Result<Vec<Alignment>, String> {
    let mut result = vec![];
    let chosen = |i: &usize| example.binary_search(i).is_ok();
    let mut covered = BTreeMap::<(usize, usize), Vec<E>>::new();
    for pair in &problem.pairs {
        let mut tests = vec![pair.enabled.clone()];
        tests.extend(
            pair.valid
                .iter()
                .filter(|(e, _)| chosen(e))
                .map(|(_, ok)| ok.clone()),
        );
        tests.extend(
            pair.compatible
                .iter()
                .filter(|([a, b], _)| chosen(a) && chosen(b))
                .map(|(_, ok)| ok.clone()),
        );
        let valid = engine.bind(combine(tests, true));
        if !engine.sat(&valid)? {
            continue;
        }
        let [x, y] = [0, 1].map(|s| {
            let terminal = pair.terminals[s];
            covered
                .entry((s, terminal))
                .or_default()
                .push(valid.clone());
            let side = &sides[s];
            let ids = side
                .paths
                .iter()
                .find(|p| p.last() == Some(&terminal))
                .unwrap();
            Path { side, ids }
        });
        let (mut visits, absent) = aligns(&x, &y, edges);
        if absent.iter().any(chosen) {
            return Err("missing visit in selected alignment".into());
        }
        visits.retain(|(i, _)| chosen(i));
        visits.sort_by_key(|(_, pos)| *pos);
        let mut inversions = vec![];
        for (i, (_, p)) in visits.iter().enumerate() {
            spend(room, i)?;
            for (j, (_, q)) in visits[..i].iter().enumerate() {
                if p[0] > q[0] && p[1] < q[1] {
                    inversions.push([j, i]);
                }
            }
        }
        let mut cuts = vec![];
        for i in 0..=x.ids.len() {
            spend(room, visits.len())?;
            let j = visits
                .iter()
                .filter(|(_, p)| p[0] < i)
                .map(|(_, p)| p[1] + 1)
                .max()
                .unwrap_or(0);
            if visits.iter().all(|(_, p)| (p[0] < i) == (p[1] < j)) {
                cuts.push([i, j]);
            }
        }
        let links = visits
            .into_iter()
            .map(|(e, [i, j])| [e, x.ids[i], y.ids[j]])
            .collect();
        result.push(Alignment {
            terminals: pair.terminals,
            links,
            inversions,
            cuts,
        });
    }
    for (s, side) in sides.iter().enumerate() {
        for path in &side.paths {
            let peers = covered
                .remove(&(s, *path.last().unwrap()))
                .unwrap_or_default();
            // A gap impossible even with duplicate hash keys cannot be
            // reachable with ownership. Any satisfiable case still needs
            // the full contract, just like the two original coverage checks.
            if engine.residual(&and(side.guard(path), not(combine(peers, false))))? {
                return Err("uncovered alignment".into());
            }
        }
    }
    Ok(result)
}
