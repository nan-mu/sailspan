//! Materialize a complete input and all its enabled terminal chains once.
//! No field or visit may choose a different peer from the rest of its word.
use super::super::super::independence::writer;
use super::*;

// A chunk may have 256 different actions. Avoid constructing a symbolic
// pair for every combination when a single universal query proves all
// proposed constants on their respective enabled domains.
pub(super) fn index_actions(engine: &mut Engine<'_>, sides: &mut [Side; 2]) -> Result<(), String> {
    if !sides.iter().any(|s| s.private_coverage.is_some()) {
        return Ok(());
    }
    for side in sides {
        if !engine.sat(&E::Bool(true))? {
            return Err("empty action domain".into());
        }
        let mut model = engine.model();
        let mut violations = vec![];
        for path in &side.paths {
            let id = *path.last().unwrap();
            let case = &side.events[id].1;
            let action = &case.fields["action"];
            let value = model.scalar(action)?;
            side.fixed_actions.insert(id, value);
            violations.push(and(
                case.guard.clone(),
                not(eq(action.clone(), bits64(value, 64))),
            ));
        }
        drop(model);
        if engine.sat(&combine(violations, false))? {
            side.fixed_actions.clear();
        }
    }
    Ok(())
}

pub(super) fn unequal_actions(sides: &[Side; 2], i: usize, j: usize) -> bool {
    matches!((sides[0].fixed_actions.get(&i), sides[1].fixed_actions.get(&j)),
             (Some(a), Some(b)) if a != b)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Origin {
    Entry,
    Write { case: usize, byte: u64 },
}

#[derive(Debug, Serialize)]
pub struct Event {
    pub fields: Input,
    pub sources: Vec<Origin>,
}

#[derive(Debug, Serialize)]
pub struct Sample {
    pub input: Input,
    pub terminals: [Vec<usize>; 2],
    pub events: [BTreeMap<usize, Event>; 2],
}

impl Sample {
    pub(super) fn capture(
        engine: &Engine<'_>,
        sides: &[Side; 2],
        input: Input,
    ) -> Result<Self, String> {
        let mut model = engine.model();
        let mut sample = Self {
            input,
            terminals: Default::default(),
            events: Default::default(),
        };
        for (s, side) in sides.iter().enumerate() {
            let events = &mut sample.events[s];
            for path in &side.paths {
                let end = *path.last().unwrap();
                if model.scalar(&side.events[end].1.guard)? == 0 {
                    continue;
                }
                sample.terminals[s].push(end);
                for (pos, &id) in path.iter().enumerate() {
                    if events.contains_key(&id) {
                        continue;
                    }
                    let (site, c) = &side.events[id];
                    if model.scalar(&c.guard)? == 0 {
                        return Err("inactive predecessor in sample".into());
                    }
                    let fields = c
                        .fields
                        .iter()
                        .map(|(k, v)| Ok((k.clone(), model.scalar(v)?)))
                        .collect::<Result<Input, String>>()?;
                    let mut sources = vec![];
                    if let Some(write) = writer(site.kind) {
                        for k in 0..fields["width"] {
                            let addr = u128::from(fields["offset"]) + u128::from(k);
                            let source = path[..pos].iter().rev().find_map(|&case| {
                                if side.events[case].0.kind != write {
                                    return None;
                                }
                                let prev = &events[&case].fields;
                                if ["map_id", "key"]
                                    .iter()
                                    .any(|key| fields.get(*key) != prev.get(*key))
                                {
                                    return None;
                                }
                                let byte = addr.checked_sub(u128::from(prev["offset"]))?;
                                (byte < u128::from(prev["width"])).then_some(Origin::Write {
                                    case,
                                    byte: byte as u64,
                                })
                            });
                            sources.push(source.unwrap_or(Origin::Entry));
                        }
                    }
                    events.insert(id, Event { fields, sources });
                }
            }
            if sample.terminals[s].is_empty() {
                return Err("empty terminal sample".into());
            }
        }
        Ok(sample)
    }

    pub(super) fn active<'a>(
        &'a self,
        side: &'a Side,
        s: usize,
    ) -> impl Iterator<Item = &'a [usize]> {
        side.paths
            .iter()
            .filter(move |p| self.terminals[s].binary_search(p.last().unwrap()).is_ok())
            .map(Vec::as_slice)
    }
}

#[derive(Debug, Serialize)]
pub struct Difference {
    pub edge: [Site; 2],
    pub sample: usize,
    pub from_left: bool,
    pub terminal: usize,
    /// (peer terminal, first different zero-based rank).
    pub against: Vec<[usize; 2]>,
}

pub(super) fn visits(path: &[usize], side: &Side, site: Site) -> Vec<usize> {
    path.iter()
        .copied()
        .filter(|id| side.events[*id].0 == site)
        .collect()
}

pub(super) type Prefixes = [Vec<[usize; 2]>; 2];

pub(super) fn difference(
    sides: &[Side; 2],
    edge: Edge,
    sample: usize,
    data: &Sample,
    prior: Option<&Prefixes>,
) -> Option<Difference> {
    for s in 0..2 {
        let t = 1 - s;
        for x in data.active(&sides[s], s) {
            let xs = visits(x, &sides[s], edge[s]);
            let mut against = vec![];
            for y in data.active(&sides[t], t) {
                let ys = visits(y, &sides[t], edge[t]);
                let first = xs
                    .iter()
                    .zip(&ys)
                    .position(|(a, b)| {
                        prior.is_some_and(|p| p[s][*a] != p[t][*b])
                            || data.events[s][a].fields != data.events[t][b].fields
                    })
                    .or_else(|| (xs.len() != ys.len()).then_some(xs.len().min(ys.len())));
                let Some(rank) = first else {
                    against.clear();
                    break;
                };
                against.push([*y.last().unwrap(), rank]);
            }
            if !against.is_empty() {
                return Some(Difference {
                    edge,
                    sample,
                    from_left: s == 0,
                    terminal: *x.last().unwrap(),
                    against,
                });
            }
        }
    }
    None
}

// Many terminal paths share exactly the same sequence of references
// for a given site. Union their guards before comparing projected words.
pub(super) type Words = BTreeMap<Site, Vec<(Vec<usize>, E)>>;
pub(super) fn words(
    engine: &mut Engine<'_>,
    side: &Side,
    room: &mut usize,
) -> Result<Words, String> {
    let mut out = Words::new();
    let sites = side.events.iter().map(|e| e.0).collect::<BTreeSet<_>>();
    for site in sites {
        let mut map = BTreeMap::<Vec<usize>, Vec<E>>::new();
        for path in &side.paths {
            spend(room, path.len())?;
            map.entry(visits(path, side, site))
                .or_default()
                .push(side.guard(path));
        }
        out.insert(
            site,
            map.into_iter()
                .map(|(ids, guards)| (ids, engine.bind(combine(guards, false))))
                .collect(),
        );
    }
    Ok(out)
}

pub(super) fn gap(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    words: &[Words; 2],
    edge: Edge,
    room: &mut usize,
    prior: Option<&Prefixes>,
) -> Result<E, String> {
    let (xs, ys) = (&words[0][&edge[0]], &words[1][&edge[1]]);
    let mut left = vec![vec![]; xs.len()];
    let mut right = vec![vec![]; ys.len()];
    for ((x, g), row) in xs.iter().zip(&mut left) {
        for ((y, h), col) in ys.iter().zip(&mut right) {
            spend(room, 1 + x.len().min(y.len()))?;
            if x.len() != y.len()
                || matches!((&x[..], &y[..]), ([i], [j]) if unequal_actions(sides, *i, *j))
                || prior.is_some_and(|p| x.iter().zip(y).any(|(&i, &j)| p[0][i] != p[1][j]))
            {
                continue;
            }
            let mut terms = vec![g.clone(), h.clone()];
            for (&i, &j) in x.iter().zip(y) {
                terms.push(sides[0].events[i].1.same_payload(
                    engine,
                    &sides[1].events[j].1,
                    false,
                )?);
            }
            let both = engine.bind(combine(terms, true));
            row.push(both.clone());
            col.push(both);
        }
    }
    Ok(combine(
        xs.iter()
            .zip(left)
            .chain(ys.iter().zip(right))
            .map(|((_, guard), peers)| and(guard.clone(), not(combine(peers, false))))
            .collect(),
        false,
    ))
}

pub(super) struct Samples<'a> {
    pub list: Vec<Sample>,
    pub saved: Option<&'a [Input]>,
}

impl Samples<'_> {
    // The caller must have just established satisfiability on the full domain.
    pub fn capture(
        &mut self,
        engine: &mut Engine<'_>,
        sides: &[Side; 2],
        query: &E,
    ) -> Result<usize, String> {
        if self.list.len() >= 1024 {
            return Err("witness budget exceeded".into());
        }
        let input = match self.saved {
            Some(inputs) => inputs
                .get(self.list.len())
                .ok_or("missing witness input")?
                .clone(),
            None => engine.assignment(engine.model().free_input()?)?,
        };
        engine.select(&input)?;
        if !engine.sat(query)? {
            return Err("sample does not witness this obligation".into());
        }
        let sample = Sample::capture(engine, sides, input)?;
        engine.clear_selection();
        self.list.push(sample);
        Ok(self.list.len() - 1)
    }
}

pub(super) fn screen(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    samples: &mut Samples<'_>,
    room: &mut usize,
) -> Result<(Vec<Edge>, Vec<Difference>), String> {
    let mut accepted = vec![];
    let mut rejected = vec![];
    let projections = [
        words(engine, &sides[0], room)?,
        words(engine, &sides[1], room)?,
    ];
    // Most raw cross-products are rejected by one concrete sample.
    // Charge the selector budget only for the survivors of this test.
    for edge in catalog(sides, 65_536)?.0 {
        if let Some(reason) = samples
            .list
            .iter()
            .enumerate()
            .find_map(|(i, s)| difference(sides, edge, i, s, None))
        {
            rejected.push(reason);
            continue;
        }
        let query = gap(engine, sides, &projections, edge, room, None)?;
        if engine.residual(&query)? {
            let id = samples.capture(engine, sides, &query)?;
            rejected.push(
                difference(sides, edge, id, &samples.list[id], None)
                    .ok_or("unconfirmed visit difference")?,
            );
        } else {
            if accepted.len() >= 4096 {
                return Err("surviving candidate budget exceeded".into());
            }
            accepted.push(edge);
        }
    }
    Ok((accepted, rejected))
}
