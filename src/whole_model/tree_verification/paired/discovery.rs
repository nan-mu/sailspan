//! Eliminate the inputs of the *failure* relation. See Tsukada & Unno,
//! PLDI 2024, §2.2, Algorithm 1. A model fixes the input, never the edge
//! variables. The complement of the projected failures represents all
//! solutions, including mutually incompatible ones.
use super::super::solver::{Values, or};
use super::*;
use std::collections::BTreeSet;
pub mod joint;

type Input = BTreeMap<String, u64>;
type Edge = [Site; 2];

#[derive(Debug, Serialize, PartialEq, Eq)]
pub enum Status {
    Conditional,
    NoOrderedCover,
    Review,
}

#[derive(Debug, Serialize)]
pub struct Discovery {
    pub status: Status,
    pub reason: Option<String>,
    pub family: Option<Family>,
}

#[derive(Debug, Serialize)]
pub struct Family {
    pub directories: [Vec<Role>; 2],
    pub unreachable: [Vec<Role>; 2],
    pub candidates: Vec<[Role; 2]>,
    /// Necessary visit-word test only. Does not certify read sources.
    pub visit_candidates: Vec<usize>,
    // Every directory row needs at least one selected edge.
    pub cover: Vec<Vec<usize>>,
    pub rounds: Vec<Round>,
    // The union below is an index, not necessarily a solution.
    pub supported: Vec<usize>,
    pub example: Option<Vec<[Role; 2]>>,
    pub verification: Option<Report>,
}

#[derive(Debug, Serialize)]
pub struct Round {
    pub input: Input,
    pub obligations: Vec<Obligation>,
}

#[derive(Debug, Serialize)]
pub struct Obligation {
    pub from_left: bool,
    pub terminal: usize,
    pub alternatives: Vec<Alternative>,
}

#[derive(Debug, Serialize)]
pub struct Alternative {
    pub peer: usize,
    pub required: Vec<usize>,
    pub forbidden: Vec<usize>,
    /// The two selectors cannot both hold for this history pair.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conflicts: Vec<[usize; 2]>,
}

impl Alternative {
    fn accepts(&self, selected: &BTreeSet<usize>) -> bool {
        self.required.iter().all(|i| selected.contains(i))
            && self.forbidden.iter().all(|i| !selected.contains(i))
            && self
                .conflicts
                .iter()
                .all(|[a, b]| !selected.contains(a) || !selected.contains(b))
    }
}

impl Family {
    /// Exact membership without invoking a solver. Indices refer to candidates.
    pub fn accepts(&self, selected: &BTreeSet<usize>) -> bool {
        accepts(self.candidates.len(), &self.cover, &self.rounds, selected)
    }
}

fn accepts(n: usize, cover: &[Vec<usize>], rounds: &[Round], selected: &BTreeSet<usize>) -> bool {
    selected.iter().all(|i| *i < n)
        && cover
            .iter()
            .all(|row| row.iter().any(|i| selected.contains(i)))
        && rounds.iter().all(|r| {
            r.obligations
                .iter()
                .all(|o| o.alternatives.iter().any(|a| a.accepts(selected)))
        })
}

fn catalog(sides: &[Side; 2], limit: usize) -> Result<(Vec<Edge>, Vec<Vec<usize>>), String> {
    let [mut l, mut r] = sides.each_ref().map(|s| {
        s.events
            .iter()
            .map(|(site, _)| (*site, Vec::<usize>::new()))
            .collect::<BTreeMap<_, _>>()
    });
    let mut edges = vec![];
    for (&a, x) in &mut l {
        for (&b, y) in &mut r {
            if a.kind == b.kind && a.ordinal == b.ordinal {
                if edges.len() >= limit {
                    return Err("candidate budget exceeded".into());
                }
                x.push(edges.len());
                y.push(edges.len());
                edges.push([a, b]);
            }
        }
    }
    Ok((edges, l.into_values().chain(r.into_values()).collect()))
}

struct Match {
    terminals: [usize; 2],
    // All predicates are selector-free. A pair condition only matters
    // when both of its static edges are selected.
    enabled: E,
    valid: Vec<(usize, E)>,
    compatible: Vec<([usize; 2], E)>,
    required: Vec<usize>,
}

impl Match {
    fn build(
        engine: &mut Engine<'_>,
        x: &Path<'_>,
        y: &Path<'_>,
        ids: &BTreeMap<Edge, usize>,
        budget: &mut usize,
    ) -> Result<Option<Self>, String> {
        if x.ids.len() != y.ids.len() {
            return Ok(None);
        }
        let mut required = BTreeSet::new();
        let mut terms = vec![x.side.guard(x.ids), y.side.guard(y.ids)];
        for i in 0..x.ids.len() {
            let ((a, c), (b, d)) = (x.event(i), y.event(i));
            let Some(&id) = ids.get(&[*a, *b]) else {
                return Ok(None);
            };
            required.insert(id);
            terms.push(c.same_payload(engine, d, false)?);
        }
        let enabled = engine.bind(combine(terms, true));
        if !engine.sat(&enabled)? {
            return Ok(None);
        }
        let (lx, ry) = (fixed::visits(x), fixed::visits(y));
        let mut valid = vec![];
        for ([a, b], &id) in ids {
            if !lx.contains_key(a) && !ry.contains_key(b) {
                continue;
            }
            let ok = fixed::rank_guard(engine, x, y, lx.get(a), ry.get(b), budget)?;
            if !matches!(ok, E::Bool(true)) {
                valid.push((id, engine.bind(ok)));
            }
        }
        Ok(Some(Self {
            terminals: [*x.ids.last().unwrap(), *y.ids.last().unwrap()],
            enabled,
            valid,
            compatible: vec![],
            required: required.into_iter().collect(),
        }))
    }

    fn symbolic(&self, bits: &[E]) -> E {
        let mut tests = vec![self.enabled.clone()];
        tests.extend(self.required.iter().map(|&i| bits[i].clone()));
        tests.extend(
            self.valid
                .iter()
                .map(|(i, ok)| or(not(bits[*i].clone()), ok.clone())),
        );
        tests.extend(
            self.compatible
                .iter()
                .map(|([a, b], ok)| or(not(and(bits[*a].clone(), bits[*b].clone())), ok.clone())),
        );
        combine(tests, true)
    }

    fn project(&self, model: &mut Values<'_>, peer: usize) -> Result<Option<Alternative>, String> {
        if model.scalar(&self.enabled)? == 0 {
            return Ok(None);
        }
        let mut forbidden = vec![];
        for (i, ok) in &self.valid {
            if model.scalar(ok)? == 0 {
                forbidden.push(*i);
            }
        }
        let mut conflicts = vec![];
        for (pair, ok) in &self.compatible {
            if model.scalar(ok)? == 0 {
                conflicts.push(*pair);
            }
        }
        Ok(Some(Alternative {
            peer: self.terminals[peer],
            required: self.required.clone(),
            forbidden,
            conflicts,
        }))
    }
}

struct Row {
    source: usize,
    terminal: usize,
    active: E,
    peers: Vec<usize>,
}

struct Problem {
    rows: Vec<Row>,
    pairs: Vec<Match>,
    bad: E,
}

impl Problem {
    fn build(
        engine: &mut Engine<'_>,
        sides: &[Side; 2],
        bits: &[E],
        possible: impl Fn(usize, usize) -> bool,
        mut build: impl FnMut(
            &mut Engine<'_>,
            &Path<'_>,
            &Path<'_>,
            &mut usize,
        ) -> Result<Option<Match>, String>,
    ) -> Result<Self, String> {
        let mut rows = vec![];
        for (source, side) in sides.iter().enumerate() {
            for path in &side.paths {
                rows.push(Row {
                    source,
                    terminal: *path.last().unwrap(),
                    active: engine.bind(side.guard(path)),
                    peers: vec![],
                });
            }
        }
        let [l, r] = sides;
        let mut budget = 1_000_000usize;
        let mut pairs = vec![];
        let mut predicates = vec![];
        for (i, x) in l.paths.iter().enumerate() {
            for (j, y) in r.paths.iter().enumerate() {
                let eligible = possible(*x.last().unwrap(), *y.last().unwrap());
                budget = budget
                    .checked_sub(if eligible {
                        1 + x.len() + y.len() + bits.len()
                    } else {
                        1
                    })
                    .ok_or("history pair budget exceeded")?;
                if !eligible {
                    continue;
                }
                let Some(pair) = build(
                    engine,
                    &Path { side: l, ids: x },
                    &Path { side: r, ids: y },
                    &mut budget,
                )?
                else {
                    continue;
                };
                rows[i].peers.push(pairs.len());
                rows[l.paths.len() + j].peers.push(pairs.len());
                predicates.push(engine.bind(pair.symbolic(bits)));
                pairs.push(pair);
            }
        }
        let gaps = rows
            .iter()
            .map(|row| {
                and(
                    row.active.clone(),
                    not(combine(
                        row.peers.iter().map(|&i| predicates[i].clone()).collect(),
                        false,
                    )),
                )
            })
            .collect();
        Ok(Self {
            rows,
            pairs,
            bad: engine.bind(combine(gaps, false)),
        })
    }

    fn project(&self, model: &mut Values<'_>) -> Result<Vec<Obligation>, String> {
        let mut result = vec![];
        for row in &self.rows {
            if model.scalar(&row.active)? == 0 {
                continue;
            }
            let mut alternatives = vec![];
            for &p in &row.peers {
                if let Some(option) = self.pairs[p].project(model, 1 - row.source)? {
                    alternatives.push(option);
                }
            }
            result.push(Obligation {
                from_left: row.source == 0,
                terminal: row.terminal,
                alternatives,
            });
        }
        Ok(result)
    }
}

fn predicate(rows: &[Obligation], bits: &[E]) -> E {
    combine(
        rows.iter()
            .map(|row| {
                combine(
                    row.alternatives
                        .iter()
                        .map(|a| {
                            let positive = a.required.iter().map(|&i| bits[i].clone());
                            let negative = a.forbidden.iter().map(|&i| not(bits[i].clone()));
                            let conflicts = a
                                .conflicts
                                .iter()
                                .map(|[i, j]| not(and(bits[*i].clone(), bits[*j].clone())));
                            combine(positive.chain(negative).chain(conflicts).collect(), true)
                        })
                        .collect(),
                    false,
                )
            })
            .collect(),
        true,
    )
}
const ROUND_LIMIT: usize = 1024;

fn eliminate(
    engine: &mut Engine<'_>,
    problem: &Problem,
    bits: &[E],
    mut answer: E,
    replay: Option<&[Input]>,
) -> Result<(Vec<Round>, E), String> {
    let mut rounds = vec![];
    let mut room = 2_000_000usize;
    loop {
        let gap = and(answer.clone(), problem.bad.clone());
        // This check must have no sample binding. It proves completeness
        // even during replay when a supplied list of samples is too short.
        if !engine.sat(&gap)? {
            break;
        }
        if rounds.len() >= ROUND_LIMIT {
            return Err("projection budget exceeded".into());
        }
        let input = match replay {
            Some(xs) => xs
                .get(rounds.len())
                .ok_or("incomplete projection certificate")?
                .clone(),
            None => engine.assignment(engine.model().free_input()?)?,
        };
        engine.select(&input)?;
        if !engine.sat(&gap)? {
            return Err("sample excludes no remaining relation".into());
        }
        let obligations = problem.project(&mut engine.model())?;
        for row in &obligations {
            for alt in &row.alternatives {
                room = room
                    .checked_sub(
                        1 + alt.required.len() + alt.forbidden.len() + 2 * alt.conflicts.len(),
                    )
                    .ok_or("projection size budget exceeded")?;
            }
        }
        let success = engine.bind(predicate(&obligations, bits));
        // For all selectors under this input, success <-> !bad. Check this
        // independently of the model used to evaluate local predicates.
        engine.exclude(
            eq(success.clone(), problem.bad.clone()),
            "inexact input projection",
        )?;
        engine.clear_selection();
        answer = engine.bind(and(answer, success));
        rounds.push(Round { input, obligations });
    }
    if replay.is_some_and(|xs| xs.len() != rounds.len()) {
        return Err("unused projection samples".into());
    }
    Ok((rounds, answer))
}

fn solve(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    replay: Option<&[Input]>,
) -> Result<Discovery, String> {
    let mut config = smt::Config::new();
    config.set_param_value("timeout", "10000");
    config.set_param_value("model", "true");
    let ctx = smt::Context::new(config);
    let mut engine = Engine::new(&ctx, contract)?;
    let sides = histories(&mut engine, left, right, false)?;
    let (edges, cover) = catalog(&sides, 4096)?;
    let candidates: Vec<_> = edges.iter().map(|p| p.map(Role::from)).collect();
    let bits: Vec<_> = edges.iter().map(|_| engine.selector()).collect();
    let domain = engine.bind(combine(
        cover
            .iter()
            .map(|row| combine(row.iter().map(|&i| bits[i].clone()).collect(), false))
            .collect(),
        true,
    ));
    let ids = edges
        .iter()
        .copied()
        .enumerate()
        .map(|(i, e)| (e, i))
        .collect();
    let problem = Problem::build(
        &mut engine,
        &sides,
        &bits,
        |_, _| true,
        |e, x, y, b| Match::build(e, x, y, &ids, b),
    )?;
    let (rounds, answer) = eliminate(&mut engine, &problem, &bits, domain, replay)?;
    let (directories, unreachable, visit_candidates) = visits::screen(&mut engine, &sides, &edges)?;
    let mut family = Family {
        directories,
        unreachable,
        visit_candidates,
        candidates,
        cover,
        rounds,
        supported: vec![],
        example: None,
        verification: None,
    };
    if !engine.sat(&answer)? {
        return Ok(Discovery {
            status: Status::NoOrderedCover,
            reason: None,
            family: Some(family),
        });
    }

    // Compute existential edge support against the entire family. Choose
    // one reproducible member separately, preferring lower-numbered edges.
    let mut prefix = answer.clone();
    let mut selected = BTreeSet::new();
    for (i, bit) in bits.into_iter().enumerate() {
        if engine.sat(&and(answer.clone(), bit.clone()))? {
            if family.visit_candidates.binary_search(&i).is_err() {
                return Err("joint support disagrees with visit projection".into());
            }
            family.supported.push(i);
            let include = and(prefix.clone(), bit);
            if engine.sat(&include)? {
                prefix = engine.bind(include);
                selected.insert(i);
            }
        }
    }
    if !family.accepts(&selected) {
        return Err("invalid synthesized example".into());
    }
    let example: Vec<_> = selected
        .iter()
        .map(|&i| family.candidates[i].clone())
        .collect();
    let verified = analyze_fixed(left, right, contract, &example);
    if verified.verdict != Verdict::Conditional {
        return Err(format!(
            "independent fixed-joint check failed: {:?}",
            verified.reason
        ));
    }
    family.example = Some(example);
    family.verification = Some(verified);
    Ok(Discovery {
        status: Status::Conditional,
        reason: None,
        family: Some(family),
    })
}

/// Synthesize the family of ordered fixed relations for complete native indices.
pub fn discover(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
) -> Discovery {
    solve(left, right, contract, None).unwrap_or_else(|e| Discovery {
        status: Status::Review,
        reason: Some(e),
        family: None,
    })
}

pub fn replay(
    left: &impl ObservationIndex,
    right: &impl ObservationIndex,
    contract: &InputContract,
    saved: &serde_json::Value,
) -> Result<Discovery, String> {
    let rounds = saved["family"]["rounds"]
        .as_array()
        .ok_or("missing projection rounds")?;
    if rounds.len() > ROUND_LIMIT {
        return Err("too many projection samples".into());
    }
    let samples = rounds
        .iter()
        .map(|r| serde_json::from_value(r["input"].clone()).map_err(|e| e.to_string()))
        .collect::<Result<Vec<Input>, _>>()?;
    let fresh = solve(left, right, contract, Some(&samples))?;
    if serde_json::to_value(&fresh).map_err(|e| e.to_string())? != *saved {
        return Err("discovery evidence mismatch".into());
    }
    Ok(fresh)
}

mod visits;
