//! The two individual covers can use different peers for the same history.
//! For a fixed tree relation, require a *single* peer with both properties.
//! Checked plan guards under-approximate feasible plans. A difference in
//! packet byte multiplicity rules a pair out. Search failure never does.
use super::*;

#[derive(Debug, Serialize, PartialEq, Eq)]
pub enum SharedVerdict {
    Conditional,
    /// Relative to Relation::accepts, not an unconditional program difference.
    NoSharedRelation,
    Review,
}

#[derive(Debug, Serialize)]
pub struct Shared {
    pub verdict: SharedVerdict,
    pub reason: Option<String>,
    pub rounds: Vec<SharedRound>,
    /// During partial search, these additional clauses describe selections
    /// proved with the plans already checked. Failure here is inconclusive.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub certified: Option<Vec<Round>>,
    /// Indices into the original candidates. These do not change tree votes.
    pub supported: Vec<usize>,
    pub example: Option<Vec<usize>>,
    pub alignments: Vec<order::Alignment>,
}

#[derive(Debug, Serialize)]
pub struct SharedRound {
    #[serde(flatten)]
    pub sample: evidence::Sample,
    pub obligation: Obligation,
    pub excluded: Vec<PacketDifference>,
    /// Supplemental plans only. Their sample index names this shared round.
    pub plans: Vec<trace::Plan>,
}

impl ResultSet {
    /// True for a proven selection, false for one excluded by necessary
    /// constraints, None for an unresolved selection or a legacy report.
    pub fn accepts_shared(&self, selected: &BTreeSet<usize>) -> Option<bool> {
        let shared = self.shared.as_ref()?;
        let tree = self.relation.as_ref()?;
        if !tree.accepts(selected) || !shared.possible(selected) {
            return Some(false);
        }
        if shared.verdict == SharedVerdict::Review {
            return accepts(
                tree.candidates.len(),
                &tree.cover,
                shared.certified.as_ref()?,
                selected,
            )
            .then_some(true);
        }
        Some(true)
    }
}

impl Shared {
    fn possible(&self, selected: &BTreeSet<usize>) -> bool {
        self.rounds.iter().all(|round| {
            round
                .obligation
                .alternatives
                .iter()
                .any(|alt| alt.accepts(selected))
        })
    }
}

struct Cover {
    // J_M for each original history pair, with the same selectors.
    joint: Vec<E>,
    // Disjunction of verified selector-free guards per PAIR, never per side.
    plans: Vec<E>,
}

impl Cover {
    fn missing(&self, row: &Row) -> E {
        let witnesses = row
            .peers
            .iter()
            .map(|&p| and(self.joint[p].clone(), self.plans[p].clone()))
            .collect();
        and(row.active.clone(), not(combine(witnesses, false)))
    }
}

struct Checker<'a> {
    check_supply: bool,
    sides: &'a [Side; 2],
    policy: &'a Policy<'a>,
    paths: [BTreeMap<usize, &'a [usize]>; 2],
    cover: Cover,
    room: usize,
}

impl Checker<'_> {
    // All projections in one row are taken before the next solver query.
    // The input is pinned, but relation selectors remain free throughout.
    fn learn(
        &mut self,
        engine: &mut Engine<'_>,
        tree: &Search,
        row: &Row,
        input: Input,
        number: usize,
    ) -> Result<(SharedRound, E), String> {
        let sample = evidence::Sample::capture(engine, self.sides, input)?;
        let other = 1 - row.source;
        let mut round = SharedRound {
            sample,
            plans: vec![],
            excluded: vec![],
            obligation: Obligation {
                from_left: row.source == 0,
                terminal: row.terminal,
                alternatives: vec![],
            },
        };
        let mut model = engine.model();
        let active = row
            .peers
            .iter()
            .map(|&p| tree.problem.pairs[p].project(&mut model, other))
            .collect::<Result<Vec<_>, _>>()?;
        drop(model);
        let mut possible = vec![];
        for (&p, alt) in row.peers.iter().zip(active) {
            let Some(alt) = alt else {
                // Include the symbolic predicate even for a sampled inactive
                // peer; the equivalence check below must justify its omission.
                possible.push(self.cover.joint[p].clone());
                continue;
            };
            spend(
                &mut self.room,
                1 + alt.forbidden.len() + 2 * alt.conflicts.len(),
            )?;
            let ids = tree.problem.pairs[p].terminals;
            let paths = [0, 1].map(|s| self.paths[s][&ids[s]]);
            if let Some(diff) = mismatch(
                engine,
                self.sides,
                paths,
                &round.sample,
                alt.peer,
                &mut self.room,
                self.check_supply,
            )? {
                round.excluded.push(diff);
                continue;
            }
            possible.push(self.cover.joint[p].clone());
            round.obligation.alternatives.push(alt);
            let needed = and(
                tree.answer.clone(),
                and(
                    self.cover.joint[p].clone(),
                    not(self.cover.plans[p].clone()),
                ),
            );
            let trial = trace::Trial {
                sides: self.sides,
                paths,
                sample: &round.sample,
                index: number,
                ranked: self.check_supply,
            };
            if engine.sat(&needed)?
                && let Some((plan, guard)) =
                    trial.supplement(engine, self.policy, &mut self.room)?
            {
                self.cover.plans[p] = engine.bind(or(self.cover.plans[p].clone(), guard));
                round.plans.push(plan);
            }
        }
        let required = engine.bind(predicate(
            std::slice::from_ref(&round.obligation),
            &tree.bits,
        ));
        engine.exclude(
            not(eq(required.clone(), combine(possible, false))),
            "inexact shared projection",
        )?;
        Ok((round, engine.bind(and(tree.answer.clone(), required))))
    }
}

fn solve(
    engine: &mut Engine<'_>,
    check: &mut Checker<'_>,
    relation: &Relation,
    mut tree: Search,
    saved: Option<&[Input]>,
    saved_certified: Option<&[Input]>,
    out: &mut Shared,
) -> Result<(), String> {
    // A later round only shrinks the candidate family and enlarges the
    // proven guards. A discharged row therefore remains discharged.
    let mut unresolved = false;
    for row in &tree.problem.rows {
        loop {
            spend(&mut check.room, 1 + row.peers.len())?;
            let gap = and(tree.answer.clone(), check.cover.missing(row));
            if !engine.residual(&gap)? {
                break;
            }
            let n = out.rounds.len();
            if n >= ROUND_LIMIT {
                return Err("shared projection budget exceeded".into());
            }
            let input = match saved {
                Some(xs) => xs.get(n).ok_or("missing shared sample")?.clone(),
                None => engine.assignment(engine.model().free_input()?)?,
            };
            engine.select(&input)?;
            if !engine.sat(&gap)? {
                return Err("inactive shared sample".into());
            }
            let (round, answer) = check.learn(engine, &tree, row, input, n)?;
            tree.answer = answer;
            out.rounds.push(round);
            // Recheck progress for ALL remaining selectors at this input.
            // An uncovered peer with equal counts has no negative proof.
            let pending = engine.sat(&and(tree.answer.clone(), check.cover.missing(row)))?;
            engine.clear_selection();
            if pending {
                // Repeating this row with the same plan search cannot
                // progress. Other rows may still add plans or refute it.
                unresolved = true;
                break;
            }
        }
    }
    if !engine.sat(&tree.answer)? {
        out.verdict = SharedVerdict::NoSharedRelation;
        return Ok(());
    }
    for (pair, guard) in tree.problem.pairs.iter_mut().zip(&check.cover.plans) {
        pair.enabled = engine.bind(and(pair.enabled.clone(), guard.clone()));
    }
    if unresolved {
        // Project the *sufficient* predicate separately. Only a positive
        // result from this lower bound can be used, never its complement.
        tree.problem.bad = engine.bind(combine(
            tree.problem
                .rows
                .iter()
                .map(|row| check.cover.missing(row))
                .collect(),
            false,
        ));
        let (certified, lower) = eliminate(
            engine,
            &tree.problem,
            &tree.bits,
            tree.answer,
            saved_certified,
        )?;
        if !certified.is_empty() {
            out.reason = Some("some selections lack a certified common plan".into());
            out.certified = Some(certified);
            if !engine.sat(&lower)? {
                return Ok(());
            }
        }
        tree.answer = lower;
    }
    let (supported, selected) = if out.rounds.is_empty() {
        (
            relation.supported.clone(),
            relation.example.clone().ok_or("missing tree example")?,
        )
    } else {
        choose(engine, &tree.bits, &tree.answer)?
    };
    let set = selected.iter().copied().collect();
    if !relation.accepts(&set)
        || !out.possible(&set)
        || out
            .certified
            .as_ref()
            .is_some_and(|rounds| !accepts(tree.bits.len(), &relation.cover, rounds, &set))
    {
        return Err("invalid shared example".into());
    }
    out.alignments = order::alignments(
        engine,
        check.sides,
        &relation.candidates,
        &selected,
        &tree.problem,
        &mut check.room,
    )?;
    out.supported = supported;
    out.example = Some(selected);
    if out.certified.is_none() {
        out.verdict = SharedVerdict::Conditional;
    }
    Ok(())
}

pub(super) fn check<'a>(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    policy: &Policy<'_>,
    relation: &Relation,
    tree: Search,
    plans: impl Iterator<Item = (&'a trace::Plan, E)>,
    protocol: Protocol<'_>,
) -> Result<Shared, String> {
    let saved = protocol.saved.map(|s| &s["shared"]);
    let mut out = Shared {
        verdict: SharedVerdict::Review,
        reason: None,
        rounds: vec![],
        certified: None,
        supported: vec![],
        example: None,
        alignments: vec![],
    };
    let mut known = BTreeMap::<[usize; 2], Vec<E>>::new();
    for (plan, guard) in plans {
        known.entry(plan.terminals).or_default().push(guard);
    }
    let pairs = &tree.problem.pairs;
    let cover = Cover {
        joint: pairs
            .iter()
            .map(|p| engine.bind(p.symbolic(&tree.bits)))
            .collect(),
        plans: pairs
            .iter()
            .map(|p| {
                engine.bind(combine(
                    known.remove(&p.terminals).unwrap_or_default(),
                    false,
                ))
            })
            .collect(),
    };
    let mut checker = Checker {
        check_supply: protocol.projection == V3,
        sides,
        policy,
        cover,
        room: 10_000_000,
        paths: sides.each_ref().map(|s| {
            s.paths
                .iter()
                .map(|p| (*p.last().unwrap(), p.as_slice()))
                .collect()
        }),
    };
    let samples = saved.map(|s| inputs(s, "rounds")).transpose()?;
    let certified = saved
        .map(|s| {
            if s.get("certified").is_none() {
                Ok(vec![])
            } else {
                inputs(s, "certified")
            }
        })
        .transpose()?;
    let res = solve(
        engine,
        &mut checker,
        relation,
        tree,
        samples.as_deref(),
        certified.as_deref(),
        &mut out,
    );
    engine.clear_selection();
    if let Err(e) = res {
        if saved.is_some() {
            return Err(e);
        }
        out.certified = None;
        out.reason = Some(e);
    }
    if samples.is_some_and(|s| s.len() != out.rounds.len()) {
        return Err("unused shared samples".into());
    }
    Ok(out)
}
