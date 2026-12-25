//! Whole-history action refinement, independent of tree-level votes.
use super::*;
use crate::whole_model::tree_verification::paired::{blocks, independence};
mod ideals;
mod ranked;

impl Rules<'_> {
    fn transfer(&self, site: Site, wide_left: bool, width: u8) -> Option<Block> {
        self.permissions.space(site)?;
        let block = Block::transfer(site.kind, wide_left, width)?;
        (self.version >= V6 || matches!(block, Block::Packet16 { .. })).then_some(block)
    }
}

#[derive(Debug, Serialize)]
pub struct Certificate {
    pub verdict: Verdict,
    pub reason: Option<String>,
    pub samples: Vec<evidence::Sample>,
    pub plans: Vec<Plan>,
    /// Only present when one active source has a proved byte discrepancy
    /// against every active peer. A failed search alone gives no refutation.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub no_plan: Option<NoPlan>,
    /// Initial case slices are validated separately against native layouts.
    pub initial: [BTreeMap<usize, history::Prefix>; 2],
}

#[derive(Debug, Serialize)]
pub struct NoPlan {
    pub sample: usize,
    pub from_left: bool,
    pub terminal: usize,
    pub against: Vec<ByteDifference>,
}

#[derive(Debug, Serialize)]
pub struct Plan {
    pub terminals: [usize; 2],
    pub sample: usize,
    /// Each pair names the two original case IDs at an adjacent swap.
    pub swaps: [Vec<[usize; 2]>; 2],
    pub steps: Vec<Group>,
}

#[derive(Debug, Serialize)]
pub struct Group {
    block: Block,
    pub cases: [Vec<usize>; 2],
}

// Compare the byte provenance of the concrete witness independently of
// the symbolic inversion test. In a wide-to-narrow block the high byte
// of one write corresponds to byte zero of a different write.
fn sources(plan: &Plan, sides: &[Side; 2], sample: &evidence::Sample) -> Result<(), String> {
    use evidence::Origin::{Entry, Write};
    let mut image = BTreeMap::new();
    for step in &plan.steps {
        let [l, r] = [0, 1].map(|s| {
            let mut bytes = vec![];
            for &case in &step.cases[s] {
                let site = sides[s].events[case].0;
                if !matches!(
                    site.kind,
                    "packet_write" | "packet_read" | "map_write" | "map_read"
                ) {
                    continue;
                }
                let event = &sample.events[s][&case];
                for byte in 0..event.fields["width"] {
                    bytes.push(((case, byte), event.sources.get(byte as usize)));
                }
            }
            bytes
        });
        if l.len() != r.len() {
            return Err("different byte counts".into());
        }
        for ((a, x), (b, y)) in l.into_iter().zip(r) {
            match (x, y) {
                (None, None) => {
                    image.insert(a, b);
                }
                (Some(Entry), Some(Entry)) => (),
                (Some(Write { case: i, byte: j }), Some(Write { case: k, byte: h }))
                    if image.get(&(*i, *j)) == Some(&(*k, *h)) => {}
                _ => return Err("read source disagrees with the mapped writer".into()),
            }
        }
    }
    Ok(())
}

fn verify(
    engine: &mut Engine<'_>,
    policy: &Rules<'_>,
    sides: &[Side; 2],
    paths: [&[usize]; 2],
    steps: &[ideals::Step],
    sample: usize,
) -> Result<(Plan, E), String> {
    let mut tests = vec![sides[0].guard(paths[0]), sides[1].guard(paths[1])];
    let mut plan = Plan {
        terminals: paths.map(|p| *p.last().unwrap()),
        sample,
        swaps: Default::default(),
        steps: vec![],
    };
    let mut ordered = paths.map(|p| p.to_vec());
    let mut cursor = [0, 1].map(|s| sides[s].prefix_len(paths[s]));
    if (cursor[0] == 0) != (cursor[1] == 0) {
        return Err("missing initial fields".into());
    }
    for step in steps {
        let lens = step.block.lengths();
        let mut cases = [vec![], vec![]];
        for s in 0..2 {
            if step.positions[s].len() != lens[s] {
                return Err("wrong block length".into());
            }
            let side = &sides[s];
            for (off, &index) in step.positions[s].iter().enumerate() {
                let id = *paths[s].get(index).ok_or("foreign occurrence")?;
                let start = cursor[s] + off;
                let pos = ordered[s][start..]
                    .iter()
                    .position(|&j| j == id)
                    .ok_or("reused occurrence")?
                    + start;
                // Reconstruct adjacent swaps in the current word. Even the
                // second narrow byte must justify every crossing itself.
                for k in (start..pos).rev() {
                    let prev = ordered[s][k];
                    let ok = independence::exchange(engine, side, prev, id, policy.permissions)
                        .ok_or("crossed an observation barrier")?;
                    tests.push(ok);
                    if independence::read(side.events[prev].0)
                        && independence::read(side.events[id].0)
                    {
                        tests.push(not(side.events[prev].1.same_payload(
                            engine,
                            &side.events[id].1,
                            false,
                        )?));
                    }
                    ordered[s].swap(k, k + 1);
                    plan.swaps[s].push([prev, id]);
                }
                cases[s].push(id);
            }
        }
        let [x, y] = [0, 1].map(|s| Path {
            side: &sides[s],
            ids: &ordered[s],
        });
        let [i, j] = cursor;
        let test = match step.block {
            Block::Keep => {
                let ((a, c), (b, d)) = (x.event(i), y.event(j));
                if (a.kind, a.ordinal) != (b.kind, b.ordinal) {
                    return Err("different roles".into());
                }
                c.same_payload(engine, d, false)?
            }
            Block::Packet16 { wide_left }
            | Block::PacketBytes { wide_left, .. }
            | Block::MapBytes { wide_left, .. } => {
                let (w, m, n, k) = if wide_left {
                    (&x, i, &y, j)
                } else {
                    (&y, j, &x, i)
                };
                let width = lens[usize::from(wide_left)] as u8;
                if policy.transfer(w.event(m).0, wide_left, width) != Some(step.block) {
                    return Err("unlicensed transfer or wrong block label".into());
                }
                blocks::transfer(engine, w, m, n, k, width, policy.contract.map.as_ref())
                    .ok_or("invalid split transfer")?
            }
            Block::Counter32 { wide_left } => {
                if policy.permissions.map {
                    return Err("expected separate isolated map transfers".into());
                }
                let (w, m, n, k) = if wide_left {
                    (&x, i, &y, j)
                } else {
                    (&y, j, &x, i)
                };
                let map = policy.contract.map.as_ref().ok_or("missing map contract")?;
                blocks::counter(engine, map, w, m, n, k).ok_or("invalid counter binding")?
            }
        };
        tests.push(test);
        plan.steps.push(Group {
            block: step.block,
            cases,
        });
        cursor = [i + lens[0], j + lens[1]];
    }
    if cursor != paths.map(|p| p.len()) {
        return Err("unconsumed event suffix".into());
    }
    Ok((plan, engine.bind(combine(tests, true))))
}

// One complete input can witness a plan for many different private masks.
// Reuse the last sample only after checking this particular uncovered row.
// A failed reuse must leave the full input domain available for discovery.
fn plan_sample(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    gap: &E,
    saved: Option<&[Input]>,
    samples: &mut Vec<Sample>,
) -> Result<Option<usize>, String> {
    if sides.iter().any(|s| s.private_coverage.is_some())
        && let Some(last) = samples.last()
    {
        engine.select(&last.input)?;
        if engine.sat(gap)? {
            return Ok(Some(samples.len() - 1));
        }
        engine.clear_selection();
    }
    if !engine.residual(gap)? {
        return Ok(None);
    }
    let index = samples.len();
    if index >= ROUND_LIMIT {
        return Err("plan sample limit".into());
    }
    let input = match saved {
        Some(xs) => xs.get(index).ok_or("missing plan sample")?.clone(),
        None => engine.assignment(engine.model().free_input()?)?,
    };
    engine.select(&input)?;
    if !engine.sat(gap)? {
        return Err("inactive plan sample".into());
    }
    samples.push(evidence::Sample::capture(engine, sides, input)?);
    Ok(Some(index))
}

fn search(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    policy: &Rules<'_>,
    saved: Option<&[Input]>,
    proof: &mut Certificate,
    guards: &mut Vec<E>,
) -> Result<Option<String>, String> {
    let mut covered = BTreeMap::<(usize, usize), Vec<E>>::new();
    let mut room = 10_000_000usize;
    for s in 0..2 {
        let t = 1 - s;
        for source in &sides[s].paths {
            let terminal = *source.last().unwrap();
            loop {
                let seen = covered.get(&(s, terminal)).cloned().unwrap_or_default();
                let gap = and(sides[s].guard(source), not(combine(seen, false)));
                let Some(index) = plan_sample(engine, sides, &gap, saved, &mut proof.samples)?
                else {
                    break;
                };
                if proof.plans.len() >= ROUND_LIMIT {
                    return Err("plan coverage limit".into());
                }
                let current = &proof.samples[index];
                let mut found = None;
                let mut last_failure = None;
                let mut against = vec![];
                for peer in current.active(&sides[t], t) {
                    let paths = if s == 0 {
                        [source.as_slice(), peer]
                    } else {
                        [peer, source.as_slice()]
                    };
                    if policy.version != V1
                        && let Some(diff) = mismatch(
                            engine,
                            sides,
                            paths,
                            current,
                            *peer.last().unwrap(),
                            &mut room,
                            policy,
                        )?
                    {
                        against.push(diff);
                        continue;
                    }
                    if evidence::unequal_actions(
                        sides,
                        *paths[0].last().unwrap(),
                        *paths[1].last().unwrap(),
                    ) {
                        continue;
                    }
                    let trial = Trial {
                        sides,
                        paths,
                        sample: current,
                        index,
                    };
                    if let Some(value) = trial.shortcut(engine, policy, &mut room) {
                        found = Some(value);
                        break;
                    }
                    let Some(steps) = ideals::find(sides, paths, current, policy, &mut room)?
                    else {
                        continue;
                    };
                    let (plan, guard) = match verify(engine, policy, sides, paths, &steps, index) {
                        Ok(value) => value,
                        Err(reason) => {
                            last_failure = Some(reason);
                            continue;
                        }
                    };
                    if engine.sat(&guard)? {
                        sources(&plan, sides, current)?;
                        found = Some((plan, guard));
                        break;
                    }
                }
                if !against.is_empty() && against.len() == current.terminals[t].len() {
                    // Recheck both the source and exhaustion of the peer list
                    // under the same complete input, including hash ownership.
                    engine.exclude(not(sides[s].guard(source)), "inactive refutation source")?;
                    let omitted = sides[t]
                        .paths
                        .iter()
                        .filter(|p| !current.terminals[t].contains(p.last().unwrap()))
                        .map(|p| sides[t].guard(p))
                        .collect();
                    engine.exclude(combine(omitted, false), "omitted refutation peer")?;
                    let reason = if against.iter().any(|d| d.map.is_some()) {
                        "byte counts, supply or write order for packet or map accesses exclude every active peer"
                    } else if against.iter().any(|d| d.segment.is_some()) {
                        "packet observations separated by barriers exclude every active peer"
                    } else if policy.version >= V6
                        && against
                            .iter()
                            .any(|d| d.write && d.shortage.is_some() || d.crossing.is_some())
                    {
                        "packet transfer supply or incompatible read/write order excludes every active peer"
                    } else if against
                        .iter()
                        .any(|d| d.shortage.is_some() || d.crossing.is_some())
                    {
                        "packet counts, read supply or incompatible write orders exclude every active peer"
                    } else {
                        "packet byte value, writer rank or count differs against every active peer"
                    };
                    proof.no_plan = Some(NoPlan {
                        sample: index,
                        from_left: s == 0,
                        terminal,
                        against,
                    });
                    return Ok(Some(reason.into()));
                }
                engine.clear_selection();
                let Some((plan, guard)) = found else {
                    return Ok(Some(last_failure.unwrap_or_else(|| {
                        format!("no certified plan for side {s} terminal {terminal}")
                    })));
                };
                for (side, &id) in plan.terminals.iter().enumerate() {
                    covered.entry((side, id)).or_default().push(guard.clone());
                }
                guards.push(guard);
                proof.plans.push(plan);
            }
        }
    }
    Ok(None)
}

pub(super) fn check(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    policy: &Rules<'_>,
    protocol: Protocol<'_>,
) -> Result<(Certificate, Vec<E>), String> {
    let saved = protocol.saved.map(|s| &s["refinement"]);
    let mut proof = Certificate {
        verdict: Verdict::Review,
        reason: None,
        samples: vec![],
        plans: vec![],
        no_plan: None,
        initial: sides.each_ref().map(|s| s.prefixes.clone()),
    };
    let samples = saved.map(|v| inputs(v, "samples")).transpose()?;
    let mut guards = Vec::new();
    let result = search(
        engine,
        sides,
        policy,
        samples.as_deref(),
        &mut proof,
        &mut guards,
    );
    engine.clear_selection();
    match result {
        Ok(None) => proof.verdict = Verdict::Conditional,
        // A genuine failed plan has a checked, enabled sample. Protocol
        // and solver failures cannot be replayed as negative evidence.
        Err(reason) if saved.is_some() => return Err(reason),
        Ok(Some(reason)) | Err(reason) => proof.reason = Some(reason),
    }
    if samples
        .as_ref()
        .is_some_and(|s| s.len() != proof.samples.len())
    {
        return Err("unexpected number of plan samples".into());
    }
    Ok((proof, guards))
}

pub(super) struct Trial<'a> {
    pub sides: &'a [Side; 2],
    pub paths: [&'a [usize]; 2],
    pub sample: &'a evidence::Sample,
    pub index: usize,
}

impl Trial<'_> {
    fn confirm(
        &self,
        engine: &mut Engine<'_>,
        policy: &Rules<'_>,
        steps: &[ideals::Step],
    ) -> Result<Option<(Plan, E)>, String> {
        let Ok((plan, guard)) = verify(engine, policy, self.sides, self.paths, steps, self.index)
        else {
            return Ok(None);
        };
        if !engine.sat(&guard)? || sources(&plan, self.sides, self.sample).is_err() {
            return Ok(None);
        }
        Ok(Some((plan, guard)))
    }

    fn shortcut(
        &self,
        engine: &mut Engine<'_>,
        policy: &Rules<'_>,
        room: &mut usize,
    ) -> Option<(Plan, E)> {
        if policy.version < V3 || !(policy.permissions.packet || policy.permissions.map) {
            return None;
        }
        let proposal = ranked::propose(self.sides, self.paths, self.sample, room, policy)?;
        // A missing proof for this proposal must never exclude an input.
        // The caller can still try the full ideal recurrence.
        self.confirm(engine, policy, &proposal).ok().flatten()
    }

    // A peer skipped by the first bidirectional cover can be needed by a
    // particular tree relation. Recheck it under the same protocol.
    pub(super) fn supplement(
        &self,
        engine: &mut Engine<'_>,
        policy: &Rules<'_>,
        room: &mut usize,
    ) -> Result<Option<(Plan, E)>, String> {
        if let Some(value) = self.shortcut(engine, policy, room) {
            return Ok(Some(value));
        }
        let Some(steps) = ideals::find(self.sides, self.paths, self.sample, policy, room)? else {
            return Ok(None);
        };
        self.confirm(engine, policy, &steps)
    }
}
