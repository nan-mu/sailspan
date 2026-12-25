//! A local diagnostic after both the full cover and its conflict check
//! proved inconclusive. Never use these smaller targets to vote on the
//! original directory or to discover new forced anchors.
use super::*;

#[derive(Debug, Serialize)]
pub struct Local {
    /// Endpoints required by the local problem, in each original directory.
    pub targets: [BTreeSet<Site>; 2],
    /// Original candidate endpoints which lost all support at a helper cut.
    pub deferred: [Vec<Site>; 2],
    pub cuts: Vec<Cut>,
    /// Indices, rounds, samples and support are local to this family.
    /// The original rejected edges remain in the outer relation.
    pub relation: Relation,
    pub shared: Option<Shared>,
}

#[derive(Debug, Serialize)]
pub struct Cut {
    pub edge: Edge,
    pub sample: usize,
    pub from_left: bool,
    pub terminal: usize,
    /// For each visit, the number of earlier requests and lookups.
    pub prior: Vec<[usize; 2]>,
    pub against: Vec<Peer>,
}

#[derive(Debug, Serialize)]
pub struct Peer {
    pub terminal: usize,
    pub prior: Vec<[usize; 2]>,
    /// First visit with a different prefix, payload, or presence.
    pub rank: usize,
}

// Only a freshly reproduced resource bound can replay a failed optional
// diagnostic. With no local report, check() reads no local samples or
// rounds. Never swallow an error while checking a supplied certificate.
pub(super) fn record(
    result: &mut ResultSet,
    saved: Option<&serde_json::Value>,
    attempt: Result<Option<Local>, String>,
) -> Result<(), String> {
    match attempt {
        Ok(report) => result.local = report,
        Err(reason) => {
            if let Some(old) = saved {
                let limit = matches!(
                    reason.as_str(),
                    "joint comparison budget exceeded"
                        | "witness budget exceeded"
                        | "history pair budget exceeded"
                        | "projection budget exceeded"
                        | "projection size budget exceeded"
                );
                if !limit || old.get("local").is_some() || old["local_failure"] != reason {
                    return Err(reason);
                }
            }
            result.local_failure = Some(reason);
        }
    }
    Ok(())
}

// Each original occurrence has a single predecessor chain. Do not
// coalesce different occurrences at the same static site.
fn prefixes(side: &Side, room: &mut usize) -> Result<Vec<[usize; 2]>, String> {
    let mut counts = vec![[0, 0]; side.events.len()];
    let mut seen = vec![false; counts.len()];
    for path in &side.paths {
        spend(room, path.len())?;
        let mut before = [0, 0];
        for &id in path {
            if seen[id] && counts[id] != before {
                return Err("inconsistent request prefix for one occurrence".into());
            }
            seen[id] = true;
            counts[id] = before;
            match side.events[id].0.kind {
                "helper_call" => before[0] += 1,
                "map_lookup" => before[1] += 1,
                _ => (),
            }
        }
    }
    Ok(counts)
}

// All terminal guards must be fixed before reusing a sample. A particular
// model completion cannot rule out an additional peer at the same input.
fn confirm_activity(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    sample: &Sample,
    room: &mut usize,
) -> Result<(), String> {
    engine.select(&sample.input)?;
    let mut bad = vec![];
    for (s, side) in sides.iter().enumerate() {
        spend(room, side.paths.len())?;
        let active = sample.terminals[s].iter().copied().collect::<BTreeSet<_>>();
        for path in &side.paths {
            let g = side.guard(path);
            bad.push(if active.contains(path.last().unwrap()) {
                not(g)
            } else {
                g
            });
        }
    }
    engine.exclude(combine(bad, false), "ambiguous helper-cut sample")?;
    engine.clear_selection();
    Ok(())
}

// Every preceding helper and lookup must have a selected peer, by
// supported() and the target cover. Such links can neither share a
// position nor cross the read. Require both prefix counts and the payload
// on the SAME peer. Failure is scoped to the current support rules.
fn explain(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    prior: &evidence::Prefixes,
    samples: &Samples<'_>,
    gap: evidence::Difference,
    room: &mut usize,
) -> Result<Cut, String> {
    let s = usize::from(!gap.from_left);
    let t = 1 - s;
    let sample = &samples.list[gap.sample];
    let visits = |k: usize, id: usize| -> Result<Vec<usize>, String> {
        let path = sides[k]
            .paths
            .iter()
            .find(|p| p.last() == Some(&id))
            .ok_or("foreign helper-cut terminal")?;
        Ok(evidence::visits(path, &sides[k], gap.edge[k]))
    };
    let source = visits(s, gap.terminal)?;
    let mut against = Vec::new();
    if gap.against.is_empty() || gap.against.len() != sample.terminals[t].len() {
        return Err("incomplete helper-cut peers".into());
    }
    engine.select(&sample.input)?;
    for [terminal, rank] in gap.against {
        let other = visits(t, terminal)?;
        spend(room, 1 + source.len() + other.len())?;
        if let (Some(&i), Some(&j)) = (source.get(rank), other.get(rank))
            && prior[s][i] == prior[t][j]
        {
            let same = sides[s].events[i]
                .1
                .same_payload(engine, &sides[t].events[j].1, false)?;
            engine.exclude(same, "unconfirmed read payload at a helper cut")?;
        }
        against.push(Peer {
            terminal,
            rank,
            prior: other.iter().map(|&i| prior[t][i]).collect(),
        });
    }
    engine.clear_selection();
    Ok(Cut {
        edge: gap.edge,
        sample: gap.sample,
        from_left: gap.from_left,
        terminal: gap.terminal,
        prior: source.iter().map(|&i| prior[s][i]).collect(),
        against,
    })
}

fn endpoints(edges: &[Edge]) -> [BTreeSet<Site>; 2] {
    [0, 1].map(|s| edges.iter().map(|e| e[s]).collect())
}

pub(super) fn check(
    engine: &mut Engine<'_>,
    sides: &[Side; 2],
    policy: &Policy<'_>,
    base: &Relation,
    trace: &trace::Certificate,
    guards: Vec<E>,
    protocol: Protocol<'_>,
) -> Result<Option<Local>, String> {
    if !sides
        .iter()
        .flat_map(|s| &s.events)
        .any(|(k, _)| matches!(k.kind, "helper_call" | "map_lookup"))
    {
        return Ok(None);
    }
    let saved = protocol.saved.map(|r| &r["local"]).filter(|v| !v.is_null());
    let fixed = saved
        .map(|v| inputs(&v["relation"], "samples"))
        .transpose()?;
    let mut samples = Samples {
        list: vec![],
        saved: fixed.as_deref(),
    };
    let mut room = 5_000_000;
    let before = &base.candidates;
    let reads: Vec<_> = before
        .iter()
        .copied()
        .filter(|p| independence::read(p[0]))
        .collect();
    if reads.is_empty() {
        return Ok(None);
    }
    let prior = [
        prefixes(&sides[0], &mut room)?,
        prefixes(&sides[1], &mut room)?,
    ];
    let words = [
        evidence::words(engine, &sides[0], &mut room)?,
        evidence::words(engine, &sides[1], &mut room)?,
    ];
    let mut cuts = vec![];
    let mut unsupported = base.unsupported.iter().copied().collect::<BTreeSet<_>>();
    for e in reads {
        let gap = evidence::gap(engine, sides, &words, e, &mut room, Some(&prior))?;
        if !engine.residual(&gap)? {
            continue;
        }
        spend(&mut room, samples.list.len())?;
        let explain_at =
            |i, sample: &Sample| evidence::difference(sides, e, i, sample, Some(&prior));
        let reason = if let Some(reason) = samples
            .list
            .iter()
            .enumerate()
            .find_map(|(i, s)| explain_at(i, s))
        {
            reason
        } else {
            let i = samples.capture(engine, sides, &gap)?;
            confirm_activity(engine, sides, &samples.list[i], &mut room)?;
            explain_at(i, &samples.list[i]).ok_or("unconfirmed helper-cut gap")?
        };
        cuts.push(explain(engine, sides, &prior, &samples, reason, &mut room)?);
        unsupported.insert(e);
    }
    if fixed
        .as_ref()
        .is_some_and(|xs| xs.len() != samples.list.len())
    {
        return Err("extra helper-cut samples".into());
    }
    if cuts.is_empty() {
        return Ok(None);
    }
    let mut edges: Vec<_> = before
        .iter()
        .copied()
        .filter(|e| !unsupported.contains(e))
        .collect();
    unsupported.extend(order::unsupported(engine, sides, &edges, &mut room)?);
    edges.retain(|e| !unsupported.contains(e));
    let targets = endpoints(&edges);
    let original = endpoints(before);
    let deferred = [0, 1].map(|s| {
        original[s]
            .difference(&targets[s])
            .copied()
            .collect::<Vec<_>>()
    });
    if edges.is_empty() || deferred.iter().all(Vec::is_empty) {
        return Ok(None);
    }
    let projections = saved
        .map(|v| inputs(&v["relation"], "rounds"))
        .transpose()?;
    let pool = Candidates {
        before: before.clone(),
        edges,
        rejected: vec![],
        order_tests: vec![],
        unsupported: unsupported.into_iter().collect(),
        samples: samples.list,
    };
    let (relation, tree) = family(
        engine,
        sides,
        policy.exclusive_packet,
        pool,
        projections.as_deref(),
        room,
    )?;
    let shared = if trace.verdict == Verdict::Conditional && relation.example.is_some() {
        Some(shared::check(
            engine,
            sides,
            policy,
            &relation,
            tree,
            trace.plans.iter().zip(guards),
            Protocol { saved, ..protocol },
        )?)
    } else {
        None
    };
    Ok(Some(Local {
        targets,
        deferred,
        cuts,
        relation,
        shared,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, to_value};

    #[test]
    fn only_an_independently_reproduced_local_limit_can_replay() {
        let exhausted = || spend(&mut 0, 1).map(|_| None);
        let mut original = ResultSet::empty();
        record(&mut original, None, exhausted()).unwrap();
        let mut saved = to_value(original).unwrap();
        let mut checked = ResultSet::empty();
        record(&mut checked, Some(&saved), exhausted()).unwrap();
        assert_eq!(to_value(checked).unwrap(), saved);

        let mut attempt = ResultSet::empty();
        saved["local_failure"] = json!("solver returned unknown");
        assert!(
            record(
                &mut attempt,
                Some(&saved),
                Err("solver returned unknown".into())
            )
            .is_err()
        );
        assert!(record(&mut attempt, Some(&saved), exhausted()).is_err());
        saved["local_failure"] = json!("joint comparison budget exceeded");
        saved["local"] = json!({});
        assert!(record(&mut attempt, Some(&saved), exhausted()).is_err());
        assert!(attempt.local_failure.is_none());
    }
}
