//! Opt-in preservation check for a fixed set of roles on one side. A caller
//! must supply sound over-approximations for every reachable pending prefix
//! and include every role, candidate and order anchor used by its local test.
//! This never issues a tree vote or establishes a complete denominator.
use super::*;
use crate::whole_model::tree_verification::{StopPoint, solver::Scope};
use std::ops::RangeInclusive;

#[derive(Clone, Debug)]
pub enum Resource {
    Packet,
    Context,
    Map { map_id: u64, key: u32 },
}

#[derive(Clone, Debug)]
pub struct Write {
    pub resource: Resource,
    pub bytes: RangeInclusive<u64>,
}

#[derive(Clone, Debug, Default)]
pub struct Summary {
    pub may_visit: BTreeSet<Site>,
    /// Include indirect effects and every possible alias of a write.
    pub may_write: Vec<Write>,
    /// Every completion preserves the prefix and its required order.
    pub preserves_order: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Invariant,
    Review(String),
}

impl Write {
    fn kind(&self) -> &'static str {
        match self.resource {
            Resource::Packet => "packet_write",
            Resource::Context => "context_write",
            Resource::Map { .. } => "map_write",
        }
    }

    fn intersects(&self, case: &CaseProof) -> E {
        // The exclusive upper bound needs 65 bits at the last address.
        let offset = &case.fields["offset"];
        let end = E::Bvadd(
            E::ZeroExtend(1, offset.clone().into()).into(),
            E::ZeroExtend(57, case.fields["width"].clone().into()).into(),
        );
        let overlap = and(
            E::Bvule(offset.clone().into(), bits64(*self.bytes.end(), 64).into()),
            E::Bvult(
                E::ZeroExtend(1, bits64(*self.bytes.start(), 64).into()).into(),
                end.into(),
            ),
        );
        if let Resource::Map { map_id, key } = self.resource {
            and(
                overlap,
                and(
                    eq(case.fields["map_id"].clone(), bits64(map_id, 64)),
                    eq(case.fields["key"].clone(), bits64(key.into(), 32)),
                ),
            )
        } else {
            overlap
        }
    }
}

/// Check all legal inputs and private choices at each stop, independently
/// of the concrete samples in a blocked report. Summaries use native pending
/// reference numbers. Missing summaries and reachable faults block the test.
pub fn check(
    index: &impl ObservationIndex,
    contract: &InputContract,
    protected: &BTreeSet<Site>,
    summaries: &BTreeMap<usize, Summary>,
) -> Verdict {
    match prove(index, contract, protected, summaries) {
        Ok(()) => Verdict::Invariant,
        Err(reason) => Verdict::Review(reason),
    }
}

fn prove<I: ObservationIndex>(
    index: &I,
    contract: &InputContract,
    protected: &BTreeSet<Site>,
    summaries: &BTreeMap<usize, Summary>,
) -> Result<(), String> {
    index.validate()?;
    let sites = index.trees().map(|(site, _)| site).collect();
    if protected.is_empty() || !protected.is_subset(&sites) {
        return Err("missing protected role".into());
    }
    let ctx = context();
    let mut engine = Engine::new(&ctx, contract)?;
    let root = index.entry().ok_or("missing entry")?;
    let mut scope = Scope::new(root);
    let entry = scope.import(&mut engine, root)?;
    engine.exclude(not(entry.guard), "incomplete entry")?;
    let mut ids = BTreeMap::new();
    for (id, r) in index.references().enumerate() {
        if ids.insert(r, id).is_some() {
            return Err("duplicate native reference".into());
        }
    }
    let mut checked = BTreeMap::new();
    let mut room = 1_000_000;
    for (i, (stop, _)) in index.stops().enumerate() {
        let guard = scope.import(&mut engine, stop)?.guard;
        if !engine.sat(&guard)? {
            continue;
        }
        let trace = index.stop_trace(i)?.ok_or("missing stop provenance")?;
        let StopPoint::Pending { reference, .. } = trace.point else {
            return Err("reachable model fault".into());
        };
        if checked.insert(reference, guard.clone()).is_some() {
            return Err("duplicate pending reference".into());
        }
        let summary = summaries.get(&reference).ok_or("missing suffix summary")?;
        if !summary.preserves_order || !protected.is_disjoint(&summary.may_visit) {
            return Err("possible order change or protected visit".into());
        }
        if summary.may_write.iter().any(|w| w.bytes.is_empty())
            || summary.may_visit.iter().any(|s| {
                s.kind.ends_with("_write") && !summary.may_write.iter().any(|w| w.kind() == s.kind)
            })
        {
            return Err("unbounded suffix write".into());
        }
        let mut previous = None;
        for r in trace.history.ok_or("unknown prefix history")? {
            spend(&mut room, 1)?;
            let id = *ids.get(&r).ok_or("foreign prefix event")?;
            let event = index.occurrence(r).ok_or("missing prefix event")?;
            let site = I::site(event);
            if index.previous(r)? != previous || site.kind == "finish" {
                return Err("invalid prefix history".into());
            }
            previous = Some(r);
            let active = if protected.contains(&site) {
                let kind = match site.kind {
                    "packet_read" | "packet_write" => "packet_write",
                    "context_read" | "context_write" => "context_write",
                    "map_read" | "map_write" => "map_write",
                    _ => return Err("unsupported protected resource".into()),
                };
                let case = CaseProof::import(&mut engine, &mut scope, id, index, event)?;
                spend(&mut room, summary.may_write.len())?;
                for write in summary.may_write.iter().filter(|w| w.kind() == kind) {
                    engine.exclude(
                        and(guard.clone(), write.intersects(&case)),
                        "possible write to protected bytes",
                    )?;
                }
                case.guard
            } else {
                scope.import(&mut engine, I::prefix(event))?.guard
            };
            engine.exclude(and(guard.clone(), not(active)), "inactive prefix event")?;
        }
    }
    // A structural frontier can be wider than the reachable stop list.
    // Its guard must be covered by the checked stop with this very ID.
    let mut pending = index
        .unclassified()
        .iter()
        .copied()
        .collect::<BTreeSet<_>>();
    for (_, tree) in index.trees() {
        pending.extend(index.pending(tree));
    }
    for id in pending {
        let prefix = index.pending_scope(id).ok_or("missing pending scope")?;
        let guard = scope.import(&mut engine, prefix)?.guard;
        let seen = checked.remove(&id).unwrap_or(E::Bool(false));
        engine.exclude(and(guard, not(seen)), "uncovered pending reference")?;
    }
    Ok(())
}
