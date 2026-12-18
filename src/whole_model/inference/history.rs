//! Re-establish control identity from saved edges. A source can lead to a
//! chain of jumps before the next source, or directly to another source.
//! Both cases and materialized results must describe the same full path.
use super::{Address, Arm, Inference, MigrationStep, SourceGraph};
use crate::whole_model::{control::history::Histories, observation::covers};
use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Position {
    word: usize,
    pc: Address,
    // Last source visited before pc, skipping any number of migrations.
    parent: Option<(usize, Address)>,
}

struct Paths<'a> {
    graph: &'a SourceGraph,
    histories: Histories,
    // Shared prefixes are visited once. Independently allocated copies
    // still reconstruct the same word when the directions agree.
    memo: HashMap<*const MigrationStep, Position>,
}

impl Paths<'_> {
    fn step(&mut self, mut at: Position, step: &MigrationStep) -> Result<Position, String> {
        let edge = step.edge;
        let target = edge
            .target
            .ok_or("completed migration has no destination")?;
        let source = self
            .graph
            .owners
            .get(&at.pc)
            .map(|(owner, _)| &self.graph.sources[owner]);
        if source.is_some() {
            at.parent = Some((at.word, at.pc));
        }
        if edge.arm == Arm::Sequential {
            if !source.is_some_and(|s| s.exits.contains(&edge))
                || step.factor.is_some()
                || step.relation.is_some()
                || !self.graph.owners.contains_key(&target)
            {
                return Err(format!("invalid source connector at {:#x}", at.pc));
            }
        } else {
            // A straight source's boundary to its first jump is implicit.
            // Later jumps (including those at entry) must be contiguous.
            let follows = match source {
                Some(s) => s.exits.iter().any(|e| e.target == Some(edge.source)),
                None => edge.source == at.pc,
            };
            if !follows {
                return Err(format!("migration does not follow {:#x}", at.pc));
            }
            let migration = self
                .graph
                .migrations
                .get(&edge.source)
                .ok_or("unknown migration source")?;
            let taken = match edge.arm {
                Arm::Taken => Some(true),
                Arm::Fallthrough => Some(false),
                Arm::Jump => None,
                _ => return Err(format!("not a resolved branch at {:#x}", edge.source)),
            };
            let valid = match (step.factor, step.relation.as_ref()) {
                (Some(factor), Some(relation)) => {
                    let exit = relation
                        .cases
                        .get(&factor.case)
                        .and_then(|case| case.exits.get(factor.exit))
                        .ok_or("unknown native jump alternative")?;
                    factor.pc == edge.source
                        && exit.fault.is_none()
                        && exit.disposition == Some(0)
                        && exit.taken == taken
                        && exit.target.map_or_else(
                            || {
                                step.output
                                    .global
                                    .state
                                    .get("xdp_pc")
                                    .and_then(|v| crate::whole_model::as_u64(v))
                                    == Some(target)
                            },
                            |t| Some(t) == edge.target,
                        )
                }
                (None, None) => {
                    // A specialized template was unavailable. Check the
                    // direction and PC saved by the native instruction.
                    let state = &step.output.global.state;
                    state
                        .get("xdp_pc")
                        .and_then(|v| crate::whole_model::as_u64(v))
                        == Some(target)
                        && step.output.global.direction() == Some(taken.unwrap_or(true))
                }
                _ => false,
            };
            if !valid || !migration.edges.contains(&edge) {
                return Err(format!(
                    "inconsistent native direction at {:#x}",
                    edge.source
                ));
            }
        }
        at.word = self.histories.words.extend(at.word, edge);
        at.pc = target;
        Ok(at)
    }

    fn trace(&mut self, tail: Option<&Arc<MigrationStep>>) -> Result<Position, String> {
        let mut at = Position {
            word: 0,
            pc: self.graph.entry,
            parent: None,
        };
        let mut path = Vec::new();
        let mut cursor = tail;
        while let Some(step) = cursor {
            if let Some(&prior) = self.memo.get(&Arc::as_ptr(step)) {
                at = prior;
                break;
            }
            path.push(step);
            cursor = step.previous.as_ref();
        }
        for step in path.into_iter().rev() {
            at = self.step(at, step)?;
            self.memo.insert(Arc::as_ptr(step), at);
        }
        Ok(at)
    }
}

impl Inference {
    pub(crate) fn validate_histories(&self) -> Result<(), String> {
        let forest = &self.forest;
        // Compare the submitted index with the confirmed references
        // themselves. Pending sites and static candidates are not witnesses.
        let mut issued = BTreeSet::new();
        for (id, node) in forest.instances.iter().enumerate() {
            for (slot, o) in node.observations.iter().enumerate() {
                if o.reference.instance == id
                    && (o.reference.event != slot || !issued.insert(o.reference))
                {
                    return Err("inconsistent canonical occurrence slot".into());
                }
            }
        }
        for r in self.trees.values().flat_map(|t| t.references()) {
            if !issued.remove(&r) {
                return Err("unissued or duplicate occurrence in tree".into());
            }
        }
        if let Some(id) = issued.first() {
            return Err(format!("tree index omits confirmed occurrence {id:?}"));
        }
        let mut paths = Paths {
            graph: &self.graph,
            histories: Histories::default(),
            memo: HashMap::new(),
        };
        let mut roots = BTreeSet::new();
        let mut results = vec![false; forest.instances.len()];
        let mut instances = vec![BTreeSet::new(); forest.instances.len()];
        let mut children = vec![BTreeSet::new(); forest.arrivals.len()];
        let mut origins = Vec::with_capacity(forest.arrivals.len());
        let mut open_sources = forest
            .pending
            .iter()
            .filter(|p| p.instance.is_none())
            .filter_map(|p| p.arrival)
            .fold(HashMap::new(), |mut counts, id| {
                *counts.entry(id).or_insert(0usize) += 1;
                counts
            });
        for (arrival, node) in forest.arrivals.iter().enumerate() {
            if !self.graph.owners.contains_key(&node.source) || node.cases.is_empty() {
                return Err(format!("missing source or cases at arrival {arrival}"));
            }
            if let Some(parent) = node.predecessor {
                children
                    .get_mut(parent)
                    .ok_or("missing parent arrival")?
                    .insert(arrival);
            } else {
                roots.insert(arrival);
            }
            for (case_id, case) in node.cases.iter().enumerate() {
                let position = paths.trace(case.migrations.as_ref())?;
                if position.pc != node.source {
                    return Err(format!("wrong destination at arrival {arrival}"));
                }
                paths
                    .histories
                    .record(position.word, position.pc, arrival)?;
                if case_id == 0 {
                    origins.push(position.parent);
                }
                let parent = case
                    .predecessor
                    .map(|id| {
                        forest
                            .instances
                            .get(id)
                            .ok_or("unknown result before arrival")
                    })
                    .transpose()?;
                if parent.map(|p| p.arrival) != node.predecessor
                    || parent.is_some_and(|p| p.terminated)
                {
                    return Err(format!(
                        "invalid predecessor at arrival {arrival} case {case_id}"
                    ));
                }
                if case.results.is_empty() {
                    let remaining = open_sources.entry(arrival).or_default();
                    *remaining = remaining.checked_sub(1).ok_or_else(|| {
                        format!("missing result or open prefix at arrival {arrival} case {case_id}")
                    })?;
                }
                for &id in &case.results {
                    let result = forest.instances.get(id).ok_or("missing arrival result")?;
                    if std::mem::replace(&mut results[id], true)
                        || (result.arrival, result.arrival_case, result.source)
                            != (arrival, case_id, node.source)
                        || paths.trace(result.migrations.as_ref())? != position
                        || result.predecessor.as_ref().map(|e| e.predecessor) != case.predecessor
                    {
                        return Err(format!("inconsistent arrival or path for result {id}"));
                    }
                    if let Some(incoming) = &result.predecessor {
                        if result.migrations.as_ref().map(|m| m.edge) != Some(incoming.edge) {
                            return Err(format!("wrong incoming direction for result {id}"));
                        }
                        instances[incoming.predecessor].insert(id);
                    }
                }
            }
        }
        if roots != forest.first_arrivals
            || results.contains(&false)
            || open_sources.values().any(|n| *n != 0)
        {
            return Err("incomplete entry or result membership".into());
        }
        for (id, node) in forest.arrivals.iter().enumerate() {
            let parent = node
                .predecessor
                .map(|p| paths.histories.at(p).ok_or("unrecorded parent history"))
                .transpose()?;
            if parent != origins[id] || node.successors != children[id] {
                return Err(format!(
                    "inconsistent path or successor set at arrival {id}"
                ));
            }
        }
        for (id, result) in forest.instances.iter().enumerate() {
            if !covers(&result.successors, &instances[id]) {
                return Err(format!("inconsistent successor set at result {id}"));
            }
        }
        Ok(())
    }
}
