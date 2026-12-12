//! The path-oriented API is a view of the same execution as the forest.
//! Render each completed branch in its own solver scope, including its
//! concrete helper arguments. Never borrow a different branch's key.
use std::collections::BTreeMap;

use isla_lib::{
    ir::Name,
    smt::{self, Solver},
};

use super::{
    Binding, BoundAccess, GlobalRelation, Image, Limits, MachineState, RelationCache, SourceGraph,
    State, from_entry,
};
use crate::{
    equivalence::{CapturedExecution, CompletedPath, Obligation, Path},
    relation::{self, Inputs},
    whole_model::{helper, local::PacketRegisters},
};

#[allow(clippy::too_many_arguments)]
pub(in crate::whole_model) fn capture_linked<'a>(
    shared: &State<'a>,
    image: &Image,
    binding: &Binding,
    limits: &Limits,
    inputs: &Inputs,
    pins: Option<&BTreeMap<String, u64>>,
    isa: u64,
    pc: Name,
    state: MachineState<'a>,
    capture_packet: bool,
) -> Result<(CapturedExecution, Vec<Vec<BoundAccess>>), String> {
    let graph = SourceGraph::build(image);
    let forest = from_entry(
        Some(&mut RelationCache::new(&state.frame)),
        &graph,
        image,
        binding,
        limits,
        pins,
        shared,
        inputs,
        isa,
        pc,
        state,
    )?;
    let packet = capture_packet
        .then(|| PacketRegisters::new(shared, limits, inputs, pins))
        .transpose()?;
    render(shared, inputs, packet.as_ref(), &forest)
}

fn render(
    shared: &State<'_>,
    inputs: &Inputs,
    packet: Option<&PacketRegisters>,
    forest: &super::Forest,
) -> Result<(CapturedExecution, Vec<Vec<BoundAccess>>), String> {
    let mut result = CapturedExecution::default();
    result.execution.composition = forest.composition.clone();
    let mut accesses = Vec::new();
    let capture = |global: &GlobalRelation| {
        let ctx = smt::Context::new(smt::Config::new());
        let solver = Solver::from_checkpoint(&ctx, global.checkpoint().clone());
        relation::capture(shared, &solver, inputs, &BTreeMap::new())
    };
    for pending in &forest.pending {
        result.execution.obligations.push(Obligation {
            pc: Some(pending.location),
            detail: pending.detail.clone(),
            relation: Some(capture(&pending.condition.global)?),
        });
    }
    for leaf in forest.instances.iter().filter(|node| node.terminated) {
        let mut path = vec![leaf];
        while let Some(incoming) = path.last().and_then(|node| node.predecessor.as_ref()) {
            path.push(&forest.instances[incoming.predecessor]);
        }
        let global = &leaf.output.global;
        let mut observations = Vec::new();
        let mut helper_calls = Vec::new();
        let mut operations = Vec::new();
        let mut regions = Vec::new();
        for node in path.into_iter().rev() {
            regions.push(node.source);
            operations.extend(node.accesses.iter().cloned());
            for occurrence in &node.observations {
                let mut event = occurrence.event.render()?;
                if let Some(site) = &occurrence.helper {
                    helper_calls.push(helper::render(site, event.pc)?);
                    if let Some(access) = node.accesses.iter().find(|op| {
                        op.instruction == occurrence.pc
                            && op.rule.direction == super::ebpf::Direction::LookupKey
                    }) {
                        let map = occurrence
                            .relation
                            .global
                            .state
                            .get("xdp_map_id")
                            .ok_or("missing helper map")?;
                        let key = access.key.as_ref().ok_or("successful lookup lacks key")?;
                        event
                            .fields
                            .insert("map_id".into(), relation::value_expr(map)?);
                        event
                            .fields
                            .insert("key".into(), relation::value_expr(key)?);
                    }
                }
                observations.push(event);
            }
        }
        if let Some(fault) = &leaf.fault {
            observations.push(fault.render()?);
        }
        let packet_exit = packet
            .map(|packet| {
                packet.capture_with(|register| {
                    let key = isla_lib::zencode::decode(shared.symtab.to_str(register));
                    global.state.get(key.as_str()).map(|value| value.as_ref())
                })
            })
            .transpose()?;
        result.execution.paths.push(Path {
            relation: capture(global)?,
            observations,
            helper_calls,
        });
        result.completed.push(CompletedPath {
            regions,
            packet_exit,
        });
        accesses.push(operations);
    }
    Ok((result, accesses))
}

#[cfg(test)]
#[path = "export_tests.rs"]
mod tests;
