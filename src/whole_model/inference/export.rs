//! The path-oriented API is a view of the same execution as the forest.
//! Render each completed branch in its own solver scope, including its
//! concrete helper arguments. Never borrow a different branch's key.
use std::collections::BTreeMap;

use isla_lib::{
    ir::Name,
    smt::{self, Solver},
};

use super::{
    Binding, BoundAccess, GlobalRelation, Image, Limits, MachineState, State, pipeline::from_entry,
};
use crate::{
    equivalence::{CapturedExecution, CompletedPath, Obligation, Path},
    relation::{self, Inputs},
    whole_model::local::PacketRegisters,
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
    let forest = from_entry(
        image,
        binding,
        limits,
        pins,
        shared,
        inputs,
        isa,
        pc,
        state,
        |execution| Ok(execution.compile()?.build_graph().infer()?.forest),
    )?;
    let packet = capture_packet
        .then(|| PacketRegisters::new(shared, limits, inputs, pins))
        .transpose()?;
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
        let mut operations = Vec::new();
        let mut regions = Vec::new();
        for node in path.into_iter().rev() {
            regions.push(node.source);
            operations.extend(node.accesses.iter().cloned());
            for occurrence in &node.observations {
                let mut event = occurrence.event.render()?;
                if occurrence.event.kind == "helper_call"
                    && let Some(arguments) = node
                        .observations
                        .iter()
                        .filter(|o| o.pc == occurrence.pc)
                        .find_map(|o| o.helper_key.as_deref())
                {
                    let (map, key) = arguments.logical_arguments();
                    event
                        .fields
                        .insert("map_id".into(), relation::value_expr(map)?);
                    event
                        .fields
                        .insert("key".into(), relation::value_expr(key)?);
                }
                observations.push(event);
            }
        }
        if let Some(fault) = &leaf.fault {
            observations.push(fault.render()?);
        }
        let packet_exit = packet
            .as_ref()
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
        });
        result.completed.push(CompletedPath {
            regions,
            packet_exit,
        });
        accesses.push(operations);
    }
    Ok((result, accesses))
}
