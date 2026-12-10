//! Source graph, feasible instance forest and observation history for linked eBPF.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque},
    sync::Arc,
};

use isla_lib::{executor::TaskState, smt::SmtResult};
use serde::Serialize;

use super::{
    Evaluator, Frame, LocalInput, LocalObservation, LocalOutput, MachineState, Transfer,
    fresh_domains,
};
use crate::{
    model::comparison_taken_in,
    whole_model::{
        Binding, InitialMode, Limits, MAX_PACKET_LENGTH, NativeObservation, State, Value, bv,
        checked_image,
        ebpf::{self, BoundAccess},
        image::Image,
        inputs, name, panic_detail, reg, with_initial,
    },
};

#[path = "inference/graph.rs"]
mod graph;
#[path = "inference/relations.rs"]
mod relations;
#[cfg(test)]
#[path = "inference/tests.rs"]
mod tests;
pub use graph::{
    Address, Arm, BaseTask, Candidate, Edge, Migration, SailInstruction, SailInterface, Source,
    SourceGraph,
};
pub(super) use relations::Entities;
use relations::{Definitions, suffix};
pub use relations::{Expression, GlobalRelation, GlobalSymbol, InputRelation, OutputRelation};

pub type InstanceId = usize;

pub struct Inference {
    pub graph: SourceGraph,
    pub forest: Forest,
}

#[derive(Default)]
pub struct Forest {
    pub instances: Vec<Instance>,
    pub pending: Vec<Pending>,
    pub machine_steps: usize,
}

pub struct Instance {
    pub source: Address,
    pub input: Arc<InputRelation>,
    pub output: OutputRelation,
    pub predecessor: Option<Incoming>,
    pub accesses: Vec<BoundAccess>,
    pub observations: Vec<Arc<Occurrence>>,
    pub successors: Vec<InstanceId>,
    pub terminated: bool,
}

pub struct Incoming {
    pub predecessor: InstanceId,
    pub edge: Edge,
    pub input: Arc<InputRelation>,
    pub output: Arc<OutputRelation>,
}

pub struct Pending {
    pub instance: Option<InstanceId>,
    pub location: u64,
    pub edge: Option<Edge>,
    pub detail: String,
    pub condition: OutputRelation,
}

/// The event and the relation at the end of the Sail step that emitted it.
pub struct Occurrence {
    pub reference: ObservationRef,
    pub event: NativeObservation,
    pub relation: OutputRelation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct ObservationRef {
    pub instance: InstanceId,
    pub event: usize,
}

/// An acyclic reference view into the existing forest. Every event is at
/// its original instance and index, including occurrences before a leaf.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct ObservationTree {
    pub instances: BTreeSet<InstanceId>,
    pub leaves: Vec<ObservationRef>,
}

impl Forest {
    pub fn observation(&self, reference: ObservationRef) -> Option<&NativeObservation> {
        Some(&self.occurrence(reference)?.event)
    }

    pub fn occurrence(&self, reference: ObservationRef) -> Option<&Occurrence> {
        self.instances
            .get(reference.instance)?
            .observations
            .get(reference.event)
            .map(Arc::as_ref)
    }

    pub fn query(&self, kind: &str) -> ObservationTree {
        self.query_where(|_, occurrence| occurrence.event.kind == kind)
    }

    pub fn query_where(
        &self,
        mut select: impl FnMut(&Instance, &Occurrence) -> bool,
    ) -> ObservationTree {
        let mut tree = ObservationTree {
            instances: BTreeSet::new(),
            leaves: Vec::new(),
        };
        let mut selected = BTreeSet::new();
        for instance in &self.instances {
            for native in &instance.observations {
                if selected.contains(&native.reference) || !select(instance, native) {
                    continue;
                }
                selected.insert(native.reference);
                let mut current = Some(native.reference.instance);
                while let Some(id) = current {
                    if !tree.instances.insert(id) {
                        break;
                    }
                    current = self.instances[id]
                        .predecessor
                        .as_ref()
                        .map(|inlet| inlet.predecessor);
                }
            }
        }
        tree.leaves.extend(selected);
        tree
    }

    pub fn history(&self, leaf: ObservationRef) -> Option<Vec<ObservationRef>> {
        let leaf = self.occurrence(leaf)?.reference;
        let mut history = Vec::new();
        let mut current = Some(leaf.instance);
        while let Some(id) = current {
            let node = &self.instances[id];
            let count = if id == leaf.instance {
                leaf.event + 1
            } else {
                node.observations.len()
            };
            history.extend(node.observations[..count].iter().rev().map(|o| o.reference));
            current = node.predecessor.as_ref().map(|inlet| inlet.predecessor);
        }
        history.reverse();
        Some(history)
    }
}

/// Build the length-independent graph from linked words and the XDP entry.
pub fn source_graph(machine: &[u8]) -> Result<SourceGraph, String> {
    let (_, _, image) = load(machine, &Limits::default())?;
    Ok(SourceGraph::build(&image))
}

/// Analyze a linked eBPF object with the same typed Sail ABI as execute_xdp.
pub fn analyze_xdp(
    machine: &[u8],
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
) -> Result<Inference, String> {
    std::panic::catch_unwind(|| {
        let (binding, limits, image) = load(machine, limits)?;
        let graph = SourceGraph::build(&image);
        let logical_inputs = inputs(&limits);
        let (forest, _) = with_initial(
            ebpf::IR,
            &image,
            &binding,
            &limits,
            pins,
            InitialMode::VectorBranches,
            |shared, original, isa, pc, mut state| {
                let original = logical_inputs
                    .iter()
                    .map(|input| {
                        let value = pins
                            .and_then(|pins| pins.get(&input.name))
                            .map(|&value| bv(value, input.width))
                            .unwrap_or_else(|| Value::Symbolic(original[&input.name]));
                        (input.name.clone(), value)
                    })
                    .collect();
                state.provenance = Some(ebpf::Registers::entry(
                    &image,
                    &binding,
                    limits.map.as_ref(),
                ));
                let entities = Entities::new(shared, graph.interface)?;
                let evaluator = Evaluator {
                    shared,
                    image: &image,
                    isa,
                    pc,
                    events: [name(shared, "xdp_event")?, name(shared, "xdp_event2")?],
                    packet: None,
                    inference_interface: Some(&entities),
                    task: TaskState::new().with_zero_announce_exit(false),
                    remaining_expansions: limits.max_paths,
                };
                evaluate(&graph, &entities, evaluator, state, original, &limits)
            },
        )?;
        Ok(Inference { graph, forest })
    })
    .map_err(panic_detail)?
}

fn load(machine: &[u8], limits: &Limits) -> Result<(Binding, Limits, Image), String> {
    if limits.map.is_some() {
        return Err("the XDP analysis derives the map contract from the ELF".into());
    }
    if limits.packet_capacity > MAX_PACKET_LENGTH {
        return Err(format!(
            "model packet capacity is at most {MAX_PACKET_LENGTH} bytes"
        ));
    }
    let (binding, map) = ebpf::xdp_binding(machine)?;
    let mut limits = limits.clone();
    limits.map = map;
    let image = checked_image(machine, &binding, &limits, None)?;
    Ok((binding, limits, image))
}

struct Arrival<'a> {
    source: Address,
    state: MachineState<'a>,
    remaining: usize,
    global: Arc<GlobalRelation>,
    incoming: Option<Incoming>,
}

struct Evaluated<'a> {
    transfer: Transfer<'a>,
    relation: OutputRelation,
    observations: Vec<Arc<Occurrence>>,
    accesses: Vec<BoundAccess>,
    remaining: usize,
    location: u64,
}

#[derive(Default)]
struct LocalBindings {
    definitions: Definitions,
    observations: HashMap<*const LocalObservation, (Arc<LocalObservation>, Arc<Occurrence>)>,
}

fn bind_exit<'a>(
    scope: &mut usize,
    bindings: &mut LocalBindings,
    id: InstanceId,
    entities: &Entities,
    input: &InputRelation,
    exit: LocalOutput<'a>,
    remaining: usize,
) -> Result<Evaluated<'a>, String> {
    *scope += 1;
    let (state_values, checkpoint, provenance) = match &exit.transfer {
        Transfer::Continue { state, .. } => (
            entities.snapshot(&state.frame),
            state.checkpoint(),
            state.provenance.as_ref(),
        ),
        Transfer::Terminate {
            frame,
            checkpoint,
            provenance,
            ..
        } => (entities.snapshot(frame), checkpoint, provenance.as_ref()),
        Transfer::Unresolved {
            checkpoint, prefix, ..
        } => (
            prefix
                .as_ref()
                .map_or_else(BTreeMap::new, |prefix| prefix.entities.clone()),
            checkpoint,
            prefix
                .as_ref()
                .and_then(|prefix| prefix.provenance.as_ref()),
        ),
    };
    let mut observations = Vec::new();
    let relation = (|| {
        for local in exit.native_observations {
            let key = Arc::as_ptr(&local);
            if let Some((_, occurrence)) = bindings.observations.get(&key) {
                observations.push(Arc::clone(occurrence));
                continue;
            }
            let relation = OutputRelation::compose(
                *scope,
                &mut bindings.definitions,
                input,
                &local.snapshot.checkpoint,
                local
                    .snapshot
                    .state
                    .entities
                    .iter()
                    .map(|(&key, value)| (key, Arc::clone(value))),
                local.snapshot.state.provenance.as_ref(),
                [&local.event],
                &[],
            )?;
            let occurrence = Arc::new(Occurrence {
                reference: ObservationRef {
                    instance: id,
                    event: observations.len(),
                },
                event: local.event.clone(),
                relation,
            });
            bindings
                .observations
                .insert(key, (local, Arc::clone(&occurrence)));
            observations.push(occurrence);
        }
        OutputRelation::compose(
            *scope,
            &mut bindings.definitions,
            input,
            checkpoint,
            state_values,
            provenance,
            observations.iter().map(|occurrence| &occurrence.event),
            &exit.accesses,
        )
    })();
    let (transfer, relation, accesses) = match relation {
        Ok(relation) => (exit.transfer, relation, exit.accesses),
        Err(detail) => {
            let checkpoint = checkpoint.clone();
            let relation = OutputRelation::compose(
                *scope,
                &mut bindings.definitions,
                input,
                &checkpoint,
                [],
                None,
                [],
                &[],
            )?;
            (
                Transfer::Unresolved {
                    detail,
                    checkpoint,
                    prefix: None,
                },
                relation,
                Vec::new(),
            )
        }
    };
    Ok(Evaluated {
        transfer,
        relation,
        observations,
        accesses,
        remaining: remaining - exit.consumed_steps,
        location: exit.location,
    })
}

fn evaluate<'a>(
    graph: &SourceGraph,
    entities: &Entities,
    mut evaluator: Evaluator<'a, '_>,
    initial: MachineState<'a>,
    original: BTreeMap<String, Value>,
    limits: &Limits,
) -> Result<Forest, String> {
    let global = Arc::new(GlobalRelation::initial(original, &initial, entities));
    let mut queue = VecDeque::from([Arrival {
        source: graph.entry,
        state: initial,
        remaining: limits.max_steps,
        global,
        incoming: None,
    }]);
    let mut forest = Forest::default();
    let mut scope = 0;
    while let Some(Arrival {
        source,
        mut state,
        remaining,
        global,
        incoming,
    }) = queue.pop_front()
    {
        entities.install(&mut state, &global, evaluator.shared)?;
        let input = InputRelation::bind(global);
        let source = &graph.sources[&source];
        let exits = if source.ir.is_empty() {
            vec![LocalOutput {
                transfer: Transfer::Continue {
                    state: Box::new(state),
                    target: Some(source.entry),
                },
                observations: Vec::new(),
                native_observations: Vec::new(),
                helper_calls: Vec::new(),
                accesses: Vec::new(),
                consumed_steps: 0,
                location: evaluator.image.instructions[&source.entry].file_offset,
            }]
        } else {
            evaluator.node_steps(
                source
                    .ir
                    .iter()
                    .map(|instruction| (instruction.pc, instruction.word, instruction.extra)),
                LocalInput {
                    state,
                    remaining_steps: remaining,
                },
            )?
        };
        let task = graph.tasks.get(&source.entry);
        let mut bindings = LocalBindings::default();
        for exit in exits {
            if let Some(first) = exit.native_observations.first() {
                let task = task.ok_or_else(|| {
                    format!("Sail observation at {:#x} has no base task", first.pc)
                })?;
                if !task.ancestors.contains(&graph.entry)
                    || incoming.as_ref().is_some_and(|inlet| {
                        !task
                            .ancestors
                            .contains(&forest.instances[inlet.predecessor].source)
                    })
                    || exit
                        .native_observations
                        .iter()
                        .any(|o| !task.candidates.contains(&o.pc))
                {
                    return Err(format!(
                        "Sail observation history disagrees with the base task at {:#x}",
                        source.entry,
                    ));
                }
            }
            let id = forest.instances.len();
            let Evaluated {
                transfer,
                relation,
                observations,
                accesses,
                remaining,
                location,
            } = bind_exit(
                &mut scope,
                &mut bindings,
                id,
                entities,
                &input,
                exit,
                remaining,
            )?;
            if let Some(inlet) = &incoming {
                forest.instances[inlet.predecessor].successors.push(id);
            }
            let global = Arc::clone(&relation.global);
            if let Transfer::Unresolved { detail, .. } = &transfer {
                forest.pending.push(Pending {
                    instance: Some(id),
                    location,
                    edge: None,
                    detail: detail.clone(),
                    condition: relation.clone(),
                });
            }
            forest.instances.push(Instance {
                source: source.entry,
                input: Arc::clone(&input),
                output: relation,
                predecessor: incoming.as_ref().map(clone_inlet),
                observations,
                accesses,
                successors: Vec::new(),
                terminated: matches!(transfer, Transfer::Terminate { .. }),
            });
            let Transfer::Continue { state, target } = transfer else {
                continue;
            };
            let migration_input = InputRelation::bind(global);
            let mut state = *state;
            entities.install(&mut state, &migration_input.global, evaluator.shared)?;
            let explicit = graph.migrations.get(&source.entry);
            let edges = if let Some(migration) = explicit {
                if target != Some(migration.instruction.pc) {
                    return Err(format!(
                        "source {:#x} did not reach its migration",
                        source.entry
                    ));
                }
                let instruction = &migration.instruction;
                evaluator.instruction_step(
                    (instruction.pc, instruction.word, instruction.extra),
                    LocalInput {
                        state,
                        remaining_steps: remaining,
                    },
                    |_, _| Ok(()),
                )?
            } else {
                vec![LocalOutput {
                    transfer: Transfer::Continue {
                        state: Box::new(state),
                        target,
                    },
                    observations: Vec::new(),
                    native_observations: Vec::new(),
                    helper_calls: Vec::new(),
                    accesses: Vec::new(),
                    consumed_steps: 0,
                    location,
                }]
            };
            let mut edge_bindings = LocalBindings::default();
            for exit in edges {
                let Evaluated {
                    transfer,
                    relation,
                    remaining,
                    location,
                    observations,
                    ..
                } = bind_exit(
                    &mut scope,
                    &mut edge_bindings,
                    id,
                    entities,
                    &migration_input,
                    exit,
                    remaining,
                )?;
                if !observations.is_empty() {
                    return Err(format!(
                        "migration unexpectedly emitted a Sail observation at {location:#x}"
                    ));
                }
                let (edge, detail) = match &transfer {
                    Transfer::Continue { target, .. } => {
                        let edge = identify_edge(
                            source,
                            evaluator.shared,
                            &migration_input,
                            &relation,
                            *target,
                        )?;
                        let detail = match edge.and_then(|edge| edge.target) {
                            Some(target) if graph.sources.contains_key(&target) => None,
                            _ => Some(format!(
                                "Sail migration target {target:?} is outside the source graph"
                            )),
                        };
                        (edge, detail)
                    }
                    Transfer::Unresolved { detail, .. } => (None, Some(detail.clone())),
                    Transfer::Terminate { .. } => {
                        (None, Some("migration terminated unexpectedly".into()))
                    }
                };
                if let Some(detail) = detail {
                    forest.pending.push(Pending {
                        instance: Some(id),
                        location,
                        edge,
                        detail,
                        condition: relation,
                    });
                    continue;
                }
                let edge = edge.ok_or("feasible migration lacks an edge")?;
                let Transfer::Continue { state, .. } = transfer else {
                    unreachable!()
                };
                let status = relation.global.check(&Expression::Bool(true))?;
                match status {
                    SmtResult::Unsat => continue,
                    SmtResult::Unknown => {
                        forest.pending.push(Pending {
                            instance: Some(id),
                            location,
                            edge: Some(edge),
                            detail: "Isla solver returned unknown for composed migration".into(),
                            condition: relation,
                        });
                    }
                    SmtResult::Sat => queue.push_back(Arrival {
                        source: edge.target.ok_or("feasible migration lacks a target")?,
                        state: *state,
                        remaining,
                        global: Arc::clone(&relation.global),
                        incoming: Some(Incoming {
                            predecessor: id,
                            edge,
                            input: Arc::clone(&migration_input),
                            output: Arc::new(relation),
                        }),
                    }),
                }
            }
        }
    }
    forest.machine_steps = limits.max_paths - evaluator.remaining_expansions;
    Ok(forest)
}

fn identify_edge(
    source: &Source,
    shared: &State<'_>,
    input: &InputRelation,
    output: &OutputRelation,
    target: Option<Address>,
) -> Result<Option<Edge>, String> {
    if source.exits.iter().any(|edge| edge.arm == Arm::Taken) {
        let events = suffix(input.global.checkpoint(), output.global.checkpoint())?;
        let arm = match comparison_taken_in(shared, events) {
            Some(true) => Arm::Taken,
            Some(false) => Arm::Fallthrough,
            None => return Ok(None),
        };
        Ok(source
            .exits
            .iter()
            .copied()
            .find(|edge| edge.arm == arm && edge.target == target))
    } else {
        Ok(source
            .exits
            .iter()
            .copied()
            .find(|edge| edge.target == target && edge.target.is_some()))
    }
}

fn clone_inlet(inlet: &Incoming) -> Incoming {
    Incoming {
        predecessor: inlet.predecessor,
        edge: inlet.edge,
        input: Arc::clone(&inlet.input),
        output: Arc::clone(&inlet.output),
    }
}
