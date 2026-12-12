//! Source graph, feasible instance forest and observation history for linked eBPF.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque, hash_map::Entry},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

use isla_lib::{executor::TaskState, smt::SmtResult};
use serde::Serialize;

use super::{
    Frame, LocalHelperKey, LocalInput, LocalObservation, LocalOutput, LocalRecord, MachineState,
    ObservationState, ReachingInputs, Transfer, fresh_domains,
};
use crate::{
    model::comparison_taken_in,
    whole_model::{
        Binding, InitialMode, Limits, MAX_PACKET_LENGTH, NativeObservation, State, Value, bv,
        checked_image,
        ebpf::{self, BoundAccess, MemoryKey},
        image::Image,
        inputs, panic_detail, reg, with_initial,
    },
};

#[path = "inference/graph.rs"]
mod graph;
#[path = "inference/origins.rs"]
mod origins;
pub use origins::{ByteSource, ReadHistory};
#[path = "inference/relations.rs"]
mod relations;
#[cfg(test)]
#[path = "inference/t01.rs"]
mod t01;
pub use super::native::{
    FactorChoice, InputOperand, LookupField, LookupOperand, NativeCandidate, NativeCase,
    NativeExit, NativeMemory, NativeRelation, Slot,
};
pub use crate::whole_model::helper::HelperRead;
pub use graph::{
    Address, Arm, BaseTask, Candidate, Edge, Migration, SailInstruction, SailInterface, Source,
    SourceGraph,
};
use relations::Definitions;
pub(super) use relations::Entities;
pub(super) use relations::suffix;
pub use relations::{
    BoundOperand, Expression, GlobalRelation, GlobalSymbol, InputRelation, OutputRelation,
};

// This ABI derives observations from the native trace and needs no slot pair.
type Evaluator<'a, 'b> = super::Evaluator<'a, 'b, Option<[isla_lib::ir::Name; 2]>>;

pub type InstanceId = usize;
pub type ArrivalId = usize;

pub struct Inference {
    pub graph: SourceGraph,
    pub forest: Forest,
}

#[derive(Default)]
pub struct Forest {
    pub program: LocalProgram,
    pub entry: Option<Arc<GlobalRelation>>,
    /// First segments reached from the single program entry, possibly after jumps.
    pub first_arrivals: BTreeSet<ArrivalId>,
    pub arrivals: Vec<Arrival>,
    pub instances: Vec<Instance>,
    pub pending: Vec<Pending>,
    /// Indexed by the shared request's [`Occurrence::reference`].
    pub helper_keys: BTreeMap<ObservationRef, Vec<Arc<HelperKeyProjection>>>,
    pub machine_steps: usize,
    composition: crate::equivalence::Composition,
}

/// A source reached by one sequence of migration directions. A loop extends
/// the sequence even when it reproduces the same register and memory values.
pub struct Arrival {
    pub source: Address,
    pub predecessor: Option<ArrivalId>,
    pub successors: BTreeSet<ArrivalId>,
    pub cases: Vec<ArrivalCase>,
}

/// Distinct symbolic inputs with the same control history retain their own
/// predecessor result, migration conditions and matching segment outputs.
pub struct ArrivalCase {
    pub input: Arc<InputRelation>,
    pub predecessor: Option<InstanceId>,
    pub migrations: Option<Arc<MigrationStep>>,
    pub results: Vec<InstanceId>,
}

/// One result of a segment, including fault and unresolved prefixes.
pub struct Instance {
    pub arrival: ArrivalId,
    pub arrival_case: usize,
    pub source: Address,
    pub input: Arc<InputRelation>,
    pub output: OutputRelation,
    pub predecessor: Option<Incoming>,
    pub migrations: Option<Arc<MigrationStep>>,
    pub accesses: Vec<BoundAccess>,
    pub factors: Vec<FactorChoice>,
    pub observations: Vec<Arc<Occurrence>>,
    pub successors: Vec<InstanceId>,
    pub terminated: bool,
    /// A confirmed terminal fault in the output relation, separate from observations.
    pub fault: Option<NativeObservation>,
}

pub struct Incoming {
    pub predecessor: InstanceId,
    pub edge: Edge,
    pub input: Arc<InputRelation>,
    pub output: Arc<OutputRelation>,
}

pub struct MigrationStep {
    pub previous: Option<Arc<MigrationStep>>,
    pub edge: Edge,
    pub relation: Option<Arc<NativeRelation>>,
    pub factor: Option<FactorChoice>,
    pub input: Arc<InputRelation>,
    pub output: Arc<OutputRelation>,
}

/// Fixed Sail operands and their compiled relation, where available.
pub struct LocalStep {
    pub instruction: SailInstruction,
    pub relation: Option<Arc<NativeRelation>>,
    pub operands: OperandInterface,
}

#[derive(Default)]
pub struct LocalProgram {
    pub sources: BTreeMap<Address, SourceRelation>,
    pub migrations: BTreeMap<Address, LocalStep>,
}

/// A sequential composition of fixed Isla factors. The output of each
/// factor is the input state of the next, including inherited byte values.
pub struct SourceRelation {
    pub factors: Vec<LocalStep>,
    pub candidates: Vec<Candidate>,
    pub exits: Vec<Edge>,
    pub operands: OperandInterface,
}

/// Potential inputs before case and exit selection, shared by a source.
/// Each access rule selects a case from the provenance at its instruction.
#[derive(Default)]
pub struct OperandInterface {
    pub inputs: BTreeSet<InputOperand>,
    pub selectors: BTreeMap<Address, ebpf::AccessRule>,
}

impl OperandInterface {
    fn instruction(
        instruction: SailInstruction,
        selector: Option<ebpf::AccessRule>,
        relation: Option<&NativeRelation>,
    ) -> Self {
        let inputs = relation
            .into_iter()
            .flat_map(|relation| relation.cases.values())
            .flat_map(|case| case.inputs.keys().map(|&slot| case.input_operand(slot)))
            .chain([InputOperand::Provenance])
            .collect();
        let selectors = selector
            .into_iter()
            .map(|rule| (instruction.pc, rule))
            .collect();
        Self { inputs, selectors }
    }

    fn source(factors: &[LocalStep]) -> Self {
        let mut operands = Self::default();
        for factor in factors {
            operands
                .inputs
                .extend(factor.operands.inputs.iter().copied());
            operands.selectors.extend(
                factor
                    .operands
                    .selectors
                    .iter()
                    .map(|(&pc, &rule)| (pc, rule)),
            );
        }
        operands
    }
}

pub struct GuardedCandidate<'a> {
    /// A representative for the shared prefix and every exit containing it.
    pub choice: FactorChoice,
    pub choices: Vec<FactorChoice>,
    pub native: &'a NativeExit,
    pub observation: &'a NativeCandidate,
}

impl GuardedCandidate<'_> {
    pub fn definitions(&self) -> &[isla_lib::smt::smtlib::Def] {
        &self.native.definitions[..self.observation.prefix_definitions]
    }
}

impl BaseTask {
    pub fn available<'a>(
        &self,
        source: Address,
        program: &'a LocalProgram,
    ) -> Option<&'a SourceRelation> {
        if self.source != source {
            return None;
        }
        let relation = program.sources.get(&source)?;
        self.candidates
            .iter()
            .copied()
            .eq(relation.candidates.iter().map(|site| site.pc))
            .then_some(relation)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReachingDefinition {
    Entry,
    Write(FactorChoice),
    Lookup {
        operand: LookupOperand,
        pointer_write: Option<FactorChoice>,
    },
}

pub struct ProjectedFactor<'a> {
    pub choice: FactorChoice,
    pub native: &'a NativeExit,
    pub bindings: BTreeMap<Slot, ReachingDefinition>,
    /// The prior instruction advances the binding environment even when
    /// there is no new scalar symbol for a copied pointer.
    pub provenance_from: Option<FactorChoice>,
}

/// P is an ordered set of native definitions and applicability conditions.
/// Each factor's private Isla names are scoped by its choice.
pub struct SourceProjection<'a> {
    /// Complete segment input, including the provenance carried by register
    /// copies and spills. A numeric Sail slot alone cannot encode authority.
    pub i: BTreeSet<InputOperand>,
    pub o: BTreeMap<Slot, FactorChoice>,
    pub p: Vec<ProjectedFactor<'a>>,
}

impl<'a> SourceProjection<'a> {
    pub fn memory_writes(&self) -> impl Iterator<Item = (FactorChoice, &'a NativeMemory)> + '_ {
        self.p.iter().filter_map(|factor| {
            let memory = factor.native.memory.as_ref()?;
            (memory.rule.direction == ebpf::Direction::Write).then_some((factor.choice, memory))
        })
    }
}

impl SourceRelation {
    /// Enumerate distinct native prefixes in program and action order.
    /// Mutually exclusive object cases have separate formal environments.
    pub fn observation_candidates(&self) -> impl Iterator<Item = GuardedCandidate<'_>> {
        self.factors.iter().flat_map(|step| {
            let mut prefixes = BTreeMap::new();
            if let Some(relation) = &step.relation {
                for (&case, relation) in &relation.cases {
                    for (exit, native) in relation.exits.iter().enumerate() {
                        let choice = FactorChoice {
                            pc: step.instruction.pc,
                            case,
                            exit,
                        };
                        for marker in &native.markers {
                            let Some(index) = marker.observation else {
                                continue;
                            };
                            let observation = &native.candidates[index];
                            prefixes
                                .entry((observation.ordinal, case, marker.event))
                                .or_insert_with(|| GuardedCandidate {
                                    choice,
                                    choices: Vec::new(),
                                    native,
                                    observation,
                                })
                                .choices
                                .push(choice);
                        }
                    }
                }
            }
            prefixes.into_values()
        })
    }

    /// Project a structural prefix. Its guards still determine feasibility,
    /// but only a successful step to the next PC can have a continuation.
    pub fn project(&self, path: &[FactorChoice]) -> Option<SourceProjection<'_>> {
        if path.len() > self.factors.len() {
            return None;
        }
        let mut i = BTreeSet::from([InputOperand::Provenance]);
        let mut provenance_from = None;
        let mut o: BTreeMap<Slot, FactorChoice> = BTreeMap::new();
        let mut p = Vec::new();
        for (index, (step, &choice)) in self.factors.iter().zip(path).enumerate() {
            if step.instruction.pc != choice.pc {
                return None;
            }
            let case = step.relation.as_ref()?.cases.get(&choice.case)?;
            let native = case.exits.get(choice.exit)?;
            if let Some(next) = path.get(index + 1)
                && (native.fault.is_some()
                    || native.disposition != Some(0)
                    || native.target != Some(next.pc))
            {
                return None;
            }
            let mut bindings = BTreeMap::new();
            for &slot in native.reads.keys() {
                let input_operand = case.input_operand(slot);
                let producer = if let InputOperand::Lookup {
                    pointer: operand, ..
                } = input_operand
                {
                    let pointer_write = o.iter().find_map(|(slot, &choice)| {
                        (slot.index == Some(operand.register)).then_some(choice)
                    });
                    if pointer_write.is_none() {
                        i.insert(input_operand);
                    }
                    ReachingDefinition::Lookup {
                        operand,
                        pointer_write,
                    }
                } else if let Some(&write) = o.get(&slot) {
                    ReachingDefinition::Write(write)
                } else {
                    i.insert(input_operand);
                    ReachingDefinition::Entry
                };
                bindings.insert(slot, producer);
            }
            o.extend(native.writes.keys().map(|&slot| (slot, choice)));
            p.push(ProjectedFactor {
                choice,
                native,
                bindings,
                provenance_from,
            });
            provenance_from = Some(choice);
        }
        Some(SourceProjection { i, o, p })
    }

    fn apply<'a>(
        &self,
        evaluator: &mut Evaluator<'a, '_>,
        mut input: LocalInput<'a>,
        bound: &InputRelation,
    ) -> Result<Vec<LocalOutput<'a>>, String> {
        input.state.provenance = Some(bound.bindings().ok_or("missing segment bindings")?.clone());
        evaluator.node_steps(
            self.factors
                .iter()
                .map(|step| (step.operands(), step.relation.as_deref())),
            input,
            Some((bound, &self.operands)),
        )
    }
}

impl LocalStep {
    fn operands(&self) -> (Address, u64, u64) {
        let SailInstruction {
            pc, word, extra, ..
        } = self.instruction;
        (pc, word, extra)
    }
}

impl LocalProgram {
    fn compile<'a>(
        graph: &SourceGraph,
        evaluator: &Evaluator<'a, '_>,
        frame: &Frame<'a>,
    ) -> Result<Self, String> {
        let compile = |&instruction: &SailInstruction| {
            let SailInstruction {
                pc, word, extra, ..
            } = instruction;
            let selector = ebpf::AccessRule::decode(word);
            let relation = if evaluator.image.instructions[&pc].unresolved.is_none() {
                Some(NativeRelation::compile(
                    evaluator.shared,
                    frame,
                    &evaluator.task,
                    pc,
                    word,
                    selector,
                    &[bv(evaluator.isa, 8), bv(word, 64), bv(extra, 64)],
                )?)
            } else {
                None
            };
            let operands =
                OperandInterface::instruction(instruction, selector, relation.as_deref());
            Ok(LocalStep {
                instruction,
                relation,
                operands,
            })
        };
        let sources = graph
            .sources
            .iter()
            .map(|(&entry, source)| {
                let factors = source
                    .ir
                    .iter()
                    .map(compile)
                    .collect::<Result<Vec<_>, String>>()?;
                let operands = OperandInterface::source(&factors);
                Ok((
                    entry,
                    SourceRelation {
                        factors,
                        candidates: source.candidates.clone(),
                        exits: source.exits.clone(),
                        operands,
                    },
                ))
            })
            .collect::<Result<_, String>>()?;
        let migrations = graph
            .migrations
            .iter()
            .map(|(&pc, migration)| Ok((pc, compile(&migration.instruction)?)))
            .collect::<Result<_, String>>()?;
        Ok(Self {
            sources,
            migrations,
        })
    }
}

pub struct Pending {
    pub arrival: Option<ArrivalId>,
    pub instance: Option<InstanceId>,
    pub location: u64,
    pub edge: Option<Edge>,
    pub migrations: Option<Arc<MigrationStep>>,
    pub detail: String,
    pub condition: OutputRelation,
}

/// The event and its relation at the Sail prefix that emitted it.
pub struct Occurrence {
    pub reference: ObservationRef,
    pub pc: Address,
    pub ordinal: usize,
    pub event: NativeObservation,
    pub key: Option<MemoryKey>,
    /// A dereference and its lookup result refer to the same pre-membership read.
    pub helper_key: Option<Arc<HelperKeyProjection>>,
    pub relation: Arc<OutputRelation>,
}

/// The arguments of a map lookup at its successful Sail key-read prefix.
pub struct HelperKeyProjection {
    pub map_id: Value,
    pub read: HelperRead,
    pub relation: Arc<OutputRelation>,
}

impl HelperKeyProjection {
    pub fn logical_arguments(&self) -> (&Value, &Value) {
        (&self.map_id, &self.read.value)
    }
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
    /// Logical segment references shared across queries, including all ancestors.
    pub arrivals: BTreeSet<ArrivalId>,
    pub instances: BTreeSet<InstanceId>,
    pub leaves: Vec<ObservationRef>,
    /// Matching cases for each corresponding leaf, in the same order.
    pub cases: Vec<Vec<ObservationRef>>,
    /// Conservative scope: every unresolved prefix in the source forest.
    pub pending: Vec<usize>,
}

impl ObservationTree {
    pub fn matching_cases(&self, leaf: ObservationRef) -> Option<&[ObservationRef]> {
        let index = self.leaves.binary_search(&leaf).ok()?;
        self.cases.get(index).map(Vec::as_slice)
    }
}

pub struct ObservationCase<'a> {
    pub occurrence: &'a Occurrence,
    pub history: Vec<ObservationRef>,
    pub migrations: Vec<&'a MigrationStep>,
    pub helper_keys: &'a [Arc<HelperKeyProjection>],
}

#[derive(PartialEq, Eq, Hash)]
struct ObservationSite {
    arrival: ArrivalId,
    pc: Address,
    ordinal: usize,
    kind: &'static str,
}

impl Occurrence {
    fn site(&self, arrival: ArrivalId) -> ObservationSite {
        ObservationSite {
            arrival,
            pc: self.pc,
            ordinal: self.ordinal,
            kind: self.event.kind,
        }
    }
}

impl Forest {
    /// Key reads from the same helper call, with each read's own guard and state.
    /// Any instance slot sharing the request resolves to the same projections.
    pub fn helper_key_projections(&self, call: ObservationRef) -> &[Arc<HelperKeyProjection>] {
        self.occurrence(call)
            .and_then(|request| self.helper_keys.get(&request.reference))
            .map_or(&[], Vec::as_slice)
    }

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

    /// Each symbolic case represented by the same logical leaf.
    pub fn occurrence_cases(&self, leaf: ObservationRef) -> Option<Vec<ObservationCase<'_>>> {
        let leaf = self.occurrence(leaf)?;
        let arrival = self.instances[leaf.reference.instance].arrival;
        let site = leaf.site(arrival);
        let mut cases = Vec::new();
        for &id in self.arrivals[arrival]
            .cases
            .iter()
            .flat_map(|case| &case.results)
        {
            for occurrence in &self.instances[id].observations {
                let reference = occurrence.reference;
                if id == reference.instance && occurrence.site(arrival) == site {
                    cases.push(ObservationCase {
                        occurrence,
                        history: self.history(reference)?,
                        migrations: self.migration_history(reference)?,
                        helper_keys: self.helper_key_projections(reference),
                    });
                }
            }
        }
        Some(cases)
    }

    pub fn migration_history(&self, leaf: ObservationRef) -> Option<Vec<&MigrationStep>> {
        let leaf = self.occurrence(leaf)?.reference;
        let mut current = self.instances[leaf.instance].migrations.as_deref();
        let mut history = Vec::new();
        while let Some(step) = current {
            history.push(step);
            current = step.previous.as_deref();
        }
        history.reverse();
        Some(history)
    }

    pub fn query(&self, kind: &str) -> ObservationTree {
        self.query_where(|_, occurrence| occurrence.event.kind == kind)
    }

    pub fn query_where(
        &self,
        mut select: impl FnMut(&Instance, &Occurrence) -> bool,
    ) -> ObservationTree {
        let mut tree = ObservationTree {
            arrivals: BTreeSet::new(),
            instances: BTreeSet::new(),
            leaves: Vec::new(),
            cases: Vec::new(),
            pending: (0..self.pending.len()).collect(),
        };
        let mut selected = HashMap::<_, usize>::new();
        for (id, instance) in self.instances.iter().enumerate() {
            for native in &instance.observations {
                if id != native.reference.instance || !select(instance, native) {
                    continue;
                }
                match selected.entry(native.site(instance.arrival)) {
                    Entry::Occupied(existing) => {
                        tree.cases[*existing.get()].push(native.reference);
                    }
                    Entry::Vacant(new) => {
                        new.insert(tree.leaves.len());
                        tree.leaves.push(native.reference);
                        tree.cases.push(vec![native.reference]);
                    }
                }
                let mut current = Some(native.reference.instance);
                while let Some(id) = current {
                    if !tree.instances.insert(id) {
                        break;
                    }
                    tree.arrivals.insert(self.instances[id].arrival);
                    current = self.instances[id]
                        .predecessor
                        .as_ref()
                        .map(|inlet| inlet.predecessor);
                }
            }
        }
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
        let forest = analyze_linked(&graph, &image, &binding, &limits, pins)?;
        Ok(Inference { graph, forest })
    })
    .map_err(panic_detail)?
}

fn analyze_linked(
    graph: &SourceGraph,
    image: &Image,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
) -> Result<Forest, String> {
    let (forest, _) = with_initial(
        ebpf::IR,
        image,
        binding,
        limits,
        pins,
        InitialMode::VectorBranches,
        |shared, original, isa, pc, state| {
            from_entry(
                graph, image, binding, limits, pins, shared, original, isa, pc, state,
            )
        },
    )?;
    Ok(forest)
}

#[allow(clippy::too_many_arguments)]
fn from_entry<'a>(
    graph: &SourceGraph,
    image: &Image,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    shared: &State<'a>,
    original: &crate::relation::Inputs,
    isa: u64,
    pc: isla_lib::ir::Name,
    mut state: MachineState<'a>,
) -> Result<Forest, String> {
    let logical_inputs = inputs(limits);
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
    state.provenance = Some(ebpf::Registers::entry(image, binding, limits.map.as_ref()));
    let entities = Entities::new(shared, graph.interface)?;
    let evaluator = Evaluator {
        shared,
        image,
        isa,
        pc,
        events: None,
        packet: None,
        inference_interface: Some(&entities),
        task: TaskState::new().with_zero_announce_exit(false),
        remaining_expansions: limits.max_paths,
    };
    evaluate(graph, &entities, evaluator, state, original, limits)
}

#[path = "inference/export.rs"]
mod export;
pub(in crate::whole_model) use export::capture_linked;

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

/// The empty history is the program entry. Interning edge extensions keeps
/// equal-target branch arms distinct without copying the entire path.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
struct History(usize);

#[derive(Default)]
struct Histories {
    steps: HashMap<(History, Edge), History>,
    arrivals: HashMap<(History, Address), ArrivalId>,
}

impl Histories {
    fn extend(&mut self, previous: History, edge: Edge) -> History {
        let next = History(self.steps.len() + 1);
        *self.steps.entry((previous, edge)).or_insert(next)
    }

    fn arrive(
        &mut self,
        arrivals: &mut Vec<Arrival>,
        first: &mut BTreeSet<ArrivalId>,
        history: History,
        source: Address,
        predecessor: Option<ArrivalId>,
        case: ArrivalCase,
    ) -> (ArrivalId, usize) {
        let id = *self.arrivals.entry((history, source)).or_insert_with(|| {
            let id = arrivals.len();
            arrivals.push(Arrival {
                source,
                predecessor,
                successors: BTreeSet::new(),
                cases: Vec::new(),
            });
            if let Some(parent) = predecessor {
                arrivals[parent].successors.insert(id);
            } else {
                first.insert(id);
            }
            id
        });
        let arrival = &mut arrivals[id];
        debug_assert_eq!(arrival.predecessor, predecessor);
        let index = arrival.cases.len();
        arrival.cases.push(case);
        (id, index)
    }
}

struct WorkItem<'a> {
    pc: Address,
    history: History,
    state: MachineState<'a>,
    remaining: usize,
    global: Arc<GlobalRelation>,
    incoming: Option<Incoming>,
    migrations: Option<Arc<MigrationStep>>,
}

struct Evaluated<'a> {
    transfer: Transfer<'a>,
    relation: OutputRelation,
    observations: Vec<Arc<Occurrence>>,
    accesses: Vec<BoundAccess>,
    factors: Vec<FactorChoice>,
    attempted_factor: Option<FactorChoice>,
    remaining: usize,
    location: u64,
}

#[derive(Default)]
struct LocalBindings {
    definitions: Definitions,
    observations: HashMap<*const LocalObservation, (Arc<LocalObservation>, Arc<Occurrence>)>,
    helper_prefixes:
        HashMap<*const LocalHelperKey, (Arc<LocalHelperKey>, Arc<HelperKeyProjection>)>,
    helper_keys: BTreeMap<ObservationRef, Vec<Arc<HelperKeyProjection>>>,
}

fn bind_prefix<'value>(
    scope: usize,
    definitions: &mut Definitions,
    input: &InputRelation,
    snapshot: &ObservationState,
    values: impl IntoIterator<Item = &'value Value>,
) -> Result<OutputRelation, String> {
    let checkpoint = &snapshot.checkpoint;
    let events = suffix(input.global.checkpoint(), checkpoint)?;
    OutputRelation::compose_prefix(
        scope,
        definitions,
        input,
        checkpoint,
        &events,
        snapshot
            .state
            .entities
            .iter()
            .map(|(&key, value)| (key, Arc::clone(value))),
        snapshot.state.provenance.as_ref(),
        values,
        &[],
    )
}

// Entry and exit definitions share one process-wide namespace. Only uniqueness
// matters here, so the counter need not synchronize any other memory.
fn fresh_scope() -> Result<usize, String> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .map_err(|_| "global symbol scopes exhausted".to_owned())
}

fn bind_exit<'a>(
    bindings: &mut LocalBindings,
    id: InstanceId,
    entities: &Entities,
    input: &InputRelation,
    exit: LocalOutput<'a>,
    remaining: usize,
) -> Result<Evaluated<'a>, String> {
    let scope = fresh_scope()?;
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
    let mut failed_prefix = None;
    let relation = (|| {
        for record in exit.records {
            let local = match record {
                LocalRecord::Observation(local) => local,
                LocalRecord::HelperKey(local) => {
                    let prefix = Arc::as_ptr(&local);
                    if bindings.helper_prefixes.contains_key(&prefix) {
                        continue;
                    }
                    let (_, call) = bindings
                        .observations
                        .get(&Arc::as_ptr(&local.call))
                        .ok_or_else(|| {
                            failed_prefix = Some((
                                Arc::clone(&local.snapshot),
                                local.call.pc,
                                local.call.event.file_offset,
                            ));
                            "helper key read lacks its bound call"
                        })?;
                    let buffer_key = match &local.read.key.object {
                        ebpf::LogicalObject::MapValue { business_key, .. } => Some(business_key),
                        _ => None,
                    };
                    let relation = bind_prefix(
                        scope,
                        &mut bindings.definitions,
                        input,
                        &local.snapshot,
                        [&local.map_id, &local.read.key.start, &local.read.value]
                            .into_iter()
                            .chain(buffer_key),
                    )
                    .map_err(|detail| {
                        failed_prefix =
                            Some((Arc::clone(&local.snapshot), call.pc, call.event.file_offset));
                        format!("helper key read at {:#x}: {detail}", call.pc)
                    })?;
                    let projection = Arc::new(HelperKeyProjection {
                        map_id: local.map_id.clone(),
                        read: local.read.clone(),
                        relation: Arc::new(relation),
                    });
                    bindings
                        .helper_keys
                        .entry(call.reference)
                        .or_default()
                        .push(Arc::clone(&projection));
                    bindings.helper_prefixes.insert(prefix, (local, projection));
                    continue;
                }
            };
            let key = Arc::as_ptr(&local);
            if let Some((_, occurrence)) = bindings.observations.get(&key) {
                observations.push(Arc::clone(occurrence));
                continue;
            }
            let helper_key = if let Some(key) = &local.helper_key {
                let (_, projection) =
                    bindings
                        .helper_prefixes
                        .get(&Arc::as_ptr(key))
                        .ok_or_else(|| {
                            failed_prefix = Some((
                                Arc::clone(&local.snapshot),
                                local.pc,
                                local.event.file_offset,
                            ));
                            "observation lacks its bound helper key"
                        })?;
                Some(Arc::clone(projection))
            } else {
                None
            };
            // A visible helper dereference is the same native action as the
            // key projection. The lookup result has its own later checkpoint.
            let relation = if let Some(key) = &helper_key
                && local.key.is_some()
            {
                Arc::clone(&key.relation)
            } else {
                bind_prefix(
                    scope,
                    &mut bindings.definitions,
                    input,
                    &local.snapshot,
                    local.event.fields.values(),
                )
                .map(Arc::new)
                .map_err(|detail| {
                    failed_prefix = Some((
                        Arc::clone(&local.snapshot),
                        local.pc,
                        local.event.file_offset,
                    ));
                    format!("{} at {:#x}: {detail}", local.event.kind, local.pc)
                })?
            };
            let occurrence = Arc::new(Occurrence {
                reference: ObservationRef {
                    instance: id,
                    event: observations.len(),
                },
                pc: local.pc,
                ordinal: local.ordinal,
                event: local.event.clone(),
                key: local.key.clone(),
                helper_key,
                relation,
            });
            bindings
                .observations
                .insert(key, (local, Arc::clone(&occurrence)));
            observations.push(occurrence);
        }
        // A failed request has no successful access or observation. Its
        // terminal fields still need definitions in the output projection.
        let fault = match &exit.transfer {
            Transfer::Terminate { fault, .. } => fault.as_ref(),
            _ => None,
        };
        OutputRelation::compose(
            scope,
            &mut bindings.definitions,
            input,
            checkpoint,
            state_values
                .iter()
                .map(|(&name, value)| (name, Arc::clone(value))),
            provenance,
            observations
                .iter()
                .map(|occurrence| &occurrence.event)
                .chain(fault),
            &exit.accesses,
        )
    })();
    let (transfer, relation, mut accesses) = match relation {
        Ok(relation) => (exit.transfer, relation, exit.accesses),
        Err(detail) => {
            let detail = match &exit.transfer {
                Transfer::Unresolved { detail: cause, .. } if failed_prefix.is_none() => {
                    format!("{cause}. Output binding failed with {detail}")
                }
                _ => detail,
            };
            let (checkpoint, state_values, provenance) = match &failed_prefix {
                Some((snapshot, _, _)) => (
                    &snapshot.checkpoint,
                    &snapshot.state.entities,
                    snapshot.state.provenance.as_ref(),
                ),
                None => (checkpoint, &state_values, provenance),
            };
            let checkpoint = checkpoint.clone();
            let relation = OutputRelation::pending_prefix(
                scope,
                &mut bindings.definitions,
                input,
                &checkpoint,
                state_values
                    .iter()
                    .map(|(&name, value)| (name, Arc::clone(value))),
                provenance,
            )?;
            (
                Transfer::Unresolved {
                    detail,
                    checkpoint,
                    prefix: Some(Box::new(super::RelationState {
                        entities: state_values.clone(),
                        provenance: provenance.cloned(),
                    })),
                },
                relation,
                exit.accesses,
            )
        }
    };
    let mut factors = exit.factors;
    let mut location = exit.location;
    if let Some((_, pc, file_offset)) = failed_prefix {
        factors.retain(|factor| factor.pc < pc);
        accesses.retain(|access| access.instruction < pc);
        location = file_offset;
    }
    Ok(Evaluated {
        transfer,
        relation,
        observations,
        accesses,
        factors,
        attempted_factor: exit.attempted_factor,
        remaining: remaining - exit.consumed_steps,
        location,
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
    let global = Arc::new(GlobalRelation::initial(
        fresh_scope()?,
        original,
        &initial,
        entities,
    ));
    let mut forest = Forest {
        program: LocalProgram::compile(graph, &evaluator, &initial.frame)?,
        entry: Some(Arc::clone(&global)),
        ..Forest::default()
    };
    match global.check(&Expression::Bool(true))? {
        SmtResult::Unsat => return Ok(forest),
        SmtResult::Unknown => {
            let location = evaluator.image.instructions[&graph.entry].file_offset;
            let input = InputRelation::bind(global);
            forest.pending.push(Pending {
                arrival: None,
                instance: None,
                location,
                edge: None,
                migrations: None,
                detail: "Isla solver returned unknown for the XDP entry".into(),
                condition: OutputRelation::identity(&input),
            });
            return Ok(forest);
        }
        SmtResult::Sat => {}
    }
    let mut histories = Histories::default();
    let mut queue = VecDeque::from([WorkItem {
        pc: graph.entry,
        history: History::default(),
        state: initial,
        remaining: limits.max_steps,
        global,
        incoming: None,
        migrations: None,
    }]);
    while let Some(WorkItem {
        pc,
        history,
        mut state,
        remaining,
        global,
        incoming,
        migrations,
    }) = queue.pop_front()
    {
        entities.install(&mut state, &global, evaluator.shared)?;
        let local = LocalInput {
            state,
            remaining_steps: remaining,
        };
        if let Some(migration) = graph.migrations.get(&pc) {
            forest.composition.boundary_evaluations += 1;
            let operation = &forest.program.migrations[&pc];
            let input = InputRelation::bind_operands(global, &operation.operands, entities)?;
            let mut local = local;
            local.state.provenance = Some(
                input
                    .bindings()
                    .ok_or("missing migration bindings")?
                    .clone(),
            );
            let written = BTreeSet::new();
            let mut bindings = LocalBindings::default();
            for exit in evaluator.instruction_step(
                operation.operands(),
                operation.relation.as_deref(),
                local,
                Some(ReachingInputs {
                    entry: &input,
                    interface: &operation.operands,
                    written: &written,
                }),
                |_, _| Ok(()),
            )? {
                forest.composition.boundary_relations += 1;
                let Evaluated {
                    transfer,
                    relation,
                    factors,
                    attempted_factor,
                    observations,
                    remaining,
                    location,
                    ..
                } = bind_exit(
                    &mut bindings,
                    forest.instances.len(),
                    entities,
                    &input,
                    exit,
                    remaining,
                )?;
                if !observations.is_empty() {
                    return Err(format!(
                        "migration emitted a Sail observation at {location:#x}"
                    ));
                }
                let predecessor = incoming.as_ref().map(|inlet| inlet.predecessor);
                let edge = match &transfer {
                    Transfer::Continue { target, .. } => identify_edge(
                        &migration.edges,
                        evaluator.shared,
                        &input,
                        &relation,
                        *target,
                    )?,
                    Transfer::Unresolved { .. } => {
                        let native =
                            factors
                                .first()
                                .or(attempted_factor.as_ref())
                                .and_then(|factor| {
                                    operation
                                        .relation
                                        .as_ref()?
                                        .cases
                                        .get(&factor.case)?
                                        .exits
                                        .get(factor.exit)
                                });
                        native.and_then(|exit| unresolved_edge(&migration.edges, exit))
                    }
                    Transfer::Terminate { .. } => None,
                };
                let detail = match &transfer {
                    Transfer::Continue { target, .. } => match edge.and_then(|edge| edge.target) {
                        Some(pc)
                            if graph.tasks.contains_key(&pc)
                                || graph.migrations.contains_key(&pc) =>
                        {
                            match relation.global.check(&Expression::Bool(true))? {
                                SmtResult::Unsat => continue,
                                SmtResult::Unknown => Some(
                                    "Isla solver returned unknown for composed migration".into(),
                                ),
                                SmtResult::Sat => None,
                            }
                        }
                        _ => Some(format!(
                            "Sail migration target {target:?} is outside the graph"
                        )),
                    },
                    Transfer::Unresolved { detail, .. } => Some(detail.clone()),
                    Transfer::Terminate { .. } => Some("migration terminated unexpectedly".into()),
                };
                if let Some(detail) = detail {
                    forest.pending.push(Pending {
                        arrival: predecessor.map(|id| forest.instances[id].arrival),
                        instance: predecessor,
                        location,
                        edge,
                        migrations: migrations.clone(),
                        detail,
                        condition: relation,
                    });
                    continue;
                }
                let edge = edge.ok_or("feasible migration lacks an edge")?;
                let Transfer::Continue { state, .. } = transfer else {
                    unreachable!()
                };
                let output = Arc::new(relation);
                let step = Arc::new(MigrationStep {
                    previous: migrations.clone(),
                    edge,
                    relation: operation.relation.clone(),
                    factor: factors.first().copied(),
                    input: Arc::clone(&input),
                    output: Arc::clone(&output),
                });
                queue.push_back(WorkItem {
                    pc: edge.target.ok_or("feasible migration lacks a target")?,
                    history: histories.extend(history, edge),
                    state: *state,
                    remaining,
                    global: Arc::clone(&output.global),
                    incoming: predecessor.map(|predecessor| Incoming {
                        predecessor,
                        edge,
                        input: Arc::clone(&input),
                        output,
                    }),
                    migrations: Some(step),
                });
            }
            continue;
        }

        let source = graph
            .sources
            .get(&pc)
            .ok_or_else(|| format!("missing source at {pc:#x}"))?;
        let task = graph
            .tasks
            .get(&pc)
            .ok_or_else(|| format!("missing base task at {pc:#x}"))?;
        if !task.ancestors.contains(&graph.entry)
            || incoming.as_ref().is_some_and(|inlet| {
                !task
                    .ancestors
                    .contains(&forest.instances[inlet.predecessor].source)
            })
            || migrations
                .as_ref()
                .is_some_and(|step| !task.ancestors.contains(&step.edge.source))
        {
            return Err(format!(
                "arrival history disagrees with the base task at {pc:#x}"
            ));
        }
        let mut bindings = LocalBindings::default();
        let program = task
            .available(source.entry, &forest.program)
            .ok_or_else(|| format!("base task lacks the source relation at {pc:#x}"))?;
        let input = InputRelation::bind_operands(global, &program.operands, entities)?;
        let predecessor = incoming.as_ref().map(|inlet| inlet.predecessor);
        let (arrival, arrival_case) = histories.arrive(
            &mut forest.arrivals,
            &mut forest.first_arrivals,
            history,
            pc,
            predecessor.map(|id| forest.instances[id].arrival),
            ArrivalCase {
                input: Arc::clone(&input),
                predecessor,
                migrations: migrations.clone(),
                results: Vec::new(),
            },
        );
        forest.composition.node_evaluations += 1;
        let exits = program.apply(&mut evaluator, local, &input)?;
        if exits.is_empty() {
            forest.pending.push(Pending {
                arrival: Some(arrival),
                instance: None,
                location: evaluator.image.instructions[&pc].file_offset,
                edge: None,
                migrations: migrations.clone(),
                detail: "reachable source has no execution result".into(),
                condition: OutputRelation::identity(&input),
            });
        }
        for exit in exits {
            forest.composition.node_relations += 1;
            let id = forest.instances.len();
            let Evaluated {
                transfer,
                relation,
                observations,
                accesses,
                factors,
                remaining,
                location,
                ..
            } = bind_exit(&mut bindings, id, entities, &input, exit, remaining)?;
            if let Some(inlet) = &incoming {
                forest.instances[inlet.predecessor].successors.push(id);
            }
            if let Transfer::Unresolved { detail, .. } = &transfer {
                forest.pending.push(Pending {
                    arrival: Some(arrival),
                    instance: Some(id),
                    location,
                    edge: None,
                    migrations: migrations.clone(),
                    detail: detail.clone(),
                    condition: relation.clone(),
                });
            }
            forest.arrivals[arrival].cases[arrival_case]
                .results
                .push(id);
            forest.instances.push(Instance {
                arrival,
                arrival_case,
                source: source.entry,
                input: Arc::clone(&input),
                output: relation.clone(),
                predecessor: incoming.as_ref().map(clone_inlet),
                migrations: migrations.clone(),
                observations,
                accesses,
                factors,
                successors: Vec::new(),
                terminated: matches!(transfer, Transfer::Terminate { .. }),
                fault: match &transfer {
                    Transfer::Terminate { fault, .. } => fault.clone(),
                    _ => None,
                },
            });
            let Transfer::Continue { state, target } = transfer else {
                continue;
            };
            let edge = program
                .exits
                .iter()
                .copied()
                .find(|edge| edge.target == target);
            let Some(target) = edge.and_then(|edge| edge.target).filter(|target| {
                graph.tasks.contains_key(target) || graph.migrations.contains_key(target)
            }) else {
                forest.pending.push(Pending {
                    arrival: Some(arrival),
                    instance: Some(id),
                    location,
                    edge,
                    migrations: migrations.clone(),
                    detail: format!("Sail source target {target:?} is outside the graph"),
                    condition: relation,
                });
                continue;
            };
            let edge = edge.ok_or("sequential transfer lacks an edge")?;
            let connector_input = InputRelation::bind(Arc::clone(&relation.global));
            let connector_output = Arc::new(OutputRelation::identity(&connector_input));
            let (history, migrations) = if graph.sources.contains_key(&target) {
                (
                    histories.extend(history, edge),
                    Some(Arc::new(MigrationStep {
                        previous: migrations.clone(),
                        edge,
                        relation: None,
                        factor: None,
                        input: Arc::clone(&connector_input),
                        output: Arc::clone(&connector_output),
                    })),
                )
            } else {
                (history, migrations.clone())
            };
            queue.push_back(WorkItem {
                pc: target,
                history,
                state: *state,
                remaining,
                global: Arc::clone(&relation.global),
                incoming: Some(Incoming {
                    predecessor: id,
                    edge,
                    input: connector_input,
                    output: connector_output,
                }),
                migrations,
            });
        }
        forest.helper_keys.extend(bindings.helper_keys);
    }
    forest.machine_steps = limits.max_paths - evaluator.remaining_expansions;
    forest.composition.machine_steps = forest.machine_steps;
    Ok(forest)
}

fn identify_edge(
    edges: &[Edge],
    shared: &State<'_>,
    input: &InputRelation,
    output: &OutputRelation,
    target: Option<Address>,
) -> Result<Option<Edge>, String> {
    if edges.iter().any(|edge| edge.arm == Arm::Taken) {
        let events = suffix(input.global.checkpoint(), output.global.checkpoint())?;
        let arm = match comparison_taken_in(shared, events) {
            Some(true) => Arm::Taken,
            Some(false) => Arm::Fallthrough,
            None => return Ok(None),
        };
        Ok(edges
            .iter()
            .copied()
            .find(|edge| edge.arm == arm && edge.target == target))
    } else {
        Ok(edges
            .iter()
            .copied()
            .find(|edge| edge.target == target && edge.target.is_some()))
    }
}

fn unresolved_edge(edges: &[Edge], exit: &NativeExit) -> Option<Edge> {
    let target = exit.target?;
    let arm = exit
        .taken
        .map(|taken| if taken { Arm::Taken } else { Arm::Fallthrough });
    let mut edges = edges
        .iter()
        .copied()
        .filter(|edge| edge.target == Some(target) && arm.is_none_or(|arm| edge.arm == arm));
    let edge = edges.next()?;
    edges.next().is_none().then_some(edge)
}

fn clone_inlet(inlet: &Incoming) -> Incoming {
    Incoming {
        predecessor: inlet.predecessor,
        edge: inlet.edge,
        input: Arc::clone(&inlet.input),
        output: Arc::clone(&inlet.output),
    }
}
