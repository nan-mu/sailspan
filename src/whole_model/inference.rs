//! Source graph, feasible instance forest and observation history for linked Sail programs.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

use crate::whole_model::{continuation::Continuations, forward, observation};
use isla_lib::{executor::TaskState, smt::SmtResult};
pub use observation::ObservationKey;

use super::{
    Frame, LocalHelperKey, LocalInput, LocalObservation, LocalOutput, LocalRecord, MachineState,
    ObservationState, ReachingInputs, Transfer, fresh_domains,
};
use crate::whole_model::{
    Binding, Limits, MAX_PACKET_LENGTH, NativeObservation, State, Value,
    access::{self, BoundAccess, MemoryKey},
    bv, checked_image, ebpf,
    image::Image,
    inputs, panic_detail, reg, with_initial,
};

#[path = "inference/demand.rs"]
mod demand;
pub use demand::{
    AppliedDemand, ByteBinding, BytePosition, ByteTerm, Demand, DemandQuery, DemandStep, Demands,
    DirectDemand, KeyRead, MapCell, NodeDemand, OperationDemand, Requirements, Selected,
    SourceObservation,
};
#[path = "inference/sites.rs"]
mod sites;
pub use sites::SiteAlternative;
#[path = "inference/advance.rs"]
mod advance;
#[path = "inference/continuations.rs"]
mod continuations;
#[path = "inference/declarations.rs"]
mod declarations;
pub use declarations::{Declarations, ModelId};
#[path = "inference/graph.rs"]
pub(super) mod graph;
#[path = "inference/history.rs"]
mod history;
#[path = "inference/locations.rs"]
mod locations;
pub use locations::{LocatedAccess, StackBinding, StackFrameId};
#[path = "inference/origins.rs"]
mod origins;
pub use origins::{ByteSource, ReadHistory};
#[path = "inference/prefix.rs"]
mod prefix;
pub use prefix::{InstructionPrefixTree, ObservationLeaf, PrefixBranch, PrefixNode, PrefixRoot};

#[path = "inference/references.rs"]
mod references;
pub use references::{InstanceRef, ObservationRef};
#[path = "inference/relations.rs"]
mod relations;
#[cfg(test)]
#[path = "inference/t01.rs"]
mod t01;
pub use super::native::{
    FactorChoice, InputOperand, LookupField, LookupOperand, NativeCandidate, NativeCase, NativeCut,
    NativeExit, NativeMemory, NativeRelation, NativeRequest, Phase, Profile, RegisterAccess,
    RegisterUse, Slot, VectorItem,
};
pub use crate::whole_model::helper::HelperRead;
pub use graph::{
    Address, Arm, BaseTask, Candidate, Decode, Edge, Migration, SailInstruction, SailInterface,
    Source, SourceGraph, SourceNodes,
};
use relations::Definitions;
pub(in crate::whole_model) use relations::Entities;
pub(super) use relations::suffix;
pub use relations::{
    BoundOperand, Expression, GlobalRelation, GlobalSymbol, InputRelation, OutputRelation,
};

// This ABI derives observations from the native trace and needs no slot pair.
type Evaluator<'a, 'b> = super::Evaluator<'a, 'b>;

pub type InstanceId = usize;
pub type ArrivalId = usize;

/// A single program's inference result. All references resolve in this forest.
pub struct Inference {
    pub graph: SourceGraph,
    pub forest: Forest,
    /// One nonempty tree per position with a confirmed occurrence.
    /// Static queries and open prefixes remain available independently.
    pub trees: BTreeMap<ObservationKey, ObservationTree>,
    /// Indices into Forest::pending, even when no observation was confirmed.
    pub pending: Vec<usize>,
    /// Terminal faults retain their own instance output and symbolic fields.
    pub faults: Vec<InstanceId>,
}

#[derive(Default)]
pub struct Forest {
    // An empty, uninitialized forest owns no references.
    pub(in crate::whole_model) scope: Option<usize>,
    pub program: LocalProgram,
    pub entry: Option<Arc<GlobalRelation>>,
    /// First segments reached from the single program entry, possibly after jumps.
    pub first_arrivals: BTreeSet<ArrivalId>,
    pub arrivals: Vec<Arrival>,
    pub instances: Vec<Instance>,
    reused: BTreeMap<InstanceId, InstanceId>,
    attempted: BTreeMap<InstanceId, FactorChoice>,
    pub pending: Vec<Pending>,
    pub(in crate::whole_model) targets: observation::Targets,
    /// Indexed by the shared request's [`Occurrence::reference`].
    pub helper_keys: BTreeMap<ObservationRef, Vec<Arc<HelperKeyProjection>>>,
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
    /// Number of completed steps before stopping at this arrival.
    pub steps: usize,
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
    /// Link or decode failure, including at instructions never reached.
    pub unresolved: Option<String>,
    pub relation: Option<Arc<NativeRelation>>,
    pub operands: OperandInterface,
}

/// Timing events for one static segment or independent control transfer.
/// These belong to preparation only. They are never inputs to a relation.
#[derive(Debug, Clone, Copy)]
pub enum PreparationEvent {
    Started {
        pc: Address,
        instructions: usize,
    },
    Executed {
        pc: Address,
        paths: usize,
        elapsed: std::time::Duration,
    },
    Extracted {
        pc: Address,
        exits: usize,
        elapsed: std::time::Duration,
    },
}

#[derive(Default)]
pub struct LocalProgram {
    /// Potential observation positions, including unvisited operations.
    /// This is the source of the static queries.
    pub sites: BTreeMap<ObservationKey, Vec<SiteAlternative>>,
    registered: bool,
    control: Option<&'static str>,
    positions: BTreeMap<FactorChoice, BytePosition>,
    pub demands: Arc<Demands>,
    pub control_observations: Vec<SourceObservation>,
    pub sources: BTreeMap<Address, SourceRelation>,
    pub migrations: BTreeMap<Address, LocalStep>,
}

/// A sequential composition of fixed Isla factors. The output of each
/// factor is the input state of the next, including inherited byte values.
pub struct SourceRelation {
    /// Registered in instruction and intra-instruction order before
    /// backward propagation. Each native alternative owns its own cut.
    pub observations: Vec<SourceObservation>,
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
    pub selectors: BTreeMap<Address, access::AccessRule>,
}

impl OperandInterface {
    fn instruction(
        instruction: SailInstruction,
        selector: Option<access::AccessRule>,
        relation: Option<&NativeRelation>,
        typed: bool,
    ) -> Self {
        let inputs = relation
            .into_iter()
            .flat_map(|relation| relation.cases.values())
            .flat_map(|case| case.inputs.iter().map(|&slot| case.input_operand(slot)))
            .chain(typed.then_some(InputOperand::Provenance))
            .collect();
        let selectors = selector
            .into_iter()
            .map(|rule| (instruction.pc, rule))
            .collect();
        Self { inputs, selectors }
    }

    fn source(factors: &[LocalStep]) -> Self {
        let mut operands = Self::default();
        let mut written = BTreeSet::new();
        if factors
            .iter()
            .any(|step| step.operands.inputs.contains(&InputOperand::Provenance))
        {
            operands.inputs.insert(InputOperand::Provenance);
        }
        for (index, factor) in factors.iter().enumerate() {
            operands.inputs.extend(
                factor
                    .operands
                    .inputs
                    .iter()
                    .copied()
                    .filter(|op| op.inherited(&written)),
            );
            operands.selectors.extend(
                factor
                    .operands
                    .selectors
                    .iter()
                    .map(|(&pc, &rule)| (pc, rule)),
            );
            let Some(next) = factors.get(index + 1) else {
                break;
            };
            // Only a write on every continuation to this next instruction
            // kills a live-in. A failing or terminating exit cannot reach it.
            let mut exits = factor
                .relation
                .iter()
                .flat_map(|r| r.cases.values())
                .flat_map(|case| case.exits.iter())
                .filter(|e| {
                    e.fault.is_none()
                        && e.disposition == Some(0)
                        && e.target == Some(next.instruction.pc)
                });
            let Some(first) = exits.next() else { continue };
            let mut definite: BTreeSet<_> = first.writes.keys().copied().collect();
            for exit in exits {
                definite.retain(|slot| exit.writes.contains_key(slot));
            }
            written.extend(definite);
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
            (memory.direction == access::Direction::Write).then_some((factor.choice, memory))
        })
    }
}

impl SourceRelation {
    fn prepare(&mut self, evaluator: &Evaluator<'_, '_>, notify: &mut dyn FnMut(PreparationEvent)) {
        if self
            .factors
            .iter()
            .any(|step| step.relation.is_some() || step.unresolved.is_some())
        {
            return;
        }
        let steps = self
            .factors
            .iter()
            .map(|s| s.instruction)
            .collect::<Vec<_>>();
        match NativeRelation::compile_block(
            evaluator,
            &steps,
            &self.operands.selectors,
            false,
            notify,
        ) {
            Ok(relations) => {
                for (step, relation) in self.factors.iter_mut().zip(relations) {
                    let instruction = step.instruction;
                    step.operands = OperandInterface::instruction(
                        instruction,
                        self.operands.selectors.get(&instruction.pc).copied(),
                        Some(&relation),
                        evaluator.abi.has_bindings(),
                    );
                    step.relation = Some(relation);
                }
            }
            Err(detail) => {
                for step in &mut self.factors {
                    step.unresolved = Some(detail.clone());
                }
            }
        }
        self.operands = OperandInterface::source(&self.factors);
    }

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
                        for observation in &native.candidates {
                            prefixes
                                .entry((
                                    observation.ordinal,
                                    case,
                                    observation.event,
                                    observation.hit,
                                ))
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
        Self::project_from(&self.factors, &self.operands, path)
    }

    fn project_from<'a>(
        factors: &'a [LocalStep],
        operands: &OperandInterface,
        path: &[FactorChoice],
    ) -> Option<SourceProjection<'a>> {
        if path.len() > factors.len() {
            return None;
        }
        let mut i = BTreeSet::new();
        if operands.inputs.contains(&InputOperand::Provenance) {
            i.insert(InputOperand::Provenance);
        }
        let mut provenance_from = None;
        let mut o: BTreeMap<Slot, FactorChoice> = BTreeMap::new();
        let mut p = Vec::new();
        for (index, (step, &choice)) in factors.iter().zip(path).enumerate() {
            if step.instruction.pc != choice.pc {
                return None;
            }
            let case = step.relation.as_ref()?.cases.get(&choice.case)?;
            let native = case.exits.get(choice.exit)?;
            if native.origin.parent != provenance_from {
                return None;
            }
            if let Some(next) = path.get(index + 1)
                && (native.fault.is_some()
                    || native.disposition != Some(0)
                    || native.target != Some(next.pc))
            {
                return None;
            }
            let mut bindings = BTreeMap::new();
            for &slot in native.operands.keys() {
                let input_operand = case.input_operand(slot);
                let producer = if let InputOperand::Lookup {
                    pointer: operand, ..
                } = input_operand
                {
                    let pointer_write = o.get(&operand.source).copied();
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
}

impl LocalStep {
    /// Every migration specializes the original formal frame, without arrivals.
    fn prepare(
        &mut self,
        conditional: bool,
        evaluator: &Evaluator<'_, '_>,
        notify: &mut dyn FnMut(PreparationEvent),
    ) {
        if self.relation.is_some() || self.unresolved.is_some() {
            return;
        }
        let pc = self.instruction.pc;
        let rule = self.operands.selectors.get(&pc).copied();
        let result =
            NativeRelation::compile(evaluator, self.instruction, conditional, rule, notify);
        match result {
            Ok(relation) => {
                self.operands = OperandInterface::instruction(
                    self.instruction,
                    rule,
                    Some(&relation),
                    evaluator.abi.has_bindings(),
                );
                self.relation = Some(relation);
            }
            Err(detail) => self.unresolved = Some(detail),
        }
    }
}

impl LocalProgram {
    /// Missing native results at any static position, including dead code,
    /// prevent the transition from graph inspection to forward inference.
    pub fn require_prepared(&self) -> Result<(), String> {
        let missing = self
            .sources
            .values()
            .flat_map(|s| &s.factors)
            .chain(self.migrations.values())
            .filter_map(|step| {
                let detail = match (&step.relation, &step.unresolved) {
                    (_, Some(detail)) => detail.as_str(),
                    (None, None) => "native relation unavailable",
                    (Some(_), None) => return None,
                };
                Some(format!(
                    "offset {} (pc {:#x}): {detail}",
                    step.instruction.file_offset, step.instruction.pc
                ))
            })
            .collect::<Vec<_>>();
        if missing.is_empty() {
            Ok(())
        } else {
            Err(format!(
                "incomplete local preparation:\n{}",
                missing.join("\n")
            ))
        }
    }

    fn prepare_all(
        &mut self,
        migrations: &BTreeMap<Address, Migration>,
        evaluator: &Evaluator<'_, '_>,
        notify: &mut dyn FnMut(PreparationEvent),
    ) {
        let workers = std::env::var("SAILSPAN_L2_WORKERS")
            .ok()
            .and_then(|n| n.parse().ok())
            .unwrap_or(1);
        self.prepare_workers(migrations, evaluator, workers, notify)
    }
    fn prepare_workers(
        &mut self,
        migrations: &BTreeMap<Address, Migration>,
        evaluator: &Evaluator<'_, '_>,
        workers: usize,
        notify: &mut dyn FnMut(PreparationEvent),
    ) {
        if self.registered {
            return;
        }
        let count = self.sources.len() + self.migrations.len();
        let workers = workers.clamp(1, 4).min(count.max(1));
        if workers == 1 {
            for source in self.sources.values_mut() {
                source.prepare(evaluator, notify);
            }
            for (&pc, step) in &mut self.migrations {
                let conditional = migrations[&pc].edges.iter().any(|e| e.arm == Arm::Taken);
                step.prepare(conditional, evaluator, notify);
            }
        } else {
            enum Job<'a> {
                Source(&'a mut SourceRelation),
                Migration(&'a mut LocalStep, bool),
            }
            let jobs =
                self.sources
                    .values_mut()
                    .map(Job::Source)
                    .chain(self.migrations.iter_mut().map(|(pc, s)| {
                        Job::Migration(s, migrations[pc].edges.iter().any(|e| e.arm == Arm::Taken))
                    }));
            let mut reports: Vec<Vec<_>> = (0..count).map(|_| Vec::new()).collect();
            let queue = std::sync::Mutex::new(jobs.zip(&mut reports));
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(|| {
                        loop {
                            let job = queue.lock().unwrap().next();
                            let Some((job, report)) = job else { break };
                            let mut push = |event| report.push(event);
                            match job {
                                Job::Source(s) => s.prepare(evaluator, &mut push),
                                Job::Migration(s, conditional) => {
                                    s.prepare(conditional, evaluator, &mut push)
                                }
                            }
                        }
                    });
                }
            });
            reports.into_iter().flatten().for_each(notify);
        }
        if !self.registered && self.require_prepared().is_ok() {
            (self.sites, self.positions) = sites::register(self, migrations, evaluator);
            self.register_observations(
                evaluator
                    .declarations
                    .checked()
                    .expect("checked architecture"),
            );
            self.control = evaluator.inference_interface.coordinate(evaluator.pc);
            self.registered = true;
        }
    }

    #[cfg(test)]
    fn compile(graph: &SourceGraph, evaluator: &Evaluator<'_, '_>) -> Result<Self, String> {
        let mut program = Self::compile_parts(&graph.sources, &graph.migrations, evaluator)?;
        program.prepare_all(&graph.migrations, evaluator, &mut |_| {});
        program.index_demands(graph, evaluator);
        Ok(program)
    }

    fn compile_parts(
        sources: &BTreeMap<Address, Source>,
        migrations: &BTreeMap<Address, Migration>,
        evaluator: &Evaluator<'_, '_>,
    ) -> Result<Self, String> {
        let selectors: BTreeMap<_, _> = sources
            .values()
            .flat_map(|s| &s.candidates)
            .filter_map(|c| Some((c.pc, c.access?)))
            .collect();
        let compile = |&instruction: &SailInstruction| {
            let pc = instruction.pc;
            let selector = selectors.get(&pc).copied();
            Ok(LocalStep {
                instruction,
                unresolved: None,
                relation: None,
                operands: OperandInterface::instruction(
                    instruction,
                    selector,
                    None,
                    evaluator.abi.has_bindings(),
                ),
            })
        };
        let sources = sources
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
                        observations: Vec::new(),
                        factors,
                        candidates: source.candidates.clone(),
                        exits: source.exits.clone(),
                        operands,
                    },
                ))
            })
            .collect::<Result<_, String>>()?;
        let migrations = migrations
            .iter()
            .map(|(&pc, migration)| Ok((pc, compile(&migration.instruction)?)))
            .collect::<Result<_, String>>()?;
        Ok(Self {
            sources,
            migrations,
            ..Default::default()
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
#[derive(Clone)]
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

pub type ObservationTree = observation::ObservationTree<ObservationRef>;

impl observation::Reference for ObservationRef {
    type Forest = usize;
    fn forest(self) -> usize {
        self.scope
    }
}

pub struct ObservationCase<'a> {
    pub occurrence: &'a Occurrence,
    pub history: Vec<ObservationRef>,
    pub migrations: Vec<&'a MigrationStep>,
    pub helper_keys: &'a [Arc<HelperKeyProjection>],
}

impl Occurrence {
    pub fn observation_key(&self) -> ObservationKey {
        ObservationKey {
            pc: self.pc,
            ordinal: self.ordinal,
            kind: self.event.kind,
        }
    }
}

impl Forest {
    /// Key reads from the same helper call, with each read's own guard and state.
    /// Any instance slot sharing the request resolves to the same projections.
    /// A valid slot without a key returns an empty slice. Invalid or foreign
    /// slots return `None`.
    pub fn helper_key_projections(
        &self,
        call: ObservationRef,
    ) -> Option<&[Arc<HelperKeyProjection>]> {
        let request = self.occurrence(call)?;
        Some(
            self.helper_keys
                .get(&request.reference)
                .map_or(&[], Vec::as_slice),
        )
    }

    pub fn observation(&self, reference: ObservationRef) -> Option<&NativeObservation> {
        Some(&self.occurrence(reference)?.event)
    }

    /// Each symbolic case represented by the same logical leaf.
    pub fn occurrence_cases(&self, leaf: ObservationRef) -> Option<Vec<ObservationCase<'_>>> {
        let leaf = self.occurrence(leaf)?;
        let arrival = self.instances[leaf.reference.instance].arrival;
        let site = leaf.observation_key();
        let mut cases = Vec::new();
        for &id in self.arrivals[arrival]
            .cases
            .iter()
            .flat_map(|case| &case.results)
        {
            for occurrence in &self.instances[id].observations {
                let reference = occurrence.reference;
                if id == reference.instance && occurrence.observation_key() == site {
                    cases.push(self.observation_case(reference)?);
                }
            }
        }
        Some(cases)
    }

    /// Resolve one of the references in [ObservationTree::matching_cases]
    /// at its own cutoff, without selecting other results of the arrival.
    pub fn observation_case(&self, reference: ObservationRef) -> Option<ObservationCase<'_>> {
        Some(ObservationCase {
            occurrence: self.occurrence(reference)?,
            history: self.history(reference)?,
            migrations: self.migration_history(reference)?,
            helper_keys: self.helper_key_projections(reference)?,
        })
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

    /// No confirmed occurrence gives None. This alone says nothing about
    /// whether an unexpanded path may reach the same operation.
    pub fn query_site(&self, site: ObservationKey) -> Option<ObservationTree> {
        self.query_where(|_, event| event.observation_key() == site)
    }

    pub fn pending_for(&self, site: ObservationKey) -> Vec<usize> {
        self.targets.pending_for(site)
    }

    pub fn unclassified(&self) -> &[usize] {
        &self.targets.unclassified
    }

    pub fn query(&self, kind: &str) -> Option<ObservationTree> {
        self.query_where(|_, o| o.event.kind == kind)
    }

    pub fn query_where(
        &self,
        mut select: impl FnMut(&Instance, &Occurrence) -> bool,
    ) -> Option<ObservationTree> {
        self.collect_trees(|n, o| select(n, o).then_some(()))
            .remove(&())
    }

    /// Only confirmed occurrences create trees, each with its first
    /// logical leaf. A shared event belongs to its canonical slot.
    pub fn input_trees(&self) -> BTreeMap<ObservationKey, ObservationTree> {
        self.collect_trees(|_, event| Some(event.observation_key()))
    }

    /// One tree per instruction with confirmed observations. Each leaf
    /// still identifies a site and a control history, so a helper's call,
    /// public key read and membership result retain separate cutoffs.
    /// Use history() on a case to recover the order of its events.
    pub fn instruction_trees(&self) -> BTreeMap<Address, ObservationTree> {
        self.collect_trees(|_, event| Some(event.pc))
    }

    pub(crate) fn tree_predecessor(&self, id: InstanceId) -> (ArrivalId, Option<InstanceId>) {
        let node = &self.instances[id];
        (
            node.arrival,
            node.predecessor.as_ref().map(|p| p.predecessor),
        )
    }

    fn collect_trees<K: Ord + Copy>(
        &self,
        mut select: impl FnMut(&Instance, &Occurrence) -> Option<K>,
    ) -> BTreeMap<K, ObservationTree> {
        let canonical = self
            .instances
            .iter()
            .enumerate()
            .flat_map(|(id, instance)| {
                instance.observations.iter().filter_map(move |o| {
                    (o.reference.instance == id).then_some((instance, o.as_ref()))
                })
            });
        observation::index(
            &(0..self.pending.len()).collect::<Vec<_>>(),
            canonical.filter_map(|(instance, o)| {
                Some((
                    select(instance, o)?,
                    o.observation_key(),
                    o.reference.instance,
                    o.reference,
                ))
            }),
            |id| self.tree_predecessor(id),
        )
    }

    pub fn history(&self, leaf: ObservationRef) -> Option<Vec<ObservationRef>> {
        let leaf = self.occurrence(leaf)?.reference;
        let mut history = Vec::new();
        let mut current = Some(leaf.instance);
        let mut remaining = self.instances.len();
        while let Some(id) = current {
            remaining = remaining.checked_sub(1)?;
            let node = self.instances.get(id)?;
            let count = if id == leaf.instance {
                leaf.event + 1
            } else {
                node.observations.len()
            };
            for observation in node.observations[..count].iter().rev() {
                if observation.reference.scope != leaf.scope {
                    return None;
                }
                history.push(observation.reference);
            }
            current = node.predecessor.as_ref().map(|inlet| inlet.predecessor);
        }
        history.reverse();
        Some(history)
    }
}

#[path = "inference/pipeline.rs"]
mod pipeline;
#[cfg(test)]
use pipeline::analyze_linked;
pub use pipeline::{
    ForwardInference, XdpPlan, XdpSources, analyze_xdp, infer, source_graph, with_sources,
    with_xdp_sources,
};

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

#[derive(Default)]
struct Histories {
    arrivals: HashMap<(usize, Address), ArrivalId>,
}

impl Histories {
    fn arrive(
        &mut self,
        arrivals: &mut Vec<Arrival>,
        first: &mut BTreeSet<ArrivalId>,
        history: usize,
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
    history: usize,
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
    OutputRelation::record_prefix(
        scope,
        definitions,
        input,
        &snapshot.checkpoint,
        &snapshot.state.entities,
        snapshot.state.provenance.as_ref(),
        Some((values, &[])),
    )
}

// Entry and exit definitions share one process-wide namespace. Only uniqueness
// matters here, so the counter need not synchronize any other memory.
pub(in crate::whole_model) fn fresh_scope() -> Result<usize, String> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .map_err(|_| "global symbol scopes exhausted".to_owned())
}

fn bind_exit<'a>(
    bindings: &mut LocalBindings,
    id: InstanceRef,
    entities: &Entities,
    input: &InputRelation,
    exit: LocalOutput<'a>,
    remaining: usize,
    sites: &BTreeMap<ObservationKey, Vec<SiteAlternative>>,
) -> Result<Evaluated<'a>, String> {
    let scope = fresh_scope()?;
    // A rejected sibling may already have published the request prefix.
    // Never reassign the identities of events shared with that prefix.
    for (event, allocation) in exit.allocations {
        bindings
            .definitions
            .scopes
            .entry(event)
            .or_insert(allocation);
    }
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
        } => (entities.snapshot(frame), checkpoint, provenance.as_deref()),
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
                        access::LogicalObject::MapValue { business_key, .. } => Some(business_key),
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
            let position = ObservationKey {
                pc: local.pc,
                ordinal: local.ordinal,
                kind: local.event.kind,
            };
            let (&site, _) = sites.get_key_value(&position).ok_or_else(|| {
                format!("native observation has no registered position: {position:?}")
            })?;
            let occurrence = Arc::new(Occurrence {
                reference: id.observation(observations.len()),
                pc: site.pc,
                ordinal: site.ordinal,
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
        let fields = observations
            .iter()
            .map(|occurrence| &occurrence.event)
            .chain(fault)
            .flat_map(|event| event.fields.values());
        OutputRelation::record_prefix(
            scope,
            &mut bindings.definitions,
            input,
            checkpoint,
            &state_values,
            provenance,
            Some((fields, &exit.accesses)),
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
            let relation = OutputRelation::record_prefix(
                scope,
                &mut bindings.definitions,
                input,
                &checkpoint,
                state_values,
                provenance,
                None::<(std::iter::Empty<&Value>, &[BoundAccess])>,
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
        remaining: remaining
            .checked_sub(exit.consumed_steps)
            .ok_or("Sail result exceeds this arrival's remaining step allowance")?,
        location,
    })
}

fn evaluate(
    graph: &SourceGraph,
    program: LocalProgram,
    execution: pipeline::Execution<'_, '_>,
) -> Result<Forest, String> {
    traverse::<true>(graph, program, execution)
}

fn traverse<const SHARE: bool>(
    graph: &SourceGraph,
    program: LocalProgram,
    execution: pipeline::Execution<'_, '_>,
) -> Result<Forest, String> {
    let pipeline::Execution {
        mut evaluator,
        initial,
        original,
        limits,
    } = execution;
    let entities = evaluator.inference_interface;
    let scope = fresh_scope()?;
    let global = Arc::new(GlobalRelation::initial(scope, original, &initial, entities));
    let mut forest = Forest {
        scope: Some(scope),
        program,
        entry: Some(Arc::clone(&global)),
        ..Forest::default()
    };
    match global.check(&Expression::Bool(true))? {
        SmtResult::Unsat => return Ok(forest.with_targets(graph)),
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
            return Ok(forest.with_targets(graph));
        }
        SmtResult::Sat => {}
    }
    let mut histories = Histories::default();
    let mut reuse = Continuations::default();
    let mut directions = Continuations::default();
    let root = WorkItem {
        pc: graph.entry,
        history: 0,
        state: initial,
        remaining: limits.max_steps,
        global,
        incoming: None,
        migrations: None,
    };
    forward::explore(root, limits.max_paths, |mut item, queue| {
        if !SHARE {
            reuse = Continuations::default();
            directions = Continuations::default();
        }
        entities.install(&mut item.state, &item.global, evaluator.shared)?;
        if let Some(migration) = graph.migrations.get(&item.pc) {
            item.migrate(
                queue,
                graph,
                migration,
                &mut forest,
                &mut evaluator,
                &mut directions,
            )
        } else {
            item.apply_source(
                queue,
                graph,
                &mut forest,
                &mut histories,
                &mut evaluator,
                &mut reuse,
            )
        }
    })?;
    Ok(forest.with_targets(graph))
}

fn select_edge(edges: &[Edge], target: Option<Address>, taken: Option<bool>) -> Option<Edge> {
    let target = target?;
    let arm = if edges.iter().any(|e| e.arm == Arm::Taken) {
        if taken? { Arm::Taken } else { Arm::Fallthrough }
    } else {
        Arm::Jump
    };
    let mut matches = edges
        .iter()
        .copied()
        .filter(|e| e.target == Some(target) && e.arm == arm);
    let edge = matches.next()?;
    matches.next().is_none().then_some(edge)
}

impl GlobalRelation {
    fn direction(&self) -> Option<bool> {
        match self.state.get("xdp_redirected")?.as_ref() {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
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
