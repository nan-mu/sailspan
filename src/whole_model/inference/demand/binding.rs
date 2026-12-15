//! Instantiate just the demanded expression references at each arrival.
//! Full native execution and the full incoming relation stay available.
use super::*;
use std::collections::HashSet;

pub struct AppliedDemand {
    pub owner: Address,
    /// Demanded ranges only. Actual bytes are borrowed from this entry.
    pub bytes: BTreeMap<BytePosition, ByteBinding>,
    /// Formal slot -> coordinate in this input's retained state.
    pub inputs: BTreeMap<Slot, &'static str>,
    /// Roots of the live equations in the actual incoming checkpoint.
    pub symbols: HashSet<GlobalSymbol>,
    /// A non-state formal (e.g. a private operand) is still resolved
    /// using its own original operand binding.
    pub operands: BTreeSet<InputOperand>,
    /// This arrival can have several results with different choices.
    pub selected: BTreeSet<FactorChoice>,
}

impl InputRelation {
    pub(in super::super) fn select_demands(
        self: Arc<Self>,
        owner: Address,
        demands: &Demands,
        entities: &Entities,
        exits: &[LocalOutput<'_>],
    ) -> Arc<Self> {
        let mut input = self;
        let actual = exits
            .iter()
            .flat_map(|x| x.factors.iter().chain(x.attempted_factor.iter()))
            .copied()
            .collect::<BTreeSet<_>>();
        let mut queries = BTreeMap::new();
        for (q, node) in demands.at(owner) {
            let mut selected = AppliedDemand {
                owner,
                bytes: BTreeMap::new(),
                inputs: BTreeMap::new(),
                operands: BTreeSet::new(),
                symbols: HashSet::new(),
                selected: actual
                    .iter()
                    .filter(|f| node.selected.contains_key(&f.pc))
                    .copied()
                    .collect(),
            };
            let channels = [
                &node.input.value,
                &node.input.address,
                &node.input.condition,
            ];
            for need in channels {
                if need.provenance && input.bindings().is_some() {
                    selected.operands.insert(InputOperand::Provenance);
                }
                for (&at, &mask) in &need.bytes {
                    selected.bind_byte(&input, entities, at, mask);
                }
                for &s in need.slots.keys() {
                    if selected.inputs.contains_key(&s) {
                        continue;
                    }
                    if let Some(label) = entities.coordinate(s.register)
                        && let Some(value) = input.global.state.get(label)
                        && let Ok(v) = s.select(value)
                    {
                        selected.inputs.insert(s, label);
                        for x in v.symbolic_variables() {
                            if let Some(&symbol) = input.mapping.get(&x) {
                                selected.symbols.insert(symbol);
                            }
                        }
                    }
                    for &operand in input.operands.keys().filter(|o| o.slot() == Some(s)) {
                        selected.operands.insert(operand);
                        if let Some(v) = input.operand_value(operand) {
                            for x in v.symbolic_variables() {
                                if let Some(&symbol) = input.mapping.get(&x) {
                                    selected.symbols.insert(symbol);
                                }
                            }
                        }
                    }
                }
            }
            queries.insert(q.site, selected);
        }
        Arc::make_mut(&mut input).demands = Arc::new(queries);
        input
    }

    pub fn demanded_value(&self, site: ObservationKey, slot: Slot) -> Option<&Value> {
        let binding = self.demands.get(&site)?;
        if let Some(label) = binding.inputs.get(&slot) {
            slot.select(self.global.state.get(label)?).ok()
        } else {
            self.operand_value(*binding.operands.iter().find(|o| o.slot() == Some(slot))?)
        }
    }
}

/// One actually selected native operation. An observation ends at its
/// own marker, even when its instruction continues to execute.
pub struct DemandStep<'a> {
    pub instance: InstanceRef,
    pub arrival: ArrivalId,
    pub input: &'a InputRelation,
    pub binding: &'a AppliedDemand,
    pub choice: FactorChoice,
    pub native: &'a NativeExit,
    pub selected: &'a Selected,
    pub direction: Option<&'a MigrationStep>,
    pub cutoff: Option<&'a NativeCandidate>,
}
impl<'a> DemandStep<'a> {
    pub fn definitions(&self) -> NativeDefinitions<'a> {
        match self.cutoff {
            Some(c) => self
                .native
                .definition_prefix(c.prefix_definitions)
                .expect("demand outside its native definition path"),
            None => self.native.definitions(),
        }
    }
}

impl Forest {
    /// Read the demand selections made in the original forward pass.
    /// Walk actual predecessors, including independent control steps.
    pub fn demand_history(&self, reference: ObservationRef) -> Option<Vec<DemandStep<'_>>> {
        let observation = self.occurrence(reference)?;
        let site = observation.observation_key();
        let query = self.program.demands.queries.get(&site)?;
        let mut cursor = Some(observation.reference.instance);
        let mut steps = Vec::new();
        while let Some(index) = cursor {
            let node = self.instances.get(index)?;
            let instance = self.instance_ref(index)?;
            let binding = node.input.demands.get(&site)?;
            let slice = &query.nodes.get(&binding.owner)?.selected;
            let factors = &self.program.sources.get(&binding.owner)?.factors;
            for &choice in binding.selected.iter().rev() {
                if index == observation.reference.instance && choice.pc > site.pc {
                    continue;
                }
                if !node.factors.contains(&choice) && self.attempted.get(&index) != Some(&choice) {
                    continue;
                }
                let step = factors.iter().find(|f| f.instruction.pc == choice.pc)?;
                let native = step
                    .relation
                    .as_ref()?
                    .cases
                    .get(&choice.case)?
                    .exits
                    .get(choice.exit)?;
                let cutoff = if index == observation.reference.instance && choice.pc == site.pc {
                    Some(
                        native
                            .candidates
                            .iter()
                            .find(|c| c.kind == site.kind && c.ordinal == site.ordinal)?,
                    )
                } else {
                    None
                };
                steps.push(DemandStep {
                    instance,
                    arrival: node.arrival,
                    input: &node.input,
                    binding,
                    choice,
                    native,
                    selected: slice.get(&choice.pc)?,
                    direction: None,
                    cutoff,
                });
            }
            let previous = node.predecessor.as_ref().map(|p| p.predecessor);
            let mut migration = node.migrations.as_deref();
            // The most recent incoming transfer lands on this source.
            // Earlier members of its jump chain land on another jump.
            // A previous source boundary ends the chain, independently
            // of how sharing or structural copies were allocated.
            let mut incoming = true;
            while let Some(step) = migration {
                if !incoming
                    && !step
                        .edge
                        .target
                        .is_some_and(|pc| self.program.migrations.contains_key(&pc))
                {
                    break;
                }
                incoming = false;
                migration = step.previous.as_deref();
                let Some(choice) = step.factor else {
                    break;
                };
                let binding = step.input.demands.get(&site)?;
                let selected = query.nodes.get(&binding.owner)?.selected.get(&choice.pc)?;
                let native = step
                    .relation
                    .as_ref()?
                    .cases
                    .get(&choice.case)?
                    .exits
                    .get(choice.exit)?;
                steps.push(DemandStep {
                    instance,
                    arrival: node.arrival,
                    input: &step.input,
                    binding,
                    choice,
                    native,
                    selected,
                    direction: Some(step),
                    cutoff: None,
                });
            }
            cursor = previous;
        }
        steps.reverse();
        Some(steps)
    }
}
