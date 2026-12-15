//! Static observation roots. Each directly demanded input belongs to
//! one native alternative and one cut. The backward closure lives in
//! DemandQuery; a demand root never depends on a traversal budget.
use super::*;
use isla_lib::smt::Event;
use std::collections::HashSet;

#[derive(Debug)]
pub struct SourceObservation {
    pub site: ObservationKey,
    /// One definition per native prefix. LocalProgram::sites keeps the
    /// incoming edge alternatives for that prefix.
    pub direct: BTreeMap<FactorChoice, DirectDemand>,
    /// A static call or exit can have no completed formal prefix.
    /// This is different from an enabled constant operation.
    pub missing: Option<&'static str>,
}

#[derive(Debug)]
pub struct DirectDemand {
    pub candidate: usize,
    pub at: OperationDemand,
    /// The signature may refer to a successful dereference at another
    /// marker. Its guard is never asserted at the call site.
    pub key_read: KeyRead,
}

#[derive(Debug)]
pub enum KeyRead {
    NotApplicable,
    /// The actual unsuccessful branch ended before a successful read.
    StoppedBeforeRead {
        disposition: u8,
    },
    /// This local alternative is outside the established object binding.
    OutsideContract,
    /// No claim about successful or missing reads follows from this gap.
    Missing(&'static str),
    Read(Box<OperationDemand>),
}

#[derive(Debug)]
pub struct OperationDemand {
    pub(super) scope: usize,
    /// Identity in the owning NativeCase and cutoff in NativeExit::definitions.
    pub event: usize,
    pub prefix_definitions: usize,
    /// Names left after opening definitions within this instruction.
    /// Resolve them in the enclosing FactorChoice, not a sibling exit.
    pub free: HashSet<Sym>,
    /// Typed locations and byte requirements before this operation.
    pub inputs: Demand,
    pub read: u128,
    pub written: u128,
    /// Chronological index of the original memory operation, if backed
    /// by a storage vector. Derived context fields use the ABI instead.
    pub request: Option<usize>,
}

impl OperationDemand {
    pub(super) fn inject(&self, d: &mut Demand, selected: &mut Selected) {
        d.join(&self.inputs);
        selected.read |= self.read;
        selected.written |= self.written;
        selected.condition |= self.inputs.condition != Requirements::default();
    }

    pub fn definitions<'a>(&self, exit: &'a NativeExit) -> Option<NativeDefinitions<'a>> {
        if self.scope != exit.scope {
            return None;
        }
        exit.definition_prefix(self.prefix_definitions)
    }

    pub fn storage<'a>(&self, exit: &'a NativeExit) -> Option<NativeRequest<'a>> {
        if self.scope != exit.scope {
            return None;
        }
        let at = self.request?;
        exit.origin.memory_requests().find(|r| r.at == at)
    }
}

impl SourceObservation {
    fn collect(
        step: &LocalStep,
        site: ObservationKey,
        alternatives: &[SiteAlternative],
        access: &AccessTable,
        positions: &BTreeMap<FactorChoice, BytePosition>,
    ) -> Self {
        let mut direct = BTreeMap::new();
        let r = step.relation.as_deref().expect("prepared instruction");
        for a in alternatives {
            direct.entry(a.choice).or_insert_with(|| {
                let case = &r.cases[&a.choice.case];
                let exit = &case.exits[a.choice.exit];
                let op = Operation::new(
                    a.choice,
                    case,
                    exit,
                    access,
                    positions.get(&a.choice).copied(),
                );
                op.direct(case, a.candidate)
            });
        }
        Self {
            site,
            missing: direct
                .is_empty()
                .then_some("no enabled native observation prefix in this source"),
            direct,
        }
    }
}

impl LocalProgram {
    /// Iterate the ordered list within each source and retain any
    /// independently emitted control-operation roots.
    pub fn observations(&self) -> impl Iterator<Item = &SourceObservation> {
        self.sources
            .values()
            .flat_map(|s| &s.observations)
            .chain(&self.control_observations)
    }

    pub(in super::super) fn register_observations(&mut self, access: &AccessTable) {
        let for_step = |step: &LocalStep, output: &mut Vec<SourceObservation>| {
            let pc = step.instruction.pc;
            let start = ObservationKey {
                pc,
                ordinal: 0,
                kind: "",
            };
            for (&site, alts) in self
                .sites
                .range(start..)
                .take_while(|(key, _)| key.pc == pc)
            {
                output.push(SourceObservation::collect(
                    step,
                    site,
                    alts,
                    access,
                    &self.positions,
                ));
            }
        };
        for source in self.sources.values_mut() {
            for step in &source.factors {
                for_step(step, &mut source.observations);
            }
        }
        for jump in self.migrations.values() {
            for_step(jump, &mut self.control_observations);
        }
    }
}

impl NativeCase {
    /// The original marker and (for a lookup) the pointer that the
    /// environment actually assigned before publishing membership.
    pub(super) fn fields_at<'a>(
        &'a self,
        exit: &'a NativeExit,
        event: usize,
        lookup: bool,
        access: &AccessTable,
    ) -> impl Iterator<Item = &'a Value> {
        let mut payload = None;
        let mut pointer = None;
        for (&id, e) in exit.events.iter().zip(self.events(exit)) {
            if let Event::WriteReg(reg, _, v) = e {
                if lookup
                    && access.ports.role(*reg)
                        == Some(crate::whole_model::architecture::Port::Pointer)
                {
                    pointer = Some(v);
                }
                if id == event {
                    payload = Some(v);
                }
            }
            if id == event {
                break;
            }
        }
        payload.into_iter().chain(pointer)
    }
}
