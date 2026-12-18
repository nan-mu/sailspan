//! Model ABI. No path scheduling, source traversal, history or tree construction.
use super::*;
use crate::relation::Inputs;
use crate::whole_model::{Binding, Isa, Limits, ebpf, rv32};
use inference::NativeRelation;

pub(super) struct Machine<'ir, 'run> {
    pub engine: rv32::Engine<'run, 'ir>,
    pub formals: Formals<'ir>,
    initial: Frame<'ir>,
}

pub(super) enum Abi<'ir, 'run> {
    Typed(Box<Frame<'ir>>),
    Registers(Box<Machine<'ir, 'run>>),
}

pub(super) struct RegisterBank {
    pub observe: Name,
    pub gprs: BTreeMap<Name, usize>,
    pub dirty: Name,
}

impl<'ir, 'run> Abi<'ir, 'run> {
    pub fn link(
        image: &'run Image,
        binding: &Binding,
        limits: &Limits,
        shared: &'run State<'ir>,
        inputs: &'run Inputs,
        state: &mut MachineState<'ir>,
        access: &'run crate::whole_model::AccessTable,
    ) -> Result<Self, String> {
        Ok(match binding.isa {
            Isa::Ebpf => {
                state.provenance =
                    Some(ebpf::Registers::entry(image, binding, limits.map.as_ref()));
                Self::Typed(Box::new(unfreeze_frame(&freeze_frame(&state.frame))))
            }
            Isa::Rv32 => {
                state.checkpoint = rv32::checkpoint::entry(
                    shared,
                    inputs,
                    &mut state.frame,
                    state.checkpoint.clone(),
                )?;
                let engine = rv32::Engine {
                    shared,
                    image,
                    inputs,
                    access,
                };
                let formals = Formals::for_registers(&engine, &state.frame, state.checkpoint())?;
                Self::Registers(Box::new(Machine {
                    engine,
                    formals,
                    initial: unfreeze_frame(&freeze_frame(&state.frame)),
                }))
            }
        })
    }

    pub fn interface(&self) -> &'static inference::SailInterface {
        match self {
            Self::Typed(_) => &ebpf::INTERFACE,
            Self::Registers(_) => &rv32::INTERFACE,
        }
    }

    pub(super) fn roles(&self, access: &crate::whole_model::AccessTable) -> native::Roles {
        let gprs = access
            .gprs()
            .iter()
            .filter_map(|g| {
                let root = g.root?;
                let (register, index) = if self.has_bindings() {
                    (access.bank, Some(g.index))
                } else {
                    (root, None)
                };
                Some((
                    root,
                    native::Slot {
                        register,
                        index,
                        width: g.width,
                        array: false,
                    },
                ))
            })
            .collect();
        native::Roles {
            gprs,
            vector: access.ports.vector,
            load: access.ports.load,
            save: access.ports.save,
        }
    }

    pub fn bank(&self, access: &crate::whole_model::AccessTable) -> Option<RegisterBank> {
        self.has_bindings().then(|| RegisterBank {
            observe: access.observe,
            dirty: access.dirty,
            gprs: access
                .gprs()
                .iter()
                .filter_map(|g| Some((g.root?, g.index)))
                .collect(),
        })
    }

    pub fn has_bindings(&self) -> bool {
        matches!(self, Self::Typed(_))
    }

    /// Check the initialized hardware only for the actual preceding cut.
    pub fn accepts(
        &self,
        relation: &NativeRelation,
        frame: &Frame<'ir>,
        parent: Option<native::FactorChoice>,
    ) -> bool {
        let Self::Registers(m) = self else {
            return true;
        };
        let tlb = m
            .engine
            .shared
            .symtab
            .get(&isla_lib::zencode::encode("_TLB"));
        frame.memory().regions().is_empty()
            && crate::whole_model::continuation::same_lets(&m.initial, frame)
            && tlb.is_none_or(|key| reg(&m.initial, key) == reg(frame, key))
            && relation
                .cases
                .values()
                .flat_map(|case| &case.exits)
                .filter(|exit| exit.origin.parent == parent)
                .all(|exit| exit.accepts(&m.initial, frame))
    }

    pub fn select_site(&self, pc: u64, frame: &mut Frame<'ir>) -> Result<(), String> {
        match self {
            Self::Typed(_) => Ok(()),
            Self::Registers(m) => m.engine.prepare_site(pc, frame),
        }
    }

    pub fn projection<'t>(
        &self,
        shared: &State,
        frame: &Frame,
        out: Option<&Frame>,
        mut events: Vec<&'t Event<B129>>,
    ) -> Result<(inference::Profile, Vec<&'t Event<B129>>), String> {
        match self {
            Self::Typed(_) => {
                events.reverse();
                Ok((inference::Profile::default(), events))
            }
            Self::Registers(m) => {
                let after = out.ok_or("incomplete native return")?;
                let profile = m.formals.register_profile(shared, frame, after, &events)?;
                let events =
                    rv32::checkpoint::live_events(m.engine.access, events, out, &Inputs::new());
                Ok((profile, events))
            }
        }
    }
}
