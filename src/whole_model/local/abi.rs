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
    ) -> Result<Self, String> {
        Ok(match binding.isa {
            Isa::Ebpf => {
                state.provenance =
                    Some(ebpf::Registers::entry(image, binding, limits.map.as_ref()));
                Self::Typed(Box::new(unfreeze_frame(&freeze_frame(&state.frame))))
            }
            Isa::Rv32 => {
                state.checkpoint =
                    rv32::checkpoint::entry(shared, inputs, &state.frame, state.checkpoint.clone());
                let engine = rv32::Engine {
                    shared,
                    image,
                    inputs,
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

    pub(super) fn roles(&self, shared: &State) -> Result<native::Roles, String> {
        let mut gprs = BTreeMap::new();
        match self {
            Self::Typed(_) => {
                let register = name(shared, "xdp_regs")?;
                for index in 0..=10 {
                    gprs.insert(
                        name(shared, &format!("r{index}"))?,
                        native::Slot {
                            register,
                            index: Some(index),
                            width: 64,
                            array: false,
                        },
                    );
                }
            }
            Self::Registers(_) => {
                for index in 1..=31 {
                    let register = name(shared, &format!("x{index}"))?;
                    gprs.insert(
                        register,
                        native::Slot {
                            register,
                            index: None,
                            width: 32,
                            array: false,
                        },
                    );
                }
            }
        }
        Ok(native::Roles {
            gprs,
            vector: name(shared, "sailspan_vector_item")?,
            load: shared.symtab.get("zload_ebpf_state"),
            save: shared.symtab.get("zsave_ebpf_state"),
        })
    }

    pub fn requires_live_markers(&self) -> bool {
        matches!(self, Self::Registers(_))
    }

    pub fn bank(&self, shared: &State) -> Result<Option<RegisterBank>, String> {
        if !self.has_bindings() {
            return Ok(None);
        }
        Ok(Some(RegisterBank {
            observe: name(shared, "ebpf_observe_gprs")?,
            dirty: name(shared, "ebpf_dirty_gprs")?,
            gprs: (0..11)
                .map(|index| Ok((name(shared, &format!("r{index}"))?, index)))
                .collect::<Result<_, String>>()?,
        }))
    }

    pub fn has_bindings(&self) -> bool {
        matches!(self, Self::Typed(_))
    }

    /// Specialization and lazy native initialization are model properties.
    /// They never justify rejecting an arrival outside that profile.
    pub fn accepts(&self, relation: &NativeRelation, frame: &Frame<'ir>) -> bool {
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
                if after.get_exception().is_some()
                    || step::status(shared, after)? != 0
                    || m.engine.check_markers(after, 0, &[], None)?.is_some()
                {
                    return Err("requires live action".into());
                }
                let profile = m.formals.register_profile(shared, frame, after, &events)?;
                let events = rv32::checkpoint::live_events(shared, events, out, &Inputs::new());
                Ok((profile, events))
            }
        }
    }

    pub fn check_template_exit(&self, frame: &Frame, location: u64) -> Result<(), String> {
        if let Self::Registers(m) = self
            && m.engine
                .check_markers(frame, location, &[], None)?
                .is_some()
        {
            return Err("unaccounted live request in native template".into());
        }
        Ok(())
    }
}
