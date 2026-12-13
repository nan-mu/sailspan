//! Model ABI. No path scheduling, source traversal, history or tree construction.
use super::*;
use crate::relation::Inputs;
use crate::whole_model::{Binding, Isa, Limits, ebpf, rv32};
use inference::{NativeRelation, SailInstruction, SourceNodes};

pub(super) struct Machine<'ir, 'run> {
    pub engine: rv32::Engine<'run, 'ir>,
    pub formals: rv32::Formals<'ir>,
    initial: Frame<'ir>,
    lookup: Option<u64>,
}

pub(super) enum Abi<'ir, 'run> {
    Typed,
    Registers(Box<Machine<'ir, 'run>>),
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
                Self::Typed
            }
            Isa::Rv32 => {
                state.checkpoint =
                    rv32::checkpoint::entry(shared, inputs, &state.frame, state.checkpoint.clone());
                let engine = rv32::Engine {
                    shared,
                    image,
                    inputs,
                };
                let formals = rv32::Formals::new(&engine, &state.frame, state.checkpoint())?;
                Self::Registers(Box::new(Machine {
                    engine,
                    formals,
                    initial: unfreeze_frame(&freeze_frame(&state.frame)),
                    lookup: binding.lookup_target,
                }))
            }
        })
    }

    pub fn interface(&self) -> &'static inference::SailInterface {
        match self {
            Self::Typed => &inference::graph::XDP_INTERFACE,
            Self::Registers(_) => &rv32::INTERFACE,
        }
    }

    pub fn decode(&self, image: &Image, state: &MachineState<'ir>) -> Result<SourceNodes, String> {
        match self {
            Self::Typed => Ok(SourceNodes::decode(image)),
            Self::Registers(m) => {
                rv32::decode(&m.engine, &state.frame, state.checkpoint(), m.lookup)
            }
        }
    }

    pub fn selector(&self, word: u64) -> Option<ebpf::AccessRule> {
        match self {
            Self::Typed => ebpf::AccessRule::decode(word),
            Self::Registers(_) => None,
        }
    }

    pub fn has_bindings(&self) -> bool {
        matches!(self, Self::Typed)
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
            Self::Typed => Ok(()),
            Self::Registers(m) => m.engine.prepare_site(pc, frame),
        }
    }

    pub fn prepare_template(
        &self,
        step: SailInstruction,
        conditional: bool,
    ) -> Result<Arc<NativeRelation>, String> {
        match self {
            Self::Registers(m) => m.formals.compile(&m.engine, step, conditional),
            Self::Typed => Err("missing fixed Sail relation".into()),
        }
    }

    pub fn check_template_exit(
        &self,
        frame: &Frame,
        location: u64,
        redirected: bool,
        expected: Option<u64>,
    ) -> Result<(), String> {
        let Self::Registers(m) = self else {
            return Err("wrong native profile".into());
        };
        let step = m.engine.completed(frame, location, &[], None)?;
        if step.terminal
            || step.redirected != redirected
            || reg(frame, name(m.engine.shared, "xdp_pc")?).and_then(as_u64) != expected
        {
            return Err("local step disposition changed after binding".into());
        }
        Ok(())
    }
}
