//! Distinguish the identity of an access from the lifetime of its storage.
use super::*;
use crate::relation::value_smt;
use crate::whole_model::{
    access::{Direction, ObjectId, PointerOrigin},
    as_u64,
};
use isla_lib::smt::smtlib::{Exp, bits64};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Ord, PartialOrd)]
pub struct StackFrameId {
    allocation: usize,
    creation: Option<usize>,
}

impl StackFrameId {
    pub fn is_entry(self) -> bool {
        self.creation.is_none()
    }
}

pub struct StackBinding<'a> {
    /// One allocation per entry. Its address may coincide in two forests.
    pub entry: &'a GlobalRelation,
    pub backing_top: &'a Value,
    /// Only a proven live frame has an identity. Two absent proofs say
    /// nothing about aliasing.
    pub frame: Result<StackFrameId, &'static str>,
    pub creation: Option<&'a MigrationStep>,
}

pub struct LocatedAccess<'a> {
    pub instance: InstanceRef,
    pub arrival: ArrivalId,
    pub index: usize,
    pub choice: FactorChoice,
    pub ordinal: usize,
    pub bound: &'a BoundAccess,
    pub native: &'a NativeExit,
    pub stack: Option<StackBinding<'a>>,
}

impl Forest {
    /// Resolve this access in its own occurrence, including a private
    /// operand which has no public observation.
    pub fn locate_access(&self, instance: InstanceRef, index: usize) -> Option<LocatedAccess<'_>> {
        let node = self.resolve_instance(instance)?;
        let bound = node.accesses.get(index)?;
        let choice = *node.factors.iter().find(|f| f.pc == bound.instruction)?;
        let source = self.program.sources.get(&node.source).or_else(|| {
            self.program.sources.values().find(|source| {
                source
                    .factors
                    .iter()
                    .any(|s| s.instruction.pc == node.source)
            })
        })?;
        let step = source
            .factors
            .iter()
            .find(|s| s.instruction.pc == choice.pc)?;
        let native = step
            .relation
            .as_ref()?
            .cases
            .get(&choice.case)?
            .exits
            .get(choice.exit)?;
        let ordinal = usize::from(bound.direction == Direction::LookupKey);
        let stack = self.stack_binding(node, bound);
        Some(LocatedAccess {
            instance,
            arrival: node.arrival,
            index,
            choice,
            ordinal,
            bound,
            native,
            stack,
        })
    }

    pub(super) fn stack_binding<'a>(
        &'a self,
        node: &'a Instance,
        bound: &'a BoundAccess,
    ) -> Option<StackBinding<'a>> {
        if bound.object != ObjectId::Stack {
            return None;
        }
        let entry = self.entry.as_deref()?;
        let owner = self.scope?;
        let top = entry.state.get("xdp_stack_top")?.as_ref();
        let state = &node.input.global.state;
        let mut binding = StackBinding {
            entry,
            backing_top: top,
            frame: Err("missing private frame lifetime"),
            creation: None,
        };
        let root = StackFrameId {
            allocation: owner,
            creation: None,
        };
        if matches!(bound.origin.as_ref(), PointerOrigin::EntryRegister(_))
            && entry.bindings().is_some()
        {
            // Typed eBPF admits only the entry frame in this execution profile.
            binding.frame = Ok(root);
            return Some(binding);
        }
        if !matches!(
            state.get("rv32_frame_known").map(Arc::as_ref),
            Some(Value::Bool(true))
        ) {
            return Some(binding);
        }
        let mut past = node.migrations.as_deref();
        let word = |g: &GlobalRelation, key: &str| g.state.get(key).and_then(|v| as_u64(v));
        let current = word(&node.input.global, "rv32_frame_return");
        while let Some(step) = past {
            past = step.previous.as_deref();
            let (Some(relation), Some(choice)) = (&step.relation, step.factor) else {
                continue;
            };
            let arm = relation.cases.get(&choice.case)?.exits.get(choice.exit)?;
            let access = arm.origin.declarations.checked().ok()?;
            let Some(link) = access.link else {
                return Some(binding);
            };
            if arm.frame_writes.get(&link) != Some(&Value::Bool(true)) {
                continue;
            }
            // A call without frame tracking cannot certify a lifetime.
            let after = &step.output.global;
            let target = word(after, "rv32_frame_return");
            if target.is_none() || target == Some(0) {
                return Some(binding);
            }
            if current == Some(0) {
                // A tracked return has restored the entry convention.
                binding.frame = Ok(root);
                return Some(binding);
            }
            if current != target || word(&step.input.global, "rv32_frame_return") != Some(0) {
                return Some(binding);
            }
            binding.creation = Some(step);
            let frame_top = state.get("rv32_frame_top")?;
            let PointerOrigin::Native {
                address,
                stack_pointer: Some(sp),
                ..
            } = bound.origin.as_ref()
            else {
                return Some(binding);
            };
            // A callee can access a caller's storage through an alias.
            // Only an interval in the callee's current reservation is
            // attributed to this creation.
            let start = value_smt(address).ok()?;
            let end = Exp::Bvadd(start.clone().into(), bits64(bound.width.into(), 64).into());
            let outside = Exp::Or(
                Exp::Bvult(
                    start.into(),
                    Exp::ZeroExtend(32, value_smt(sp).ok()?.into()).into(),
                )
                .into(),
                Exp::Bvugt(end.into(), value_smt(frame_top).ok()?.into()).into(),
            );
            if let Some(activation) = step.output.application
                && node.output.global.check(&outside).ok() == Some(SmtResult::Unsat)
            {
                binding.frame = Ok(StackFrameId {
                    allocation: owner,
                    creation: Some(activation),
                });
            }
            return Some(binding);
        }
        if current == Some(0) {
            binding.frame = Ok(root);
        }
        Some(binding)
    }
}
