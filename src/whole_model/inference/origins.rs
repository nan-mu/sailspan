//! Explain an existing read under its own prefix. The native value remains the
//! only read result. These references identify which earlier writes supplied it.
use isla_lib::smt::smtlib::{Exp, bits64};

use super::{
    Address, BoundAccess, Expression, Forest, GlobalRelation, InstanceId, InstanceRef, MemoryKey,
    ObservationRef, Value,
    ebpf::{Direction, LogicalObject},
};
use crate::relation::value_smt;

/// One actual read, including a private read made on a helper's behalf.
pub struct ReadHistory<'a> {
    pub key: MemoryKey,
    pub value: &'a Value,
    pub prefix: &'a GlobalRelation,
    pub entry: &'a GlobalRelation,
    pub stack: Option<super::StackBinding<'a>>,
    writes: Vec<(InstanceId, &'a BoundAccess, Option<super::StackFrameId>)>,
}

/// Evaluate in order under ReadHistory.prefix. The first matching write
/// supplies the requested byte. Entry applies only if every write misses.
pub enum ByteSource<'a> {
    Write {
        instance: InstanceId,
        access: &'a BoundAccess,
        byte: u8,
        matches: Expression,
    },
    Entry,
}

impl Forest {
    /// A request may have no successful key read, or several guarded ones.
    /// A non-stack read and its lookup are views of that same key read.
    pub fn read_history(&self, reference: ObservationRef) -> Option<Vec<ReadHistory<'_>>> {
        let observation = self.occurrence(reference)?;
        let reference = observation.reference;
        let history = |key: &MemoryKey, value, prefix| {
            self.read_before(
                reference.instance,
                observation.pc,
                key.clone(),
                value,
                prefix,
            )
        };
        if observation.event.kind == "helper_call" {
            return self
                .helper_key_projections(reference)?
                .iter()
                .map(|key| history(&key.read.key, &key.read.value, &key.relation.global))
                .collect();
        }
        if let Some(key) = &observation.helper_key {
            return Some(vec![history(
                &key.read.key,
                &key.read.value,
                &key.relation.global,
            )?]);
        }
        if !observation.event.kind.ends_with("_read") {
            return None;
        }
        Some(vec![history(
            observation.key.as_ref()?,
            observation.event.fields.get("value")?,
            &observation.relation.global,
        )?])
    }

    /// Inspect a completed path's operands, including private stack loads.
    /// This view is conditioned on the selected result of the segment.
    pub fn access_history(&self, instance: InstanceRef, index: usize) -> Option<ReadHistory<'_>> {
        let node = self.resolve_instance(instance)?;
        let access = node.accesses.get(index)?;
        if access.direction == Direction::Write {
            return None;
        }
        self.read_before(
            instance.index,
            access.instruction,
            access.memory_key()?,
            access.data.as_ref()?,
            &node.output.global,
        )
    }

    fn read_before<'a>(
        &'a self,
        instance: InstanceId,
        pc: Address,
        key: MemoryKey,
        value: &'a Value,
        prefix: &'a GlobalRelation,
    ) -> Option<ReadHistory<'a>> {
        let mut writes = Vec::new();
        let mut current = Some(instance);
        while let Some(id) = current {
            let node = &self.instances[id];
            // Within a straight-line segment PCs increase. A predecessor
            // reached through a back edge can have the very same PC.
            for access in node.accesses.iter().rev() {
                if (id != instance || access.instruction < pc)
                    && access.direction == Direction::Write
                {
                    let frame = self.stack_binding(node, access).and_then(|b| b.frame.ok());
                    writes.push((id, access, frame));
                }
            }
            current = node.predecessor.as_ref().map(|edge| edge.predecessor);
        }
        let node = self.instances.get(instance)?;
        let stack = node
            .accesses
            .iter()
            .find(|a| a.instruction == pc && a.direction != Direction::Write)
            .and_then(|a| self.stack_binding(node, a));
        Some(ReadHistory {
            key,
            stack,
            value,
            prefix,
            entry: self.entry.as_deref()?,
            writes,
        })
    }
}

impl<'a> ReadHistory<'a> {
    /// Byte zero is the low byte. Guards retain symbolic aliases, including
    /// equal business keys reached via different lookup calls. An accepted
    /// stack read cannot reach Entry unless the entry authorized those bytes.
    pub fn byte_sources(&self, index: u8) -> Result<Vec<ByteSource<'a>>, String> {
        if index >= self.key.width {
            return Err("byte outside read interval".into());
        }
        let offset = |start: &Value, byte: u8| -> Result<Expression, String> {
            Ok(Exp::Bvadd(
                Box::new(value_smt(start)?),
                Box::new(bits64(byte.into(), 64)),
            )
            .eval())
        };
        let address = offset(&self.key.start, index)?;
        let mut sources = Vec::new();
        let read_frame = if matches!(self.key.object, LogicalObject::Stack) {
            Some(
                self.stack
                    .as_ref()
                    .ok_or("stack read has no frame binding")?
                    .frame
                    .map_err(str::to_owned)?,
            )
        } else {
            None
        };
        for &(instance, access, write_frame) in &self.writes {
            let write = access.memory_key().ok_or("write without object binding")?;
            let same_object = match (&self.key.object, &write.object) {
                (
                    LogicalObject::MapValue {
                        id,
                        business_key: a,
                    },
                    LogicalObject::MapValue {
                        id: other,
                        business_key: b,
                    },
                ) if id == other => {
                    Exp::Eq(Box::new(value_smt(a)?), Box::new(value_smt(b)?)).eval()
                }
                (LogicalObject::Stack, LogicalObject::Stack) => {
                    if write_frame.is_none() {
                        return Err("cannot exclude a write without its frame binding".into());
                    }
                    if read_frame != write_frame {
                        continue;
                    }
                    Exp::Bool(true)
                }
                (a, b) if a == b => Exp::Bool(true),
                _ => continue,
            };
            for byte in 0..write.width {
                let same_byte = Exp::Eq(
                    Box::new(address.clone()),
                    Box::new(offset(&write.start, byte)?),
                );
                let matches = Exp::And(Box::new(same_object.clone()), Box::new(same_byte)).eval();
                if matches == Exp::Bool(false) {
                    continue;
                }
                let unconditional = matches == Exp::Bool(true);
                sources.push(ByteSource::Write {
                    instance,
                    access,
                    byte,
                    matches,
                });
                if unconditional {
                    return Ok(sources);
                }
            }
        }
        sources.push(ByteSource::Entry);
        Ok(sources)
    }
}
