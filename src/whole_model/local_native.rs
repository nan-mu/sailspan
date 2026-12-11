//! Isla relations over a formal XDP frame, independent of any arrival.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use isla_lib::{
    bitvector::BV,
    executor::{freeze_frame, unfreeze_frame},
    ir::BitsSegment,
    smt::{
        Sym,
        smtlib::{Def, Exp, Ty},
    },
};

use super::*;

/// One scalar component in the Sail register ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slot {
    pub register: Name,
    pub index: Option<usize>,
    pub width: u32,
}

/// A direction of a fixed Isla relation. Expressions refer to formal inputs
/// and to definitions in this exit, in definition order.
pub struct NativeExit {
    pub definitions: Vec<Def>,
    pub writes: BTreeMap<Slot, Value>,
    pub target: Option<u64>,
    pub taken: Option<bool>,
    pub fault: Option<String>,
    events: Vec<usize>,
    frame_writes: BTreeMap<Name, Value>,
}

pub struct NativeRelation {
    pub inputs: BTreeMap<Slot, Sym>,
    pub exits: Vec<NativeExit>,
    events: Vec<Event<B129>>,
    shared_prefixes: BTreeSet<usize>,
}

impl NativeRelation {
    pub(super) fn supports(word: u64) -> bool {
        let opcode = word as u8;
        matches!(opcode & 7, 4 | 7)
            || (matches!(opcode & 7, 5 | 6) && opcode != 0x85)
            || opcode == 0x18
    }

    pub(super) fn compile<'a>(
        shared: &State<'a>,
        template: &Frame<'a>,
        task: &TaskState<B129>,
        address: u64,
        arguments: &[Value],
    ) -> Result<Arc<Self>, String> {
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::new(&ctx);
        let mut frame = unfreeze_frame(&freeze_frame(template));
        let gprs = name(shared, "xdp_regs")?;
        let dirty = name(shared, "ebpf_dirty_gprs")?;
        let pc = name(shared, "xdp_pc")?;
        let mut inputs = BTreeMap::new();
        let mut declare = |register, index, width| {
            let symbol = solver.declare_const(Ty::BitVec(width), SourceLoc::unknown());
            inputs.insert(
                Slot {
                    register,
                    index,
                    width,
                },
                symbol,
            );
            Value::Symbolic(symbol)
        };
        let formal_gprs = Value::Vector((0..11).map(|i| declare(gprs, Some(i), 64)).collect());
        let formal_dirty = declare(dirty, None, 16);
        frame.regs_mut().assign(pc, bv(address, 64), shared);
        frame.regs_mut().assign(gprs, formal_gprs.clone(), shared);
        frame.regs_mut().assign(dirty, formal_dirty.clone(), shared);
        let start = smt::checkpoint(&mut solver);
        let mut trace_events = Vec::new();
        let mut event_ids = HashMap::new();
        let mut retained = Vec::new();

        let exits = collect_model(
            shared,
            &frame,
            task,
            start.clone(),
            "xdp_step",
            arguments,
            |outcome, solver| -> Result<NativeExit, String> {
                let end = smt::checkpoint(solver);
                let trace = inference::suffix(&start, &end)?;
                let taken = crate::model::comparison_taken_in(shared, trace.iter().copied());
                let mut definitions = Vec::new();
                let mut registers = BTreeSet::new();
                let mut events = Vec::new();
                for &event in trace.iter().rev() {
                    match event {
                        Event::Smt(definition, ..) => definitions.push(definition.clone()),
                        Event::WriteReg(register, ..) => {
                            registers.insert(*register);
                        }
                        Event::Function { name, .. }
                            if matches!(
                                shared.symtab.to_str(*name),
                                "zfinish_jmp_cmp" | "zjump_by_off16"
                            ) => {}
                        Event::ReadMem { .. } | Event::WriteMem { .. } => {
                            return Err("unexpected native memory event in typed XDP step".into());
                        }
                        _ => continue,
                    }
                    let id = *event_ids
                        .entry(event as *const Event<B129>)
                        .or_insert_with(|| {
                            let id = trace_events.len();
                            trace_events.push(event.clone());
                            id
                        });
                    events.push(id);
                }
                retained.push(end);

                let mut writes = BTreeMap::new();
                let mut frame_writes = BTreeMap::new();
                let mut target = None;
                let fault = match outcome {
                    Ok((Value::Unit, after)) => {
                        target = reg(&after, pc).and_then(as_u64);
                        for register in registers {
                            let value =
                                reg(&after, register).ok_or("missing written Sail register")?;
                            frame_writes.insert(register, value.clone());
                        }
                        for (&slot, &symbol) in &inputs {
                            let value = slot.read(&after)?;
                            if *value != Value::Symbolic(symbol) {
                                writes.insert(slot, value.clone());
                            }
                        }
                        after.get_exception().map(|(value, loc)| {
                            format!("model exception at {loc}: {}", value.to_string(shared))
                        })
                    }
                    Ok(_) => Some("xdp_step did not return unit".into()),
                    Err(detail) => Some(detail),
                };
                Ok(NativeExit {
                    definitions,
                    writes,
                    target,
                    taken,
                    fault,
                    events,
                    frame_writes,
                })
            },
        )?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        let mut shared_prefixes = BTreeSet::new();
        for (index, exit) in exits.iter().enumerate() {
            for sibling in &exits[..index] {
                if let Some((&id, _)) = exit
                    .events
                    .iter()
                    .zip(&sibling.events)
                    .take_while(|(left, right)| left == right)
                    .last()
                {
                    shared_prefixes.insert(id);
                }
            }
        }
        Ok(Arc::new(Self {
            inputs,
            exits,
            events: trace_events,
            shared_prefixes,
        }))
    }

    pub(super) fn apply<'a, T>(
        &self,
        shared: &State<'a>,
        input: &Frame<'a>,
        checkpoint: &Checkpoint<B129>,
        mut consume: impl FnMut(Result<(Value, Frame<'a>), String>, &mut Solver<B129>) -> T,
    ) -> Result<Vec<T>, String> {
        let bindings = self
            .inputs
            .iter()
            .map(|(&slot, &symbol)| Ok((symbol, slot.read(input)?.clone())))
            .collect::<Result<HashMap<_, _>, String>>()?;
        let input = freeze_frame(input);
        let mut results = Vec::new();
        let mut prefixes = HashMap::new();
        for exit in &self.exits {
            let (skip, start, mut values) = exit
                .events
                .iter()
                .enumerate()
                .rev()
                .find_map(|(index, id)| {
                    prefixes.get(id).map(
                        |(checkpoint, values): &(Checkpoint<B129>, HashMap<Sym, Value>)| {
                            (index + 1, checkpoint.clone(), values.clone())
                        },
                    )
                })
                .unwrap_or_else(|| (0, checkpoint.clone(), bindings.clone()));
            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, start);
            for &id in &exit.events[skip..] {
                let event = &self.events[id];
                match event {
                    Event::Smt(Def::DeclareConst(symbol, ty), _, loc) => {
                        let fresh = solver.declare_const(ty.clone(), *loc);
                        values.insert(*symbol, Value::Symbolic(fresh));
                    }
                    Event::Smt(Def::DefineConst(symbol, expr), _, loc) => {
                        let expr = substitute(expr, &values)?;
                        let value = match expr {
                            Exp::Bits64(bits) => {
                                Value::Bits(B129::new(bits.lower_u64(), bits.len()))
                            }
                            Exp::Bits(ref bits) if bits.len() <= 129 => {
                                Value::Bits(wide_bits(bits).ok_or("invalid bitvector")?)
                            }
                            Exp::Bool(value) => Value::Bool(value),
                            Exp::Var(native) => Value::Symbolic(native),
                            expr => Value::Symbolic(solver.define_const(expr, *loc)),
                        };
                        values.insert(*symbol, value);
                    }
                    Event::Smt(Def::Assert(guard), _, loc) => {
                        solver.add_with_location(Def::Assert(substitute(guard, &values)?), *loc);
                    }
                    Event::Smt(Def::DefineEnum(..), ..) => {}
                    Event::Smt(Def::DeclareFun(..), ..) => {
                        return Err("unexpected function declaration in fixed XDP relation".into());
                    }
                    Event::WriteReg(register, accessors, value) => {
                        solver.add_event(Event::WriteReg(
                            *register,
                            accessors.clone(),
                            substitute_value(value, &values)?,
                        ))
                    }
                    Event::Function { .. } => solver.add_event(event.clone()),
                    _ => unreachable!(),
                }
                if self.shared_prefixes.contains(&id) {
                    prefixes.insert(id, (smt::checkpoint(&mut solver), values.clone()));
                }
            }
            let outcome = if let Some(detail) = &exit.fault {
                Err(detail.clone())
            } else {
                let mut frame = unfreeze_frame(&input);
                for (&register, value) in &exit.frame_writes {
                    frame
                        .regs_mut()
                        .assign(register, substitute_value(value, &values)?, shared);
                }
                Ok((Value::Unit, frame))
            };
            results.push(consume(outcome, &mut solver));
        }
        Ok(results)
    }
}

impl Slot {
    fn read<'f>(self, frame: &'f Frame<'_>) -> Result<&'f Value, String> {
        let value = reg(frame, self.register).ok_or("missing Sail relation input")?;
        match self.index {
            None => Ok(value),
            Some(index) => match value {
                Value::Vector(values) => values
                    .get(index)
                    .ok_or("short Sail relation input vector".into()),
                _ => Err("Sail relation input is not a vector".into()),
            },
        }
    }
}

fn substitute(expression: &Exp<Sym>, values: &HashMap<Sym, Value>) -> Result<Exp<Sym>, String> {
    let mut result = expression.map_var(&mut |symbol: &Sym| {
        relation::value_smt(
            values
                .get(symbol)
                .ok_or_else(|| format!("unbound local variable {symbol}"))?,
        )
    })?;
    result.modify(&mut |term| match term {
        Exp::Bvadd(left, right) | Exp::Bvsub(left, right) => {
            let (Some(left), Some(right)) = (literal(left), literal(right)) else {
                return;
            };
            let value = if matches!(term, Exp::Bvadd(..)) {
                left + right
            } else {
                left - right
            };
            *term = relation::value_smt(&Value::Bits(value)).expect("concrete bitvector");
        }
        Exp::Concat(left, right) => {
            if let Some(value) = literal(left).and_then(|left| left.append(literal(right)?)) {
                *term = relation::value_smt(&Value::Bits(value)).expect("concrete bitvector");
            }
        }
        Exp::Extract(..) | Exp::ZeroExtend(..) | Exp::SignExtend(..) => {
            *term = std::mem::replace(term, Exp::Bool(false)).eval();
        }
        _ => {}
    });
    Ok(result.eval())
}

fn literal(expression: &Exp<Sym>) -> Option<B129> {
    match expression {
        Exp::Bits64(bits) => Some(B129::new(bits.lower_u64(), bits.len())),
        Exp::Bits(bits) => wide_bits(bits),
        _ => None,
    }
}

fn wide_bits(bits: &[bool]) -> Option<B129> {
    let mut encoded = String::from("#b");
    encoded.extend(bits.iter().rev().map(|&bit| if bit { '1' } else { '0' }));
    B129::from_str(&encoded)
}

fn substitute_value(value: &Value, bindings: &HashMap<Sym, Value>) -> Result<Value, String> {
    Ok(match value {
        Value::Symbolic(symbol) => bindings
            .get(symbol)
            .cloned()
            .ok_or_else(|| format!("unbound local variable {symbol}"))?,
        Value::Vector(values) => Value::Vector(
            values
                .iter()
                .map(|value| substitute_value(value, bindings))
                .collect::<Result<_, _>>()?,
        ),
        Value::List(values) => Value::List(
            values
                .iter()
                .map(|value| substitute_value(value, bindings))
                .collect::<Result<_, _>>()?,
        ),
        Value::Struct(fields) => Value::Struct(
            fields
                .iter()
                .map(|(&field, value)| Ok((field, substitute_value(value, bindings)?)))
                .collect::<Result<_, String>>()?,
        ),
        Value::Ctor(ctor, body) => Value::Ctor(*ctor, Box::new(substitute_value(body, bindings)?)),
        Value::MixedBits(segments) => {
            let mut parts = Vec::new();
            for segment in segments {
                match substitute_value(&Value::from(segment), bindings)? {
                    Value::Symbolic(symbol) => parts.push(BitsSegment::Symbolic(symbol)),
                    Value::Bits(bits) => parts.push(BitsSegment::Concrete(bits)),
                    Value::MixedBits(more) => parts.extend(more),
                    _ => return Err("invalid bitvector binding".into()),
                }
            }
            Value::MixedBits(parts)
        }
        Value::SymbolicCtor(..) => return Err("symbolic constructor in fixed XDP relation".into()),
        value => value.clone(),
    })
}
