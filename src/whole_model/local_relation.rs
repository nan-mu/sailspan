//! Formal register locations and ordered substitution of Isla bindings.
//! The producer selects the physical operands. An application binds only
//! those operands in its incoming frame and allocates fresh local symbols.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{Frame, Value, reg, storage};
use crate::relation;
use isla_lib::{
    bitvector::{BV, b129::B129},
    ir::{BitsSegment, Name},
    primop_util::i128_from_bits,
    smt::{
        Event, Solver, Sym,
        smtlib::{Def, Exp},
    },
    source_loc::SourceLoc,
};

/// One formal location in the Sail register ABI. Arrays describe storage
/// values before or after their guarded native Select/Store operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slot {
    pub register: Name,
    pub index: Option<usize>,
    pub width: u32,
    pub array: bool,
}

/// One direction of a native local relation. Every expression uses the
/// formal names and definitions of this direction, never a sibling's IDs.
pub trait LocalRelation {
    fn inputs(&self) -> &BTreeMap<Slot, Sym>;
    fn outputs(&self) -> &BTreeMap<Slot, Value>;
    fn definitions(&self) -> impl DoubleEndedIterator<Item = &Def>;

    /// P_o is interpreted in this exit's ordered Isla definitions.
    fn output_expression(&self, output: Slot) -> Option<Exp<Sym>> {
        relation::value_smt(self.outputs().get(&output)?).ok()
    }

    /// None means that this expression also depends on a private or
    /// unbound symbol. It is never treated as a constant in that case.
    fn free_inputs(&self, expression: &Exp<Sym>) -> Option<BTreeSet<Slot>> {
        let mut remaining = expression.variables();
        for definition in self.definitions().rev() {
            if let Def::DefineConst(symbol, expression) = definition
                && remaining.remove(symbol)
            {
                remaining.extend(expression.variables());
            }
        }
        let inputs = self
            .inputs()
            .iter()
            .filter_map(|(&slot, symbol)| remaining.remove(symbol).then_some(slot))
            .collect();
        remaining.is_empty().then_some(inputs)
    }
}

/// Append one native event in the arrival's namespace. A concretely
/// false guard removes this direction. Symbolic guards remain in the
/// solver for the ordinary reachability check. Register assignments to
/// the actual successor frame are committed separately at retirement.
pub(super) fn replay_event(
    event: &Event<B129>,
    values: &mut HashMap<Sym, Value>,
    solver: &mut Solver<B129>,
    frame: &mut Frame<'_>,
) -> Result<bool, String> {
    match event {
        Event::Smt(Def::DeclareConst(symbol, ty), _, loc) => {
            let fresh = solver.declare_const(ty.clone(), *loc);
            bind(values, *symbol, Value::Symbolic(fresh))?;
        }
        Event::Smt(Def::DefineConst(symbol, expr), _, loc) => {
            let value = evaluate(expr, values, solver, frame, *loc)?;
            bind(values, *symbol, value)?;
        }
        Event::Smt(Def::Assert(guard), _, loc) => {
            let guard = substitute(guard, values)?;
            if guard == Exp::Bool(false) {
                return Ok(false);
            }
            solver.add_with_location(Def::Assert(guard), *loc);
        }
        Event::Smt(Def::DefineEnum(name, size), ..) => {
            solver.get_enum(*name, *size);
        }
        Event::ReadReg(register, accessors, value) => solver.add_event(Event::ReadReg(
            *register,
            accessors.clone(),
            substitute_value(value, values)?,
        )),
        Event::WriteReg(register, accessors, value) => solver.add_event(Event::WriteReg(
            *register,
            accessors.clone(),
            substitute_value(value, values)?,
        )),
        Event::Fork(fork, condition, arm, loc) => {
            let id = match values.get(condition) {
                Some(Value::Symbolic(native)) => *native,
                Some(Value::Bool(b)) => solver.define_const(Exp::Bool(*b), *loc),
                _ => return Err("missing Boolean for an Isla fork".into()),
            };
            solver.add_event(Event::Fork(*fork, id, *arm, *loc));
        }
        Event::Function { .. } => solver.add_event(event.clone()),
        Event::ReadMem { .. } | Event::WriteMem { .. } => replay_memory(event, values, solver)?,
        _ => return Err("unsupported local Isla event".into()),
    }
    Ok(true)
}

fn bind(values: &mut HashMap<Sym, Value>, symbol: Sym, value: Value) -> Result<(), String> {
    if values.insert(symbol, value).is_some() {
        return Err("duplicate local Isla binding".into());
    }
    Ok(())
}

/// Rebind the request metadata in the same scope as its evaluated operands.
/// Select/Store have already supplied the data and new array, respectively.
/// Adding the native event to the solver trace does not invoke a callback.
fn replay_memory(
    event: &Event<B129>,
    bindings: &HashMap<Sym, Value>,
    solver: &mut Solver<B129>,
) -> Result<(), String> {
    let mut bound = event.clone();
    let (kind, address, data, tag) = match &mut bound {
        Event::ReadMem {
            read_kind,
            address,
            value,
            tag_value,
            ..
        } => (read_kind, address, value, tag_value),
        Event::WriteMem {
            write_kind,
            address,
            data,
            value,
            tag_value,
            ..
        } => {
            // WriteMem requires a name even when the callback's definition
            // reduces to a literal. Never introduce a free success choice.
            *value = match bindings.get(value) {
                Some(Value::Symbolic(symbol)) => *symbol,
                Some(Value::Bool(true)) => {
                    solver.define_const(Exp::Bool(true), SourceLoc::unknown())
                }
                _ => return Err("missing native store commit".into()),
            };
            (write_kind, address, data, tag_value)
        }
        _ => unreachable!("expected native memory event"),
    };
    for operand in [kind, address, data].into_iter().chain(tag.as_mut()) {
        *operand = substitute_value(operand, bindings)?;
    }
    solver.add_event(bound);
    Ok(())
}

/// Interpret the array operations of the fixed relation over the arrival's
/// Sail storage. Indices retain the relation's full width and current guard.
fn evaluate(
    expression: &Exp<Sym>,
    values: &HashMap<Sym, Value>,
    solver: &mut Solver<B129>,
    frame: &mut Frame<'_>,
    loc: SourceLoc,
) -> Result<Value, String> {
    let location = |array: &Exp<Sym>, index: &Exp<Sym>, solver: &mut Solver<B129>| {
        let Exp::Var(array) = array else {
            return Err("expected a named Isla storage operand".to_string());
        };
        let value = values.get(array).ok_or("missing Isla storage binding")?;
        let Value::Vector(bytes) = value else {
            return Err("Isla storage binding is not a Sail vector".into());
        };
        let index = match substitute(index, values)? {
            Exp::Bits64(bits) => Value::I128(i128::from(bits.lower_u64())),
            Exp::Bits(bits) => Value::I128(i128_from_bits(&bits)),
            Exp::Var(symbol) => Value::Symbolic(symbol),
            expr => Value::Symbolic(solver.define_const(expr, loc)),
        };
        if let Value::I128(i) = index
            && usize::try_from(i).ok().is_none_or(|i| i >= bytes.len())
        {
            return Err("Isla relation index outside its Sail vector".into());
        }
        Ok((value.clone(), index))
    };
    match expression {
        Exp::Select(array, index) => {
            let (value, index) = location(array, index, solver)?;
            storage::read(value, index, solver, loc).map_err(|error| error.to_string())
        }
        Exp::Store(array, index, byte) => {
            let (value, index) = location(array, index, solver)?;
            let byte = scalar(substitute(byte, values)?, solver, loc)?;
            storage::write(vec![value, index, byte], solver, frame, loc)
                .map_err(|error| error.to_string())
        }
        _ => scalar(substitute(expression, values)?, solver, loc),
    }
}

fn scalar(expr: Exp<Sym>, solver: &mut Solver<B129>, loc: SourceLoc) -> Result<Value, String> {
    Ok(match expr {
        Exp::Bits64(bits) => Value::Bits(B129::new(bits.lower_u64(), bits.len())),
        Exp::Bits(ref bits) if bits.len() <= 129 => {
            Value::Bits(wide_bits(bits).ok_or("invalid bitvector")?)
        }
        Exp::Bool(value) => Value::Bool(value),
        Exp::Var(native) => Value::Symbolic(native),
        expr => Value::Symbolic(solver.define_const(expr, loc)),
    })
}

impl Slot {
    pub(super) fn read<'f>(self, frame: &'f Frame<'_>) -> Result<&'f Value, String> {
        let value = reg(frame, self.register).ok_or("missing Sail relation input")?;
        self.select(value)
    }

    pub(super) fn select(self, value: &Value) -> Result<&Value, String> {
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

pub(super) fn substitute_value(
    value: &Value,
    bindings: &HashMap<Sym, Value>,
) -> Result<Value, String> {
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
