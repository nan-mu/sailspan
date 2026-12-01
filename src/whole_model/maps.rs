use std::collections::BTreeMap;

use isla_lib::{
    smt::{
        Solver,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};
use serde::{Deserialize, Serialize};

use super::{Binding, Frame, Inputs, State, Value, bv, name};
use crate::equivalence::Input;

const SLOTS: usize = 256;
const HASH_SLOTS: usize = 4;
const STRIDE: u64 = 8;

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MapKind {
    Array,
    Hash,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MapContract {
    pub id: u64,
    pub kind: MapKind,
    pub entries: usize,
    pub value_bytes: u32,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MapBinding {
    pub symbol: Option<String>,
    pub handle: u64,
    pub values_base: u64,
}

fn key(i: usize) -> String {
    format!("map_key_{i}")
}
fn present(i: usize) -> String {
    format!("map_present_{i}")
}
fn value(i: usize) -> String {
    format!("map_value_{i}")
}

impl MapContract {
    pub(super) fn inputs(&self) -> impl Iterator<Item = Input> {
        let hash = matches!(self.kind, MapKind::Hash);
        let bytes = self.value_bytes.min(8);
        (0..self.entries.min(self.capacity())).flat_map(move |i| {
            let value = Input {
                name: value(i),
                width: bytes * 8,
            };
            let hash_inputs = hash.then(|| {
                [
                    Input {
                        name: key(i),
                        width: 32,
                    },
                    Input {
                        name: present(i),
                        width: 1,
                    },
                ]
            });
            std::iter::once(value).chain(hash_inputs.into_iter().flatten())
        })
    }

    fn distinct_pairs(&self) -> impl Iterator<Item = (usize, usize)> {
        let entries = if matches!(self.kind, MapKind::Hash) {
            self.entries.min(HASH_SLOTS)
        } else {
            0
        };
        (0..entries).flat_map(move |i| (i + 1..entries).map(move |j| (i, j)))
    }

    /// The map representation permits at most one present slot for any key.
    pub fn predicate(&self) -> String {
        let terms: Vec<_> = self
            .distinct_pairs()
            .map(|(i, j)| {
                format!(
                    "(=> (and (= {} #b1) (= {} #b1)) (distinct {} {}))",
                    present(i),
                    present(j),
                    key(i),
                    key(j)
                )
            })
            .collect();
        if terms.is_empty() {
            "true".into()
        } else {
            format!("(and {})", terms.join(" "))
        }
    }

    fn capacity(&self) -> usize {
        match self.kind {
            MapKind::Array => SLOTS,
            MapKind::Hash => HASH_SLOTS,
        }
    }

    pub(super) fn validate(&self, binding: &MapBinding) -> Result<(), String> {
        if self.entries == 0 || self.entries > self.capacity() || !matches!(self.value_bytes, 4 | 8)
        {
            return Err(format!(
                "map contract requires 1–{} entries with 4 or 8 bytes per value",
                self.capacity()
            ));
        }
        if binding.handle == 0
            || binding.values_base == 0
            || !binding.values_base.is_multiple_of(STRIDE)
        {
            return Err(
                "map handle and value base must be nonzero and the value base aligned".into(),
            );
        }
        Ok(())
    }

    pub(super) fn value_range(&self, binding: &MapBinding) -> Result<(u64, u64), String> {
        let end = binding
            .values_base
            .checked_add((self.entries as u64) * STRIDE)
            .ok_or("map values end overflows")?;
        Ok((binding.values_base, end))
    }
}

fn eq(lhs: Exp<isla_lib::smt::Sym>, rhs: Exp<isla_lib::smt::Sym>) -> Exp<isla_lib::smt::Sym> {
    Exp::Eq(Box::new(lhs), Box::new(rhs))
}

pub(super) fn init<'a>(
    shared: &State<'a>,
    frame: &mut Frame<'a>,
    solver: &mut Solver<isla_lib::bitvector::b129::B129>,
    binding: &Binding,
    contract: Option<&MapContract>,
    inputs: &Inputs,
    concrete: Option<&BTreeMap<String, u64>>,
) -> Result<(), String> {
    let map = contract.zip(binding.map.as_ref());
    let mut keys = vec![bv(0, 32); SLOTS];
    let mut values = vec![bv(0, 64); SLOTS];
    let mut presences = vec![Value::Bool(false); SLOTS];
    if let Some((contract, _)) = map {
        let sym = |key: &str| Exp::Var(inputs[key]);
        let slot_present = |i| eq(sym(&present(i)), bits64(1, 1));
        for (i, j) in contract.distinct_pairs() {
            solver.assert(Exp::Or(
                Box::new(Exp::Not(Box::new(Exp::And(
                    Box::new(slot_present(i)),
                    Box::new(slot_present(j)),
                )))),
                Box::new(Exp::Not(Box::new(eq(sym(&key(i)), sym(&key(j)))))),
            ));
        }
        for i in 0..contract.entries {
            let val_name = value(i);
            values[i] = match concrete {
                Some(fixed) => bv(fixed[&val_name], 64),
                None if contract.value_bytes == 4 => Value::Symbolic(solver.define_const(
                    Exp::ZeroExtend(32, Box::new(sym(&val_name))),
                    SourceLoc::unknown(),
                )),
                None => Value::Symbolic(inputs[&val_name]),
            };
            match contract.kind {
                MapKind::Array => {
                    keys[i] = bv(i as u64, 32);
                    presences[i] = Value::Bool(true);
                }
                MapKind::Hash => {
                    keys[i] = match concrete {
                        Some(fixed) => bv(fixed[&key(i)], 32),
                        None => Value::Symbolic(inputs[&key(i)]),
                    };
                    presences[i] = match concrete {
                        Some(fixed) => Value::Bool(fixed[&present(i)] != 0),
                        None => Value::Symbolic(
                            solver.define_const(slot_present(i), SourceLoc::unknown()),
                        ),
                    };
                }
            }
        }
    }
    let registers = [
        (
            "xdp_map_entries",
            bv(map.map_or(0, |(c, _)| c.entries as u64), 32),
        ),
        (
            "xdp_map_is_array",
            Value::Bool(map.is_some_and(|(c, _)| matches!(c.kind, MapKind::Array))),
        ),
        ("xdp_map_base", bv(map.map_or(0, |(_, b)| b.handle), 64)),
        (
            "xdp_map_values_base",
            bv(map.map_or(0, |(_, b)| b.values_base), 64),
        ),
        ("xdp_map_id", bv(map.map_or(0, |(c, _)| c.id), 64)),
        (
            "xdp_map_value_width",
            bv(map.map_or(0, |(c, _)| u64::from(c.value_bytes)), 8),
        ),
        (
            "xdp_lookup_target",
            bv(binding.lookup_target.unwrap_or(0), 64),
        ),
        ("xdp_map_keys", Value::Vector(keys)),
        ("xdp_map_values", Value::Vector(values)),
        ("xdp_map_present", Value::Vector(presences)),
    ];
    for (ident, value) in registers {
        match name(shared, ident) {
            Ok(reg) => frame.regs_mut().assign(reg, value, shared),
            Err(_) if contract.is_none() && binding.lookup_target.is_none() => {}
            Err(err) => return Err(err),
        }
    }
    Ok(())
}
