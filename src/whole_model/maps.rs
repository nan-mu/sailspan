use std::collections::BTreeMap;

use isla_lib::{
    bitvector::b129::B129,
    primop_util::smt_value,
    smt::{
        Solver, Sym,
        smtlib::{Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
};
use serde::{Deserialize, Serialize};

use super::{Binding, Frame, Inputs, State, Value, bv, name};
use crate::equivalence::Input;

const SLOTS: usize = 256;
const STRIDE: u64 = 8;

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum MapKind {
    Array,
    Hash,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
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
        (0..self.entries.min(SLOTS)).flat_map(move |i| {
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

    /// Present keys occupy the lower half of a 33-bit domain. Each empty
    /// slot has its own tag in the upper half, so distinctness only constrains
    /// the keys of simultaneously present slots.
    pub fn predicate(&self) -> String {
        if matches!(self.kind, MapKind::Array) || self.entries < 2 {
            return "true".into();
        }
        let tags = (0..self.entries.min(SLOTS))
            .map(|i| {
                format!(
                    "(ite (= {} #b1) (concat #b0 {}) (_ bv{} 33))",
                    present(i),
                    key(i),
                    (1u64 << 32) + i as u64
                )
            })
            .collect::<Vec<_>>();
        format!("(distinct {})", tags.join(" "))
    }

    pub(super) fn validate(&self, binding: &MapBinding) -> Result<(), String> {
        if self.entries == 0 || self.entries > SLOTS || !matches!(self.value_bytes, 4 | 8) {
            return Err(format!(
                "map contract requires 1–{} entries with 4 or 8 bytes per value",
                SLOTS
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

pub(super) fn init<'a>(
    shared: &State<'a>,
    frame: &mut Frame<'a>,
    solver: &mut Solver<B129>,
    binding: &Binding,
    contract: Option<&MapContract>,
    inputs: &Inputs,
    concrete: Option<&BTreeMap<String, u64>>,
    formal: bool,
) -> Result<(), String> {
    let pinned = |name: &str| concrete.and_then(|values| values.get(name)).copied();
    let map = contract.zip(binding.map.as_ref());
    let mut keys = vec![bv(0, 32); SLOTS];
    let mut values = vec![bv(0, 64); SLOTS];
    let mut presences = vec![bv(0, 1); SLOTS];
    if let Some((contract, binding)) = map {
        let sym = |key: &str| Exp::Var(inputs[key]);
        for i in 0..contract.entries {
            let val_name = value(i);
            values[i] = match pinned(&val_name) {
                Some(value) => bv(value, 64),
                None if contract.value_bytes == 4 => Value::Symbolic(solver.define_const(
                    Exp::ZeroExtend(32, Box::new(sym(&val_name))),
                    SourceLoc::unknown(),
                )),
                None => Value::Symbolic(inputs[&val_name]),
            };
            match contract.kind {
                MapKind::Array => {
                    keys[i] = bv(i as u64, 32);
                    presences[i] = bv(1, 1);
                }
                MapKind::Hash => {
                    keys[i] = match pinned(&key(i)) {
                        Some(value) => bv(value, 32),
                        None => Value::Symbolic(inputs[&key(i)]),
                    };
                    presences[i] = match pinned(&present(i)) {
                        Some(value) => bv(value, 1),
                        None => Value::Symbolic(inputs[&present(i)]),
                    };
                }
            }
        }
        if formal && matches!(contract.kind, MapKind::Hash) {
            let addresses = (0..contract.entries)
                .map(|i| hash_address(i, &keys[i], &presences[i]))
                .collect::<Result<Vec<_>, _>>()?;
            if addresses.len() > 1 {
                solver.assert(Exp::Distinct(addresses.clone()));
            }
            let loc = SourceLoc::unknown();
            let base = solver.declare_const(hash_index_type(), loc);
            let mut filled = base;
            for (i, address) in addresses.into_iter().enumerate() {
                let pointer = bits64(binding.values_base + i as u64 * STRIDE, 64);
                let address = Box::new(address);
                let original = Exp::Select(Box::new(Exp::Var(base)), address.clone());
                filled = solver.define_const(
                    Exp::Store(
                        Box::new(Exp::Var(filled)),
                        address,
                        Box::new(Exp::Bvxor(Box::new(original), Box::new(pointer))),
                    ),
                    loc,
                );
            }
            for (register, array) in [("xdp_hash_base", base), ("xdp_hash_filled", filled)] {
                frame
                    .regs_mut()
                    .assign(name(shared, register)?, Value::Symbolic(array), shared);
            }
        }
    }
    let registers = [
        ("xdp_last_map_ptr", bv(0, 64)),
        ("xdp_last_map_key", bv(0, 32)),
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

pub(super) fn hash_index_type() -> Ty {
    Ty::Array(Box::new(Ty::BitVec(33)), Box::new(Ty::BitVec(64)))
}

/// Present slots are indexed by their business key. An absent slot's unique
/// index lies in the other half of the domain and ignores its unused key.
pub(super) fn hash_address(slot: usize, key: &Value, present: &Value) -> Result<Exp<Sym>, String> {
    let loc = SourceLoc::unknown();
    let key = smt_value(key, loc).map_err(|err| err.to_string())?;
    let present = smt_value(present, loc).map_err(|err| err.to_string())?;
    let slot = bits64(slot as u64, 32);
    let present_mask = Exp::SignExtend(31, Box::new(present.clone()));
    let key_delta = Exp::Bvxor(Box::new(key), Box::new(slot.clone()));
    let payload = Exp::Bvxor(
        Box::new(slot),
        Box::new(Exp::Bvand(Box::new(key_delta), Box::new(present_mask))),
    );
    Ok(Exp::Concat(Box::new(present), Box::new(payload)))
}
