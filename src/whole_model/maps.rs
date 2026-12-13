use std::collections::BTreeMap;

use isla_lib::{
    bitvector::b129::B129,
    primop_util::smt_value,
    smt::{
        SmtResult, Solver, Sym,
        smtlib::{Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
};
use serde::{Deserialize, Serialize};

use super::Input;
use super::{Binding, Frame, Inputs, Isa, State, Value, as_u64, bv, name};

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

    /// All consumers use the same tagged address. A present entry has
    /// tag 1 and its business key. A missing entry has tag 0 and its
    /// original slot number, so a known hole cannot affect any lookup.
    pub(super) fn constrain_hash(
        &self,
        solver: &mut Solver<B129>,
        input: impl Fn(&str, u32) -> Value,
    ) -> Result<Vec<(usize, Exp<Sym>)>, String> {
        let mut active = Vec::new();
        if self.kind == MapKind::Hash {
            for i in 0..self.entries {
                let bit = input(&present(i), 1);
                if as_u64(&bit) != Some(0) {
                    active.push((i, hash_address(i, &input(&key(i), 32), &bit)?));
                }
            }
        }
        if active.len() > 1 {
            solver.assert(Exp::Distinct(
                active.iter().map(|(_, tag)| tag.clone()).collect(),
            ));
        }
        Ok(active)
    }

    pub(super) fn validate_shape(&self) -> Result<(), String> {
        if self.entries == 0 || self.entries > SLOTS || !matches!(self.value_bytes, 4 | 8) {
            return Err(format!(
                "map contract requires 1–{} entries with 4 or 8 bytes per value",
                SLOTS
            ));
        }
        Ok(())
    }

    pub(super) fn validate(&self, binding: &MapBinding) -> Result<(), String> {
        self.validate_shape()?;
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
) -> Result<(), String> {
    let pinned = |name: &str| concrete.and_then(|values| values.get(name)).copied();
    let ebpf = matches!(binding.isa, Isa::Ebpf);
    let map = contract.zip(binding.map.as_ref());
    let mut keys = vec![bv(0, 32); SLOTS];
    let mut values = vec![bv(0, 64); SLOTS];
    let mut presences = vec![bv(0, 1); SLOTS];
    if let Some((contract, binding)) = map {
        let input = |name: &str, width| match pinned(name) {
            Some(value) => bv(value, width),
            None => Value::Symbolic(inputs[name]),
        };
        for i in 0..contract.entries {
            let val_name = value(i);
            values[i] = match pinned(&val_name) {
                Some(value) => bv(value, 64),
                None if contract.value_bytes == 4 => Value::Symbolic(solver.define_const(
                    Exp::ZeroExtend(32, Box::new(Exp::Var(inputs[&val_name]))),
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
                    keys[i] = input(&key(i), 32);
                    presences[i] = input(&present(i), 1);
                }
            }
        }
        let addresses = contract.constrain_hash(solver, input)?;
        if addresses.len() > 1 {
            match solver.check_sat(SourceLoc::unknown()) {
                SmtResult::Sat => (),
                SmtResult::Unsat => return Err("inconsistent initial hash map".into()),
                SmtResult::Unknown => return Err("could not establish hash map consistency".into()),
            }
        }
        if ebpf && matches!(contract.kind, MapKind::Hash) {
            let loc = SourceLoc::unknown();
            let base = solver.declare_const(hash_index_type(), loc);
            let mut filled = base;
            for (i, address) in addresses {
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
fn hash_address(slot: usize, key: &Value, present: &Value) -> Result<Exp<Sym>, String> {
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
