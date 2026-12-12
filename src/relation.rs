//! Preserve the local SMT relation produced by one Isla execution path.
use std::collections::BTreeMap;

use isla_lib::{
    bitvector::{BV, b129::B129},
    ir::{BitsSegment, SharedState, Val},
    primop_util::smt_value,
    simplify::{WriteOpts, write_bits, write_events_with_opts},
    smt::{
        Event, Solver, Sym,
        smtlib::{Def, Exp},
    },
    source_loc::SourceLoc,
    zencode,
};
use serde::Serialize;

pub type Inputs = BTreeMap<String, Sym>;

#[derive(Debug, Clone, Serialize)]
pub struct Relation {
    /// Standalone SMT-LIB declarations and definitions scoped to this path.
    pub smtlib: String,
    /// Boolean SMT-LIB term, to be asserted after loading smtlib.
    pub predicate: String,
    pub inputs: BTreeMap<String, String>,
    pub registers: BTreeMap<String, String>,
    /// Latest array version when the local memory backend is in use.
    pub memory: Option<String>,
    pub accesses: Vec<Access>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum Access {
    Read {
        instruction_id: Option<i64>,
        address: String,
        bytes: u32,
        value: String,
    },
    Write {
        instruction_id: Option<i64>,
        address: String,
        bytes: u32,
        value: String,
        success: String,
    },
}

pub(crate) fn value_smt(value: &Val<B129>) -> Result<Exp<Sym>, String> {
    if let Val::MixedBits(parts) = value {
        return parts
            .iter()
            .map(|p| value_smt(&Val::from(p)))
            .reduce(|a, b| Ok(Exp::Concat(Box::new(a?), Box::new(b?))))
            .ok_or("empty mixed bitvector")?;
    }
    smt_value(value, SourceLoc::unknown()).map_err(|e| e.to_string())
}

pub fn value_expr(value: &Val<B129>) -> Result<String, String> {
    match value {
        Val::Symbolic(sym) => Ok(format!("v{sym}")),
        Val::Bool(b) => Ok(b.to_string()),
        Val::Bits(bits) if bits.len() != 0 => {
            let mut buf = Vec::new();
            write_bits(&mut buf, &bits.to_vec()).map_err(|e| e.to_string())?;
            String::from_utf8(buf).map_err(|e| e.to_string())
        }
        Val::I64(i) => Ok(format!("#x{:016x}", *i as u64)),
        Val::I128(i) => Ok(format!("#x{:032x}", *i as u128)),
        Val::MixedBits(parts) => parts
            .iter()
            .map(|p| match p {
                BitsSegment::Symbolic(sym) => Ok(format!("v{sym}")),
                BitsSegment::Concrete(b) => value_expr(&Val::Bits(*b)),
            })
            .reduce(|hi, lo| Ok(format!("(concat {} {})", hi?, lo?)))
            .ok_or("empty mixed bitvector")?,
        _ => Err(format!("expected a scalar SMT value, got {value:?}")),
    }
}

pub fn capture(
    shared: &SharedState<B129>,
    solver: &Solver<B129>,
    inputs: &Inputs,
    outputs: &BTreeMap<String, Val<B129>>,
) -> Result<Relation, String> {
    let mut instruction_id = None;
    let mut accesses = Vec::new();
    let mut definitions = Vec::new();
    let mut smtlib = String::new();
    let local = shared.symtab.get(crate::model::memory::LOCAL);
    let mut memory = local.and_then(|_| inputs.get("memory").copied());
    for event in solver.trace().to_vec().into_iter().rev() {
        match event {
            // Isla's SMT-only writer omits algebraic datatype declarations.
            Event::Smt(Def::DefineEnum(name, size), ..) => {
                let members = shared
                    .type_info
                    .enums
                    .get(name)
                    .ok_or("missing model enumeration")?;
                if members.len() != *size {
                    return Err("model enumeration size mismatch".into());
                }
                let quoted = |name| format!("|{}|", zencode::decode(shared.symtab.to_str(name)));
                let constructors = members
                    .iter()
                    .map(|&m| format!("({})", quoted(m)))
                    .collect::<Vec<_>>()
                    .join(" ");
                smtlib.push_str(&format!(
                    "(declare-datatype {} ({}))\n",
                    quoted(*name),
                    constructors
                ));
            }
            Event::Smt(..) => definitions.push(event.clone()),
            Event::Instr(Val::I64(id)) => instruction_id = Some(*id),
            Event::WriteReg(id, path, Val::Symbolic(version))
                if Some(*id) == local && path.is_empty() =>
            {
                memory = Some(*version);
            }
            Event::ReadMem {
                address,
                bytes,
                value,
                ..
            } => accesses.push(Access::Read {
                instruction_id,
                address: value_expr(address)?,
                bytes: *bytes,
                value: value_expr(value)?,
            }),
            Event::WriteMem {
                address,
                bytes,
                value,
                data,
                ..
            } => accesses.push(Access::Write {
                instruction_id,
                address: value_expr(address)?,
                bytes: *bytes,
                value: value_expr(data)?,
                success: format!("v{value}"),
            }),
            _ => {}
        }
    }
    let mut buf = Vec::new();
    write_events_with_opts(&mut buf, &definitions, shared, &WriteOpts::smtlib())
        .map_err(|e| e.to_string())?;
    let mut conditions = Vec::new();
    let commands = String::from_utf8(buf).map_err(|e| e.to_string())?;
    for line in commands.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if let Some(expr) = line
            .strip_prefix("(assert ")
            .and_then(|s| s.strip_suffix(')'))
        {
            conditions.push(expr);
        } else if let Some(body) = line.strip_prefix("(define-const ") {
            // Use the standard nullary function form for an SMT constant.
            let (name, rest) = body
                .split_once(' ')
                .ok_or("malformed Isla constant definition")?;
            smtlib.push_str(&format!("(define-fun {name} () {rest}\n"));
        } else {
            smtlib.push_str(&line.replacen("(declare_fun ", "(declare-fun ", 1));
            smtlib.push('\n');
        }
    }
    let predicate = match conditions.as_slice() {
        [] => "true".into(),
        [single] => single.to_string(),
        _ => format!("(and {})", conditions.join(" ")),
    };
    let mut registers = outputs
        .iter()
        .map(|(name, v)| Ok((name.clone(), value_expr(v)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let memory = registers
        .remove("memory")
        .or_else(|| memory.map(|v| format!("v{v}")));
    Ok(Relation {
        smtlib,
        predicate,
        inputs: inputs
            .iter()
            .map(|(name, v)| (name.clone(), format!("v{v}")))
            .collect(),
        registers,
        memory,
        accesses,
    })
}

#[cfg(test)]
#[path = "relation/tests.rs"]
pub(crate) mod tests;
