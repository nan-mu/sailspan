//! Functionality of a single observed Isla call at equal incoming state.
//! Trace declarations introduce independent choices. Only symbols supplied by
//! the caller and their interpreted SMT expressions can determine a fork or
//! persistent result. See docs/ranked-determinacy.md for the induction.
use std::collections::{BTreeMap, HashSet};

use isla_lib::{
    bitvector::b129::B129,
    ir::UVal,
    smt::{
        Checkpoint, Event, Sym,
        smtlib::{Def, Exp},
    },
};
use serde::Serialize;

use super::{Frame, State, Value, reg};

#[derive(Debug, Serialize)]
pub struct TotalInitializer {
    pub common_input_symbols: usize,
    pub extension_events: usize,
}

#[derive(Debug, Serialize)]
pub struct Determinacy {
    pub total_initializer: TotalInitializer,
    /// Segment start -> executed PC -> number of checked feasible outcomes.
    pub segments: BTreeMap<u64, BTreeMap<u64, usize>>,
}

fn poison(value: &Value) -> bool {
    match value {
        Value::Poison => true,
        Value::Vector(items) | Value::List(items) => items.iter().any(poison),
        Value::Struct(fields) | Value::SymbolicCtor(_, fields) => fields.values().any(poison),
        Value::Ctor(_, body) => poison(body),
        _ => false,
    }
}

fn persistent(
    shared: &State,
    frame: &Frame,
    mut visit: impl FnMut(&str, &Value) -> Result<(), String>,
) -> Result<(), String> {
    for (&id, _) in frame.regs() {
        if let Some(value) = reg(frame, id) {
            visit(shared.symtab.to_str(id), value)?;
        }
    }
    for (&id, binding) in frame.lets() {
        if let UVal::Init(value) = binding {
            visit(shared.symtab.to_str(id), value)?;
        }
    }
    Ok(())
}

pub(super) fn state_symbols(shared: &State, frame: &Frame) -> Result<HashSet<Sym>, String> {
    let mut symbols = HashSet::new();
    persistent(shared, frame, |_, value| {
        symbols.extend(value.symbolic_variables());
        Ok(())
    })?;
    Ok(symbols)
}

// Congruence rules of the bitvector and extensional array theories. In
// particular an uninterpreted function application with no free arguments
// need not agree between independent model instances.
fn determined(term: &Exp<Sym>, common: &HashSet<Sym>) -> bool {
    use Exp::*;
    match term {
        Var(id) => common.contains(id),
        Bits(_) | Bits64(_) | Bool(_) | Enum(_) => true,
        Not(a) | Bvnot(a) | Bvneg(a) | Extract(_, _, a) | ZeroExtend(_, a) | SignExtend(_, a) => {
            determined(a, common)
        }
        Eq(a, b)
        | Neq(a, b)
        | And(a, b)
        | Or(a, b)
        | Bvand(a, b)
        | Bvor(a, b)
        | Bvxor(a, b)
        | Bvnand(a, b)
        | Bvnor(a, b)
        | Bvxnor(a, b)
        | Bvadd(a, b)
        | Bvsub(a, b)
        | Bvmul(a, b)
        | Bvudiv(a, b)
        | Bvsdiv(a, b)
        | Bvurem(a, b)
        | Bvsrem(a, b)
        | Bvsmod(a, b)
        | Bvult(a, b)
        | Bvslt(a, b)
        | Bvule(a, b)
        | Bvsle(a, b)
        | Bvuge(a, b)
        | Bvsge(a, b)
        | Bvugt(a, b)
        | Bvsgt(a, b)
        | Bvshl(a, b)
        | Bvlshr(a, b)
        | Bvashr(a, b)
        | Concat(a, b)
        | Select(a, b) => determined(a, common) && determined(b, common),
        Ite(a, b, c) | Store(a, b, c) => {
            determined(a, common) && determined(b, common) && determined(c, common)
        }
        Distinct(args) => args.iter().all(|arg| determined(arg, common)),
        _ => false,
    }
}

// Isla returns the exact checkpoint suffix newest first.
// Every use of a new symbol is private until its definition proves otherwise.
fn propagate(common: &mut HashSet<Sym>, suffix: &[&Event<B129>]) -> Result<(), String> {
    for &event in suffix.iter().rev() {
        match event {
            Event::Smt(Def::DeclareConst(id, _), ..) => {
                common.remove(id);
            }
            Event::Smt(Def::DefineConst(id, expr), ..) => {
                if determined(expr, common) {
                    common.insert(*id);
                } else {
                    common.remove(id);
                }
            }
            Event::Fork(_, guard, _, _) if !common.contains(guard) => {
                return Err(format!("private choice controls Isla fork v{guard}"));
            }
            Event::ReadReg(_, _, val) if poison(val) => {
                return Err("unrepresented value in Sail register read".into());
            }
            Event::Fork(..)
            | Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::Function { .. }
            | Event::Smt(Def::Assert(_) | Def::DefineEnum(..), ..) => {}
            _ => return Err(format!("unrepresented Isla event {event:?}")),
        }
    }
    Ok(())
}

pub(super) fn check(
    shared: &State,
    mut common: HashSet<Sym>,
    prefix: &[&Event<B129>],
    outcome: &[&Event<B129>],
    frame: &Frame,
) -> Result<(), String> {
    let n = outcome
        .len()
        .checked_sub(prefix.len())
        .ok_or("lost Isla prefix")?;
    let (suffix, ancestor) = outcome.split_at(n);
    if !ancestor
        .iter()
        .zip(prefix)
        .all(|(a, b)| std::ptr::eq(*a, *b))
    {
        return Err("unrelated Isla checkpoints".into());
    }
    propagate(&mut common, suffix)?;
    persistent(shared, frame, |field, value| {
        if poison(value) {
            return Err(format!("unrepresented value in {field}"));
        }
        if let Some(private) = value
            .symbolic_variables()
            .iter()
            .find(|s| !common.contains(s))
        {
            return Err(format!("private choice v{private} reaches {field}"));
        }
        Ok(())
    })
}

pub(super) fn initializer(
    shared: &State,
    common: HashSet<Sym>,
    input: &Checkpoint<B129>,
    output: &Checkpoint<B129>,
    frame: &Frame,
) -> Result<TotalInitializer, String> {
    use super::local::fresh_domains::{extends_sat, sat_prefix};
    let prefix = sat_prefix(input);
    let trace = output.trace().as_ref().ok_or("missing initializer trace")?;
    if !extends_sat(&prefix, trace) {
        return Err("initializer constraints do not extend every entry assignment".into());
    }
    let events = trace.to_vec();
    let evidence = TotalInitializer {
        common_input_symbols: common.len(),
        extension_events: events.len() - prefix.len(),
    };
    check(shared, common, &prefix, &events, frame)?;
    Ok(evidence)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        model::collect_model,
        whole_model::{
            Binding, InitialMode, Isa, Limits, image::Image, local::fresh_domains::sat_prefix,
            with_initial,
        },
    };
    use isla_lib::{
        executor::TaskState,
        smt::{self, Solver, smtlib::bits64},
    };

    // Run real Jib with a private uninitialized local. Two feasible paths can
    // return different literal states even when neither final value is symbolic.
    #[test]
    fn distinguishes_private_data_private_control_and_dead_choices() {
        let original = include_str!("../../model/ebpf-xdp.ir");
        let probes = r"
val zprivate_data : (%unit) -> %unit
fn zprivate_data(zu) {
  zchoice : %bv64;
  zr0 = zchoice;
  return = ();
  end;
}
val zprivate_control : (%unit) -> %unit
fn zprivate_control(zu) {
  zchoice : %bool;
  jump zchoice goto 4;
  zr0 = 0x0000000000000000;
  goto 5;
  zr0 = 0x0000000000000001;
  return = ();
  end;
}
val zdead_choice : (%unit) -> %unit
fn zdead_choice(zu) {
  zchoice : %bv64;
  zr0 = zchoice;
  zr0 = zxdp_len;
  return = ();
  end;
}
";
        let ir = original.replace("\nfiles ", &format!("\n{probes}\nfiles "));
        let binding = Binding::new(Isa::Ebpf, "store56".into());
        let image = Image::load_with_layout(
            include_bytes!("../../tests/fixtures/upstream_xdp/bpf.o"),
            &binding,
            None,
            None,
        )
        .unwrap();
        with_initial(
            &ir,
            &image,
            &binding,
            &Limits::default(),
            None,
            InitialMode::Ranked,
            |shared, _, _, _, state, _| {
                // A single successful initializer result on length zero cannot
                // cover the other assignments of the incoming packet length.
                let ctx = smt::Context::new(smt::Config::new());
                let mut restricted = Solver::from_checkpoint(&ctx, state.checkpoint().clone());
                let length_id = crate::model::name(shared, "xdp_len")?;
                let Some(Value::Symbolic(length)) = reg(&state.frame, length_id) else {
                    panic!("expected an unpinned packet length");
                };
                restricted.assert(Exp::Eq(
                    Box::new(Exp::Var(*length)),
                    Box::new(bits64(0, 64)),
                ));
                let child = smt::checkpoint(&mut restricted);
                let err = initializer(
                    shared,
                    state_symbols(shared, &state.frame)?,
                    state.checkpoint(),
                    &child,
                    &state.frame,
                )
                .unwrap_err();
                assert!(err.contains("every entry assignment"));
                let run = |func| {
                    collect_model(
                        shared,
                        &state.frame,
                        &TaskState::new(),
                        state.checkpoint().clone(),
                        func,
                        &[Value::Unit],
                        |outcome, solver| {
                            let (value, frame) = outcome?;
                            assert_eq!(value, Value::Unit);
                            check(
                                shared,
                                state_symbols(shared, &state.frame)?,
                                &sat_prefix(state.checkpoint()),
                                &solver.trace().to_vec(),
                                &frame,
                            )
                        },
                    )
                };
                let mut data = run("private_data")?;
                assert_eq!(data.len(), 1);
                assert!(data.pop().unwrap().unwrap_err().contains("reaches zr0"));
                let branches = run("private_control")?;
                assert_eq!(branches.len(), 2);
                for branch in branches {
                    assert!(branch.unwrap_err().contains("controls Isla fork"));
                }
                assert_eq!(run("dead_choice")?, vec![Ok(())]);
                Ok(())
            },
        )
        .unwrap();
    }
}
