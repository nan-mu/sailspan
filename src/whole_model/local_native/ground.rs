//! A closed assertion can disqualify a local arm before paying to
//! restore the whole incoming solver. The auxiliary solver contains
//! closed definitions only. No path assertion is ever added to it.
use super::*;
use isla_lib::{
    bitvector::b129::B129,
    smt::{
        self, Event, SmtResult, Solver,
        smtlib::{Def, Exp},
    },
};
use std::cell::OnceCell;

#[derive(Clone, Copy)]
enum Action {
    Keep,
    Stop,
    Refuted,
    Define(Sym, Option<Sym>),
}

pub(super) struct Prefix<'a> {
    context: &'a OnceCell<smt::Context>,
    solver: Option<Solver<'a, B129>>,
    bindings: &'a HashMap<Sym, Value>,
    // An interned event ID includes every preceding event of this
    // case. A new application or a different parent gets an empty memo.
    memo: HashMap<usize, Action>,
}

impl<'a> Prefix<'a> {
    pub(super) fn new(
        context: &'a OnceCell<smt::Context>,
        bindings: &'a HashMap<Sym, Value>,
    ) -> Self {
        Self {
            context,
            bindings,
            solver: None,
            memo: HashMap::new(),
        }
    }

    fn solver(&mut self) -> &mut Solver<'a, B129> {
        self.solver.get_or_insert_with(|| {
            Solver::new(
                self.context
                    .get_or_init(|| smt::Context::new(smt::Config::new())),
            )
        })
    }

    /// Some returns the exact index of a refuted native guard. All
    /// failures to prove a contradiction leave ordinary replay in charge.
    pub(super) fn refuted(&mut self, exit: &NativeExit, events: &[Event<B129>]) -> Option<usize> {
        self.scan(&exit.events, exit.first_marker, events)
    }

    fn scan(
        &mut self,
        path: &[usize],
        cut: Option<usize>,
        events: &[Event<B129>],
    ) -> Option<usize> {
        let mut local = HashMap::new();
        for &id in path {
            if Some(id) == cut {
                break;
            }
            let action = if let Some(&seen) = self.memo.get(&id) {
                seen
            } else {
                let result = self.step(&events[id], &local);
                self.memo.insert(id, result);
                result
            };
            match action {
                Action::Define(sym, value) => {
                    if self.bindings.contains_key(&sym) || local.insert(sym, value).is_some() {
                        break;
                    }
                }
                Action::Keep => (),
                Action::Stop => break,
                Action::Refuted => return Some(id),
            }
        }
        None
    }

    fn step(&mut self, event: &Event<B129>, local: &HashMap<Sym, Option<Sym>>) -> Action {
        let defined = |x: &Sym| local.contains_key(x) || self.bindings.contains_key(x);
        match event {
            Event::Smt(Def::DefineConst(id, e), _, loc) => match closed(e, self.bindings, local) {
                Ok(x) => Action::Define(*id, Some(self.solver().define_const(x, *loc))),
                Err(Gap::Open) => Action::Define(*id, None),
                Err(Gap::Unsupported) => Action::Stop,
            },
            Event::Smt(Def::Assert(e), _, loc) => match closed(e, self.bindings, local) {
                Ok(x) => match self.solver().check_sat_with(&x, *loc) {
                    SmtResult::Unsat => Action::Refuted,
                    SmtResult::Unknown => Action::Stop,
                    SmtResult::Sat => Action::Keep,
                },
                Err(Gap::Open) => Action::Keep,
                Err(Gap::Unsupported) => Action::Stop,
            },
            Event::Fork(_, x, ..) if defined(x) => Action::Keep,
            Event::Function { .. } => Action::Keep,
            Event::ReadReg(_, _, v) | Event::WriteReg(_, _, v)
                if v.symbolic_variables().iter().all(defined) =>
            {
                Action::Keep
            }
            _ => Action::Stop,
        }
    }
}

enum Gap {
    Open,
    Unsupported,
}

fn closed(
    e: &Exp<Sym>,
    bindings: &HashMap<Sym, Value>,
    local: &HashMap<Sym, Option<Sym>>,
) -> Result<Exp<Sym>, Gap> {
    // Reject array accesses, functions, enums and non-BV theories,
    // including if an earlier argument is already open.
    if !total(e) {
        return Err(Gap::Unsupported);
    }
    let mut open = false;
    let mapped = e.map_var(&mut |x| {
        if let Some(Some(name)) = local.get(x) {
            return Ok(Exp::Var(*name));
        }
        match bindings.get(x) {
            Some(v @ (Value::Bits(_) | Value::Bool(_))) => {
                crate::relation::value_smt(v).map_err(|_| Gap::Unsupported)
            }
            Some(Value::Symbolic(_)) => {
                open = true;
                Ok(Exp::Var(*x))
            }
            None if local.contains_key(x) => {
                open = true;
                Ok(Exp::Var(*x))
            }
            _ => Err(Gap::Unsupported),
        }
    })?;
    if open { Err(Gap::Open) } else { Ok(mapped) }
}

fn total(e: &Exp<Sym>) -> bool {
    use Exp::*;
    match e {
        Var(_) | Bits(_) | Bits64(_) | Bool(_) => true,
        Extract(_, _, x) | ZeroExtend(_, x) | SignExtend(_, x) | Not(x) | Bvnot(x) | Bvneg(x) => {
            total(x)
        }
        Eq(a, b)
        | Neq(a, b)
        | And(a, b)
        | Or(a, b)
        | Bvand(a, b)
        | Bvor(a, b)
        | Bvxor(a, b)
        | Bvadd(a, b)
        | Bvsub(a, b)
        | Bvmul(a, b)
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
        | Concat(a, b) => total(a) && total(b),
        Ite(c, t, f) => total(c) && total(t) && total(f),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::{
        smt::{
            DefAttrs,
            smtlib::{Ty, bits64},
        },
        source_loc::SourceLoc,
    };

    fn event(d: Def) -> Event<B129> {
        Event::Smt(d, DefAttrs::default(), SourceLoc::unknown())
    }

    #[test]
    fn an_open_or_missing_name_cannot_be_decided_by_a_numeric_collision() {
        let [x, other, flag] = [1, 2, 3].map(Sym::from_u32);
        let binds = HashMap::from([(x, Value::Symbolic(other)), (other, bv(7, 8))]);
        let test = Exp::Eq(Exp::Var(x).into(), bits64(6, 8).into());
        let events = [
            event(Def::DefineConst(flag, test)),
            event(Def::Assert(Exp::Var(flag))),
            event(Def::Assert(Exp::Bool(false))),
        ];
        let context = OnceCell::new();
        let mut p = Prefix::new(&context, &binds);
        assert_eq!(p.scan(&[0, 1], None, &events), None);
        assert_eq!(p.scan(&[0, 1, 2], Some(1), &events), None);
        assert_eq!(p.scan(&[0, 1, 2], Some(2), &events), None);
        assert_eq!(p.scan(&[0, 1, 2], None, &events), Some(2));
        // A missing binding or an unsupported operation could fail
        // before a later contradiction. Ordinary replay retains it.
        let empty = HashMap::new();
        let mut p = Prefix::new(&context, &empty);
        assert_eq!(p.scan(&[0, 1, 2], None, &events), None);
        let mut p = Prefix::new(&context, &binds);
        let events = [
            event(Def::DeclareConst(flag, Ty::Bool)),
            event(Def::Assert(Exp::Bool(false))),
        ];
        assert_eq!(p.scan(&[0, 1], None, &events), None);
    }

    #[test]
    fn shared_prefixes_and_sibling_definitions_preserve_their_own_widths() {
        use Exp::*;
        let [x, y, z] = [31, 32, 33].map(Sym::from_u32);
        let ops = [
            event(Def::DefineConst(
                y,
                Bvadd(Var(x).into(), bits64(1, 8).into()),
            )),
            event(Def::DefineConst(z, SignExtend(120, Var(y).into()))),
            event(Def::Assert(Bvslt(Var(z).into(), bits64(0, 128).into()))),
            event(Def::DefineConst(z, ZeroExtend(120, Var(y).into()))),
            event(Def::Assert(Bvslt(Var(z).into(), bits64(0, 128).into()))),
            event(Def::Assert(Eq(
                Extract(7, 0, Var(y).into()).into(),
                bits64(0, 8).into(),
            ))),
        ];
        for x8 in [0, 1, 126, 127, 128, 253, 254, 255u8] {
            let plus = x8.wrapping_add(1);
            let binds = HashMap::from([(x, bv(u64::from(x8), 8))]);
            let ctx = OnceCell::new();
            let mut p = Prefix::new(&ctx, &binds);
            assert_eq!(p.scan(&[0, 1, 2], None, &ops), (plus < 128).then_some(2));
            assert_eq!(p.scan(&[0, 3, 4], None, &ops), Some(4));
            assert_eq!(p.scan(&[0, 5], None, &ops), (plus != 0).then_some(5));
            assert_eq!(p.scan(&[0, 1, 2], Some(1), &ops), None);
        }
    }
}
