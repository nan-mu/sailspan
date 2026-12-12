//! Compile each target once. A guard and a complete word have different
//! dependency sets, but neither depends on which source path we compare.
use super::{
    super::smt::{Expr, parse, term},
    PreparedPath,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

mod ackermann;

pub(super) struct Formula {
    pub commands: String,
    pub guard: Closure,
    pub word: Closure,
}

#[derive(Default)]
pub(super) struct Closure {
    exact: Bindings,
    finite: Option<ackermann::Finite>,
    restricted: Bindings,
    pub pins: String,
}

#[derive(Default)]
struct Bindings {
    binders: String,
    equations: String,
}

impl Bindings {
    fn bind(&mut self, name: &str, sort: &Expr, value: Option<&Expr>) {
        write!(self.binders, "({name} {sort})").unwrap();
        if let Some(value) = value {
            write!(self.equations, " (= {name} {value})").unwrap();
        }
    }

    fn close(&self, guard: &str, equal: &str) -> String {
        let body = format!("(and {guard} {equal})");
        if self.binders.is_empty() {
            return body;
        }
        format!("(exists ({}) (and {body}{}))", self.binders, self.equations)
    }
}

impl Closure {
    pub fn close(&self, guard: &str, equal: &str, restrict: bool) -> String {
        if restrict && !self.pins.is_empty() {
            return self.restricted.close(guard, equal);
        }
        if let Some(finite) = &self.finite
            && let Some(body) = finite.close(guard, equal)
        {
            return body;
        }
        self.exact.close(guard, equal)
    }
}

fn depends_on(value: &Expr, names: &BTreeSet<&str>) -> bool {
    match value {
        Expr::Atom(s) => names.contains(s.as_str()),
        Expr::List(items) => items.iter().any(|item| depends_on(item, names)),
    }
}

fn bv_width(sort: &Expr) -> Option<u32> {
    let [op, bv, width] = sort.list().ok()? else {
        return None;
    };
    if op.atom().ok()? != "_" || bv.atom().ok()? != "BitVec" {
        return None;
    }
    width.atom().ok()?.parse().ok()
}

fn array_width(sort: &Expr) -> Option<u32> {
    let [op, index, value] = sort.list().ok()? else {
        return None;
    };
    if op.atom().ok()? != "Array" {
        return None;
    }
    bv_width(index)?;
    bv_width(value)
}

impl Formula {
    pub fn new(path: &PreparedPath) -> Result<Self, String> {
        let mut commands = parse(&path.relation.commands)?;
        lower_lookups(&mut commands);
        let mut guard = BTreeSet::new();
        let predicate = term(&path.relation.predicate)?;
        predicate.atoms(&mut guard);
        let mut word = guard.clone();
        let mut fields = Vec::new();
        for value in path.observations.iter().flat_map(|o| o.fields.values()) {
            let value = term(value)?;
            value.atoms(&mut word);
            fields.push(value);
        }
        let mut kept = Vec::new();
        for command in commands.iter().rev() {
            let [kind, name, ..] = command.list()? else {
                return Err(format!("invalid joint command {command}"));
            };
            if kind.atom()? != "declare-datatype" {
                if !word.contains(name.atom()?) {
                    continue;
                }
                if guard.contains(name.atom()?) {
                    command.atoms(&mut guard);
                }
                command.atoms(&mut word);
            }
            kept.push(command);
        }
        let mut result = Self {
            commands: String::new(),
            guard: Closure::default(),
            word: Closure::default(),
        };
        // Definitions independent of private choices can stay global. Only
        // dependent definitions need typed equations inside the quantifier.
        let mut private = BTreeSet::new();
        let mut unpinned = BTreeSet::new();
        let mut bindings = Vec::new();
        for command in kept.into_iter().rev() {
            writeln!(result.commands, "{command}").unwrap();
            let (name, sort, value) = match command.list()? {
                [kind, name, sort] if kind.atom()? == "declare-const" => (name.atom()?, sort, None),
                [kind, name, _, sort, value] if kind.atom()? == "define-fun" => {
                    if private.is_empty() || !depends_on(value, &private) {
                        continue;
                    }
                    (name.atom()?, sort, Some(value))
                }
                [kind, _, _] if kind.atom()? == "declare-datatype" => continue,
                _ => return Err(format!("unsupported joint command {command}")),
            };
            private.insert(name);
            bindings.push((name, sort, value));
            let remains = match value {
                Some(value) => depends_on(value, &unpinned),
                None => array_width(sort).is_none(),
            };
            if remains {
                unpinned.insert(name);
            }
            for (closure, live) in [
                (&mut result.guard, guard.contains(name)),
                (&mut result.word, true),
            ] {
                if !live {
                    continue;
                }
                closure.exact.bind(name, sort, value);
                if remains {
                    closure.restricted.bind(name, sort, value);
                } else if value.is_none()
                    && let Some(width) = array_width(sort)
                {
                    writeln!(
                        closure.pins,
                        "(assert (= {name} ((as const {sort}) (_ bv0 {width}))))"
                    )
                    .unwrap();
                }
            }
        }
        if !result.word.pins.is_empty() && ackermann::eligible(&commands, &predicate, &fields) {
            if !result.guard.pins.is_empty() {
                result.guard.finite = ackermann::Finite::compile(
                    bindings
                        .iter()
                        .copied()
                        .filter(|(name, ..)| guard.contains(*name)),
                    &predicate,
                    &[],
                );
            }
            result.word.finite =
                ackermann::Finite::compile(bindings.into_iter(), &predicate, &fields);
        }
        Ok(result)
    }
}

// For F = store(F', i, A[i] xor v), F[q] xor A[q] is v when i=q,
// and F'[q] xor A[q] otherwise. Stop only at the very same A. Walking
// newest to oldest preserves overwrites even when indices can alias.
fn lower_lookups(commands: &mut [Expr]) {
    let mut arrays = BTreeMap::new();
    for command in commands {
        let Expr::List(items) = command else { continue };
        if let [_, _, _, sort, value] = items.as_mut_slice()
            && let Some(lowered) = lookup(&arrays, sort, value)
        {
            *value = lowered;
        }
        match items.as_slice() {
            [_, name, sort] if array_width(sort).is_some() => {
                arrays.insert(name.atom().unwrap(), (sort, None));
            }
            [_, name, _, sort, value] if array_width(sort).is_some() => {
                arrays.insert(name.atom().unwrap(), (sort, Some(value)));
            }
            _ => {}
        }
    }
}

type Arrays<'a> = BTreeMap<&'a str, (&'a Expr, Option<&'a Expr>)>;

fn lookup(arrays: &Arrays<'_>, sort: &Expr, value: &Expr) -> Option<Expr> {
    let [xor, left, right] = value.list().ok()? else {
        return None;
    };
    let [sel, filled, q] = left.list().ok()? else {
        return None;
    };
    let [read, base, key] = right.list().ok()? else {
        return None;
    };
    if xor.atom().ok()? != "bvxor" || sel.atom().ok()? != "select" || read != sel || q != key {
        return None;
    }
    let &(ty, None) = arrays.get(base.atom().ok()?)? else {
        return None;
    };
    let width = array_width(ty)?;
    if bv_width(sort)? != width {
        return None;
    }
    let mut current = filled;
    let mut stores = Vec::new();
    while current != base {
        let &(store_ty, Some(expr)) = arrays.get(current.atom().ok()?)? else {
            return None;
        };
        let [store, prev, i, masked] = expr.list().ok()? else {
            return None;
        };
        let [op, original, payload] = masked.list().ok()? else {
            return None;
        };
        let [get, array, index] = original.list().ok()? else {
            return None;
        };
        if ty != store_ty
            || store.atom().ok()? != "store"
            || op != xor
            || get != sel
            || array != base
            || index != i
            || stores.len() >= arrays.len()
        {
            return None;
        }
        stores.push((i, payload));
        current = prev;
    }
    // A typed zero keeps the original select's index-width check even if
    // the query and every stored index have the same incorrect width.
    let index_width = bv_width(&ty.list().ok()?[1])?;
    let key = Expr::List(vec![
        Expr::Atom("bvadd".into()),
        q.clone(),
        term(&format!("(_ bv0 {index_width})")).ok()?,
    ]);
    if stores.is_empty() {
        return None;
    }
    let mut result = term(&format!("(_ bv0 {width})")).ok()?;
    for (i, payload) in stores.into_iter().rev() {
        result = Expr::List(vec![
            Expr::Atom("ite".into()),
            Expr::List(vec![Expr::Atom("=".into()), key.clone(), i.clone()]),
            payload.clone(),
            result,
        ]);
    }
    Some(result)
}

#[cfg(test)]
mod tests;
