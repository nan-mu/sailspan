//! Eliminate only target-local arrays. A finite, consistent assignment to
//! their reads extends to total arrays by filling every other cell arbitrarily.
use super::{Arrays, BTreeMap, BTreeSet, Bindings, Expr, Write, array_width, depends_on, term};

type Binding<'a> = (&'a str, &'a Expr, Option<&'a Expr>);

// Bound quadratic consistency constraints, store/alias recursion, and total
// work (including repeated expansion of shared store payloads) separately.
const MAX_READS: usize = 64;
const MAX_DEPTH: usize = 96;
const MAX_WORK: usize = 131_072;

// The path importer generates disjoint private prefixes and accepts only
// nullary definitions. Check dependency order before relying on that order,
// and decline local binders or noncanonical symbols on older importers.
pub(super) fn eligible(commands: &[Expr], predicate: &Expr, fields: &[Expr]) -> bool {
    fn plain(expr: &Expr) -> bool {
        match expr {
            Expr::Atom(s) => {
                !s.starts_with(['|', '"'])
                    && !s.starts_with("__ack_")
                    && !matches!(
                        s.as_str(),
                        "let" | "exists" | "forall" | "lambda" | "match" | "!"
                    )
            }
            Expr::List(items) => items.iter().all(plain),
        }
    }
    let mut pending = BTreeSet::new();
    for c in commands {
        let Ok([_, Expr::Atom(name), ..]) = c.list() else {
            return false;
        };
        if !pending.insert(name.as_str()) || !plain(c) {
            return false;
        }
    }
    for c in commands {
        let Ok([_, Expr::Atom(name), rest @ ..]) = c.list() else {
            return false;
        };
        if let [args, _, value] = rest
            && (!matches!(args.list(), Ok([])) || depends_on(value, &pending))
        {
            return false;
        }
        pending.remove(name.as_str());
    }
    plain(predicate) && fields.iter().all(plain)
}

pub(super) struct Finite {
    scope: Bindings,
    original_guard: String,
    guard: String,
    fields: BTreeMap<String, Expr>,
}

impl Finite {
    pub(super) fn compile<'a>(
        bindings: impl Iterator<Item = Binding<'a>>,
        guard: &'a Expr,
        fields: &'a [Expr],
    ) -> Option<Self> {
        let mut lower = Lower {
            arrays: BTreeMap::new(),
            reads: BTreeMap::new(),
            scope: Bindings::default(),
            count: 0,
            budget: MAX_WORK,
        };
        for (name, sort, value) in bindings {
            if matches!(sort.list(), Ok([Expr::Atom(head), ..]) if head == "Array") {
                array_width(sort)?;
                lower.arrays.insert(name, (sort, value));
            } else {
                let value = match value {
                    Some(expr) => Some(lower.scalar(expr, 0)?),
                    None => None,
                };
                lower.scope.bind(name, sort, value.as_ref());
            }
        }
        let lowered_guard = lower.scalar(guard, 0)?.to_string();
        let mut changed = BTreeMap::new();
        for field in fields {
            let value = lower.scalar(field, 0)?;
            if value != *field {
                changed.insert(field.to_string(), value);
            }
        }
        Some(Self {
            scope: lower.scope,
            original_guard: guard.to_string(),
            guard: lowered_guard,
            fields: changed,
        })
    }

    pub(super) fn close(&self, guard: &str, equal: &str) -> Option<String> {
        if guard != self.original_guard || equal.contains("__ack_") {
            return None;
        }
        if self.fields.is_empty() || equal == "true" {
            return Some(self.scope.close(&self.guard, equal));
        }
        // word_eq emits (= source target) pairs. Rewrite direct reads on
        // the right only, leaving the sampled source assignment untouched.
        let Expr::List(mut items) = term(equal).ok()? else {
            return None;
        };
        if items.first()?.atom().ok()? != "and" {
            return None;
        }
        for pair in &mut items[1..] {
            let Expr::List(args) = pair else { return None };
            let [eq, _, target] = args.as_mut_slice() else {
                return None;
            };
            if eq.atom().ok()? != "=" {
                return None;
            }
            if let Some(value) = self.fields.get(&target.to_string()) {
                *target = value.clone();
            }
        }
        Some(
            self.scope
                .close(&self.guard, &Expr::List(items).to_string()),
        )
    }
}

struct Lower<'a> {
    arrays: Arrays<'a>,
    reads: BTreeMap<&'a str, Vec<usize>>,
    scope: Bindings,
    count: usize,
    budget: usize,
}

impl<'a> Lower<'a> {
    fn scalar(&mut self, expr: &'a Expr, depth: usize) -> Option<Expr> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.budget = self.budget.checked_sub(1)?;
        match expr {
            Expr::Atom(s) => {
                // Any use of an entire array outside a recognized read
                // (e.g. array equality) invalidates the whole optimization.
                if self.arrays.contains_key(s.as_str()) {
                    return None;
                }
                self.budget = self.budget.checked_sub(s.len())?;
                Some(expr.clone())
            }
            Expr::List(items) => {
                if let [op, array, key] = items.as_slice()
                    && op.atom().ok() == Some("select")
                {
                    let key = self.scalar(key, depth + 1)?;
                    return Some(self.read(array, &key, None, depth + 1)?.1);
                }
                items
                    .iter()
                    .map(|x| self.scalar(x, depth + 1))
                    .collect::<Option<_>>()
                    .map(Expr::List)
            }
        }
    }

    // Return the typed key witness along with the value. Sharing the key
    // keeps nested reads linear in the length of a store chain.
    fn read(
        &mut self,
        array: &'a Expr,
        key: &Expr,
        expected: Option<&Expr>,
        depth: usize,
    ) -> Option<(Expr, Expr)> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.budget = self.budget.checked_sub(1)?;
        if let Expr::Atom(name) = array {
            let &(sort, definition) = self.arrays.get(name.as_str())?;
            if expected.is_some_and(|ty| ty != sort) {
                return None;
            }
            if let Some(value) = definition {
                return self.read(value, key, Some(sort), depth + 1);
            }
            let [_, index, element] = sort.list().ok()? else {
                return None;
            };
            if self.count >= MAX_READS {
                return None;
            }
            let n = self.count;
            self.count += 1;
            let k = format!("__ack_k{n}");
            let v = format!("__ack_v{n}");
            self.scope.bind(&k, index, Some(key));
            self.scope.bind(&v, element, None);
            let previous = self.reads.entry(name).or_default();
            for i in previous.iter() {
                write!(
                    self.scope.equations,
                    " (or (not (= {k} __ack_k{i})) (= {v} __ack_v{i}))"
                )
                .unwrap();
            }
            previous.push(n);
            return Some((Expr::Atom(k), Expr::Atom(v)));
        }
        let [store, prev, at, payload] = array.list().ok()? else {
            return None;
        };
        if store.atom().ok()? != "store" {
            return None;
        }
        let (k, miss) = self.read(prev, key, expected, depth + 1)?;
        let hit = Expr::List(vec![
            Expr::Atom("=".into()),
            k.clone(),
            self.scalar(at, depth + 1)?,
        ]);
        let value = self.scalar(payload, depth + 1)?;
        Some((
            k,
            Expr::List(vec![Expr::Atom("ite".into()), hit, value, miss]),
        ))
    }
}
