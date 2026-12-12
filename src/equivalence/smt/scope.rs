//! Check the binder-free fragment emitted by relation::capture before slicing.
//! Only declared values can occur in term positions. After resolution every
//! private reference is a fresh simple symbol, so atom scans see all uses.
use super::{Expr, term};
use Sort::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Sort {
    Bool,
    Bits(u32),
    Array(u32, u32),
    Enum(usize),
}

pub(super) fn literal(s: &str) -> Option<Sort> {
    if matches!(s, "true" | "false") {
        return Some(Bool);
    }
    let (digits, radix, bits) = if let Some(hex) = s.strip_prefix("#x") {
        (hex, 16, 4)
    } else {
        (s.strip_prefix("#b")?, 2, 1)
    };
    if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
        return None;
    }
    Some(Bits(u32::try_from(digits.len()).ok()?.checked_mul(bits)?))
}

enum Operator {
    Logical,
    Not,
    Equality,
    Choice,
    Unary,
    Binary,
    Comparison,
    Concat,
    Select,
    Store,
}

fn operator(name: &str) -> Option<Operator> {
    use Operator::*;
    Some(match name {
        "and" | "or" => Logical,
        "not" => Not,
        "=" | "distinct" => Equality,
        "ite" => Choice,
        "bvneg" | "bvnot" => Unary,
        "bvand" | "bvor" | "bvxor" | "bvnand" | "bvnor" | "bvxnor" | "bvadd" | "bvsub"
        | "bvmul" | "bvudiv" | "bvsdiv" | "bvurem" | "bvsrem" | "bvsmod" | "bvshl" | "bvlshr"
        | "bvashr" => Binary,
        "bvult" | "bvslt" | "bvule" | "bvsle" | "bvuge" | "bvsge" | "bvugt" | "bvsgt" => Comparison,
        "concat" => Concat,
        "select" => Select,
        "store" => Store,
        _ => return None,
    })
}

fn apply(op: Operator, args: &[Sort]) -> Option<Sort> {
    use Operator::*;
    Some(match (op, args) {
        (Logical, [Bool, rest @ ..]) if rest.iter().all(|s| *s == Bool) => Bool,
        (Not, [Bool]) => Bool,
        (Equality, [a, b, rest @ ..]) if a == b && rest.iter().all(|s| s == a) => Bool,
        (Choice, [Bool, a, b]) if a == b => *a,
        (Unary, [Bits(w)]) => Bits(*w),
        (Binary, [Bits(a), Bits(b)]) if a == b => Bits(*a),
        (Comparison, [Bits(a), Bits(b)]) if a == b => Bool,
        (Concat, [Bits(a), Bits(b)]) => Bits(a.checked_add(*b)?),
        (Select, [Array(i, v), Bits(j)]) if i == j => Bits(*v),
        (Store, [Array(i, v), Bits(j), Bits(w)]) if i == j && w == v => args[0],
        _ => return None,
    })
}

// Quoting does not create a second namespace. Isla quotes enum names but
// emits bare variables. Accept the same identifier alphabet in both forms.
pub(super) fn identifier(token: &str) -> Result<&str, String> {
    let name = token
        .strip_prefix('|')
        .and_then(|s| s.strip_suffix('|'))
        .unwrap_or(token);
    if !name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || matches!(
            name,
            "_" | "true"
                | "false"
                | "Bool"
                | "BitVec"
                | "Array"
                | "as"
                | "let"
                | "forall"
                | "exists"
                | "lambda"
                | "match"
                | "par"
                | "BINARY"
                | "DECIMAL"
                | "HEXADECIMAL"
                | "NUMERAL"
                | "STRING"
                | "extract"
                | "zero_extend"
                | "sign_extend"
        )
        || operator(name).is_some()
    {
        return Err(format!("unsupported SMT identifier {token}"));
    }
    Ok(name)
}

fn numeral(s: &str) -> bool {
    !s.is_empty() && (s == "0" || !s.starts_with('0')) && s.bytes().all(|b| b.is_ascii_digit())
}

fn index(expr: &Expr) -> Result<u32, String> {
    let s = expr.atom()?;
    if numeral(s)
        && let Ok(n) = s.parse()
    {
        return Ok(n);
    }
    Err(format!("invalid SMT index {s}"))
}

fn width(expr: &Expr) -> Result<u32, String> {
    let w = index(expr)?;
    if w == 0 {
        return Err("empty SMT bit vector".into());
    }
    Ok(w)
}

fn indexed(head: &Expr, arg: Sort) -> Result<Sort, String> {
    if let Bits(w) = arg {
        match head.list()? {
            [marker, op, hi, lo] if marker.atom()? == "_" && op.atom()? == "extract" => {
                let (hi, lo) = (index(hi)?, index(lo)?);
                if lo <= hi && hi < w {
                    return Ok(Bits(hi - lo + 1));
                }
            }
            [marker, op, n]
                if marker.atom()? == "_" && matches!(op.atom()?, "zero_extend" | "sign_extend") =>
            {
                if let Some(w) = w.checked_add(index(n)?) {
                    return Ok(Bits(w));
                }
            }
            _ => {}
        }
    }
    Err(format!(
        "unsupported SMT indexed application {head} to {arg:?}"
    ))
}

pub(super) enum Symbol {
    Datatype(usize),
    Value(Sort),
}

pub(super) struct Scope {
    prefix: String,
    symbols: BTreeMap<String, (String, Symbol)>,
}

impl Scope {
    pub(super) fn new(prefix: &str) -> Self {
        Self {
            prefix: prefix.into(),
            symbols: BTreeMap::new(),
        }
    }

    pub(super) fn bind(
        &mut self,
        symbol: &mut Expr,
        binding: Symbol,
        input: Option<String>,
    ) -> Result<(), String> {
        let key = identifier(symbol.atom()?)?;
        let name = input.unwrap_or_else(|| format!("{}_{}", self.prefix, self.symbols.len()));
        if self
            .symbols
            .insert(key.into(), (name.clone(), binding))
            .is_some()
        {
            return Err(format!("duplicate SMT symbol {key}"));
        }
        *symbol = Expr::Atom(name);
        Ok(())
    }

    pub(super) fn datatype(
        &mut self,
        symbol: &mut Expr,
        constructors: &mut Expr,
    ) -> Result<(), String> {
        let id = self.symbols.len();
        self.bind(symbol, Symbol::Datatype(id), None)?;
        let constructors = constructors.list_mut()?;
        if constructors.is_empty() {
            return Err("empty SMT enum".into());
        }
        for entry in constructors {
            let [name] = entry.list_mut()? else {
                return Err("only enum datatypes are supported".into());
            };
            self.bind(name, Symbol::Value(Enum(id)), None)?;
        }
        Ok(())
    }

    pub(super) fn sort(&self, expr: &mut Expr) -> Result<Sort, String> {
        match expr {
            Expr::Atom(s) if s == "Bool" => return Ok(Bool),
            Expr::Atom(s) => {
                if let Some((name, Symbol::Datatype(id))) = self.symbols.get(identifier(s)?) {
                    s.clone_from(name);
                    return Ok(Enum(*id));
                }
            }
            Expr::List(items) => match items.as_mut_slice() {
                [marker, bv, n] if marker.atom()? == "_" && bv.atom()? == "BitVec" => {
                    return Ok(Bits(width(n)?));
                }
                [head, i, v] if head.atom()? == "Array" => {
                    if let (Bits(i), Bits(v)) = (self.sort(i)?, self.sort(v)?) {
                        return Ok(Array(i, v));
                    }
                }
                _ => {}
            },
        }
        Err(format!("unsupported or undeclared SMT sort {expr}"))
    }

    pub(super) fn observable(&self, text: &str) -> Result<Expr, String> {
        let mut expr = term(text)?;
        if !matches!(self.resolve(&mut expr)?, Bool | Bits(_)) {
            return Err("expected a scalar SMT observation".into());
        }
        Ok(expr)
    }

    pub(super) fn resolve(&self, expr: &mut Expr) -> Result<Sort, String> {
        let items = match expr {
            Expr::Atom(s) => {
                if let Some(ty) = literal(s) {
                    return Ok(ty);
                }
                let Some((name, Symbol::Value(sort))) = self.symbols.get(identifier(s)?) else {
                    return Err(format!("undeclared SMT value {s}"));
                };
                s.clone_from(name);
                return Ok(*sort);
            }
            Expr::List(items) => items,
        };
        match items.as_mut_slice() {
            [Expr::Atom(marker), value, n] if marker == "_" => {
                let w = width(n)?;
                if let Some(digits) = value.atom()?.strip_prefix("bv")
                    && numeral(digits)
                    && let Ok(v) = digits.parse::<u128>()
                    && 128 - v.leading_zeros() <= w
                {
                    return Ok(Bits(w));
                }
            }
            [head @ Expr::List(_), arg] => return indexed(head, self.resolve(arg)?),
            [Expr::Atom(name), args @ ..] => {
                let op =
                    operator(name).ok_or_else(|| format!("unsupported SMT operator {name}"))?;
                let sorts = args
                    .iter_mut()
                    .map(|arg| self.resolve(arg))
                    .collect::<Result<Vec<_>, _>>()?;
                return apply(op, &sorts)
                    .ok_or_else(|| format!("invalid SMT arguments for {name}: {sorts:?}"));
            }
            _ => {}
        }
        Err(format!("unsupported SMT term {expr}"))
    }
}
