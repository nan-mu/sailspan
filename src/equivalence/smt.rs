use crate::relation::Relation;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    process::Command,
};

#[derive(Clone, Debug)]
pub(super) enum Expr {
    Atom(String),
    List(Vec<Expr>),
}

impl std::fmt::Display for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Atom(s) => f.write_str(s),
            Self::List(items) => {
                f.write_str("(")?;
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str(")")
            }
        }
    }
}

impl Expr {
    pub fn atom(&self) -> Result<&str, String> {
        match self {
            Self::Atom(s) => Ok(s),
            _ => Err("expected SMT atom".into()),
        }
    }
    pub fn list(&self) -> Result<&[Self], String> {
        match self {
            Self::List(items) => Ok(items),
            _ => Err("expected SMT list".into()),
        }
    }
    fn rename(&mut self, names: &BTreeMap<String, String>) {
        match self {
            Self::Atom(s) => {
                if let Some(name) = names.get(s) {
                    s.clone_from(name);
                }
            }
            Self::List(items) => items.iter_mut().for_each(|item| item.rename(names)),
        }
    }
    fn atoms(&self, names: &mut BTreeSet<String>) {
        match self {
            Self::Atom(s) => {
                names.insert(s.clone());
            }
            Self::List(items) => items.iter().for_each(|item| item.atoms(names)),
        }
    }
}

pub(super) fn parse(s: &str) -> Result<Vec<Expr>, String> {
    let mut chars = s.chars().peekable();
    let mut stack = vec![Vec::new()];
    while let Some(c) = chars.next() {
        match c {
            '(' => stack.push(Vec::new()),
            ')' if stack.len() > 1 => {
                let item = Expr::List(stack.pop().unwrap());
                stack.last_mut().unwrap().push(item);
            }
            ')' => return Err("unmatched SMT closing parenthesis".into()),
            ';' => while chars.next().is_some_and(|c| c != '\n') {},
            c if c.is_whitespace() => {}
            c => {
                let mut atom = String::from(c);
                if c == '|' || c == '"' {
                    loop {
                        let next = chars.next().ok_or("unterminated SMT quoted token")?;
                        atom.push(next);
                        if next == c {
                            if c == '"' && chars.peek() == Some(&'"') {
                                atom.push(chars.next().unwrap());
                            } else {
                                break;
                            }
                        }
                    }
                } else {
                    while let Some(&next) = chars.peek() {
                        if next.is_whitespace() || "()\"|;".contains(next) {
                            break;
                        }
                        atom.push(chars.next().unwrap());
                    }
                }
                stack.last_mut().unwrap().push(Expr::Atom(atom));
            }
        }
    }
    if stack.len() != 1 {
        return Err("unclosed SMT expression".into());
    }
    Ok(stack.pop().unwrap())
}

pub(super) fn term(s: &str) -> Result<Expr, String> {
    let mut forms = parse(s)?;
    if forms.len() != 1 {
        return Err("expected one SMT term".into());
    }
    Ok(forms.pop().unwrap())
}

pub(super) fn and(terms: &[String]) -> String {
    if terms.is_empty() {
        "true".into()
    } else {
        format!("(and {})", terms.join(" "))
    }
}

pub(super) fn or(terms: &[String]) -> String {
    if terms.is_empty() {
        "false".into()
    } else {
        format!("(or {})", terms.join(" "))
    }
}

fn constructor_domain(mut term: &Expr) -> Option<&str> {
    let mut tag = None;
    while let Ok([operator, clause, rest]) = term.list() {
        if operator.atom().ok()? != "or" {
            return None;
        }
        let [equal, selector, constructor] = clause.list().ok()? else {
            return None;
        };
        let selector = selector.atom().ok()?;
        let value = constructor.atom().ok()?.strip_prefix("#x")?;
        if equal.atom().ok()? != "="
            || value.len() != 8
            || !value.bytes().all(|digit| digit.is_ascii_hexdigit())
            || tag.is_some_and(|tag| tag != selector)
        {
            return None;
        }
        tag = Some(selector);
        term = rest;
    }
    if term.atom().ok()? == "false" {
        tag
    } else {
        None
    }
}

fn conjuncts<'a>(term: &'a Expr, entries: &mut Vec<&'a Expr>) {
    match term.list() {
        Ok([head, rest @ ..]) if head.atom().ok() == Some("and") => {
            for clause in rest {
                conjuncts(clause, entries);
            }
        }
        _ => entries.push(term),
    }
}

/// Quantifying an independent private selector with a nonempty domain is true.
/// Keep domains referenced by another conjunct or an observation, including
/// through definitions. Each removed selector can take any of its literals.
fn project_constructor_domains(
    predicate: &Expr,
    declarations: &[(String, Expr)],
    definitions: &[(String, Expr)],
    mut keep: BTreeSet<String>,
) -> Expr {
    let mut clauses = Vec::new();
    conjuncts(predicate, &mut clauses);
    let tags = declarations
        .iter()
        .filter(|(_, sort)| sort.to_string() == "(_ BitVec 32)")
        .map(|(name, _)| name.as_str())
        .collect::<BTreeSet<_>>();
    let mut seen = BTreeSet::new();
    let domains: Vec<_> = clauses
        .iter()
        .map(|clause| {
            let tag = constructor_domain(clause).filter(|tag| tags.contains(tag));
            match tag {
                Some(tag) if !seen.insert(tag) => {
                    keep.insert(tag.to_owned());
                }
                Some(_) => {}
                None => clause.atoms(&mut keep),
            }
            tag
        })
        .collect();
    if seen.is_empty() {
        return predicate.clone();
    }
    for (name, value) in definitions.iter().rev() {
        if keep.contains(name) {
            value.atoms(&mut keep);
        }
    }
    let mut remaining = Vec::from([Expr::Atom("and".into())]);
    remaining.extend(
        clauses
            .iter()
            .zip(domains)
            .filter(|(_, tag)| tag.is_none_or(|tag| keep.contains(tag)))
            .map(|(&clause, _)| clause.clone()),
    );
    match remaining.len() {
        1 => Expr::Atom("true".into()),
        len if len == clauses.len() + 1 => predicate.clone(),
        _ => Expr::List(remaining),
    }
}

pub(super) struct BoundRelation {
    pub commands: String,
    pub predicate: String,
    pub coverage: String,
    names: BTreeMap<String, String>,
}

impl BoundRelation {
    pub fn resolve(&self, value: &str) -> Result<String, String> {
        let mut expr = term(value)?;
        expr.rename(&self.names);
        Ok(expr.to_string())
    }

    pub fn new(
        relation: &Relation,
        prefix: &str,
        inputs: &BTreeMap<String, String>,
        observable_terms: &[&str],
    ) -> Result<Self, String> {
        let commands = parse(&relation.smtlib)?;
        let mut names = BTreeMap::new();
        let mut bound = BTreeMap::new();
        let mut bound_inputs = BTreeSet::new();
        if relation.inputs.keys().ne(inputs.keys()) {
            return Err("model path and contract disagree on logical inputs".into());
        }
        for (name, value) in &relation.inputs {
            let symbol = term(value)?.atom()?.to_owned();
            if bound.insert(symbol, name.clone()).is_some() {
                return Err("distinct logical inputs share one model symbol".into());
            }
        }
        for command in &commands {
            let items = command.list()?;
            match items {
                [kind, name, ..] => {
                    let name = name.atom()?;
                    if names
                        .insert(name.to_owned(), format!("{prefix}_{}", names.len()))
                        .is_some()
                    {
                        return Err(format!("duplicate SMT definition {name}"));
                    }
                    if kind.atom()? == "declare-datatype" {
                        for constructor in items.get(2).ok_or("missing SMT constructors")?.list()? {
                            let [constructor] = constructor.list()? else {
                                return Err("only enum datatypes are supported".into());
                            };
                            let constructor = constructor.atom()?.to_owned();
                            if names
                                .insert(constructor.clone(), format!("{prefix}_{}", names.len()))
                                .is_some()
                            {
                                return Err(format!("duplicate SMT constructor {constructor}"));
                            }
                        }
                    }
                }
                _ => return Err("unexpected SMT definition".into()),
            }
        }
        for (symbol, input) in &bound {
            if let Some(name) = names.get_mut(symbol) {
                name.clone_from(input);
            }
        }
        let mut declarations = Vec::new();
        let mut definitions = Vec::new();
        let mut standalone = String::new();
        let mut global = String::new();
        for mut command in commands {
            let items = command.list()?;
            match items {
                [kind, symbol, sort] if kind.atom()? == "declare-const" => {
                    if let Some(input) = bound.get(symbol.atom()?) {
                        if sort.to_string() != inputs[input] {
                            return Err(format!("model binding has wrong sort for {input}"));
                        }
                        bound_inputs.insert(input.clone());
                        continue;
                    }
                    let mut sort = sort.clone();
                    sort.rename(&names);
                    declarations.push((names[symbol.atom()?].clone(), sort));
                }
                [kind, name, args, _, value]
                    if kind.atom()? == "define-fun" && args.list()?.is_empty() =>
                {
                    let mut value = value.clone();
                    value.rename(&names);
                    definitions.push((names[name.atom()?].clone(), value));
                }
                [kind, _, _] if kind.atom()? == "declare-datatype" => {
                    let mut renamed = command.clone();
                    renamed.rename(&names);
                    standalone.push_str(&format!("{renamed}\n"));
                    continue;
                }
                _ => return Err(format!("unsupported path SMT command {command}")),
            }
            command.rename(&names);
            global.push_str(&format!("{command}\n"));
        }
        if bound_inputs.len() != inputs.len() {
            return Err("model binding must name a declared input symbol".into());
        }
        let mut predicate = term(&relation.predicate)?;
        predicate.rename(&names);
        let mut observed = BTreeSet::new();
        for value in observable_terms {
            let mut value = term(value)?;
            value.rename(&names);
            value.atoms(&mut observed);
        }
        let predicate =
            project_constructor_domains(&predicate, &declarations, &definitions, observed);
        let mut live = BTreeSet::new();
        predicate.atoms(&mut live);
        let mut coverage = predicate.to_string();
        for (name, value) in definitions.iter().rev() {
            if live.contains(name) {
                value.atoms(&mut live);
                coverage = format!("(let (({name} {value})) {coverage})");
            }
        }
        let quantified = declarations
            .into_iter()
            .filter(|(name, _)| live.contains(name))
            .map(|(name, sort)| format!("({name} {sort})"))
            .collect::<Vec<_>>();
        if !quantified.is_empty() {
            coverage = format!("(exists ({}) {coverage})", quantified.join(" "));
        }
        Ok(Self {
            commands: format!("{standalone}{global}"),
            predicate: predicate.to_string(),
            coverage,
            names,
        })
    }
}

pub(super) fn solve(script: &str) -> Result<String, String> {
    let mut file = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
    file.write_all(script.as_bytes())
        .map_err(|e| e.to_string())?;
    let output = Command::new("z3")
        .args(["-smt2"])
        .arg(file.path())
        .output()
        .map_err(|e| format!("cannot run z3: {e}"))?;
    let stdout = String::from_utf8(output.stdout).map_err(|e| e.to_string())?;
    if !output.status.success() || !output.stderr.is_empty() {
        return Err(format!(
            "z3 failed: {stdout}{}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(stdout)
}

pub(super) fn values(output: &str, count: usize) -> Result<Vec<String>, String> {
    let forms = parse(output)?;
    let [status, values] = forms.as_slice() else {
        return Err("unexpected z3 model output".into());
    };
    if status.atom()? != "sat" || values.list()?.len() != count {
        return Err("unexpected z3 model output".into());
    }
    values
        .list()?
        .iter()
        .map(|pair| {
            let [_, value] = pair.list()? else {
                return Err("unexpected z3 value pair".into());
            };
            let value = value.atom()?;
            let literal = matches!(value, "true" | "false")
                || value.strip_prefix("#x").is_some_and(|digits| {
                    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit())
                })
                || value.strip_prefix("#b").is_some_and(|digits| {
                    !digits.is_empty() && digits.bytes().all(|b| matches!(b, b'0' | b'1'))
                });
            if !literal {
                return Err(format!("expected scalar observation or input, got {pair}"));
            }
            Ok(value.to_owned())
        })
        .collect()
}

/// Remove unused nullary declarations and definitions. Assertions and model
/// terms are roots. Isla emits definitions after their dependencies, so one
/// reverse pass is sufficient even for a long chain of state updates.
pub(super) fn slice(script: &str, terms: &[String]) -> Result<String, String> {
    let commands = parse(script)?;
    let mut live = BTreeSet::new();
    for value in terms {
        term(value)?.atoms(&mut live);
    }
    // Assertions can appear before or after any dependency in script order.
    for command in &commands {
        let items = command.list()?;
        if matches!(items, [kind, _] if kind.atom()? == "assert") {
            command.atoms(&mut live);
        }
    }
    let mut kept = Vec::new();
    for command in commands.iter().rev() {
        let items = command.list()?;
        let keep = match items {
            [kind, symbol, ..] if matches!(kind.atom()?, "declare-const" | "define-fun") => {
                live.contains(symbol.atom()?)
            }
            _ => true,
        };
        if keep {
            command.atoms(&mut live);
            kept.push(command.to_string());
        }
    }
    kept.reverse();
    Ok(kept.join("\n") + "\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projects_only_independent_private_constructor_domains() {
        let declarations = vec![("tag".into(), term("(_ BitVec 32)").unwrap())];
        let definitions = vec![("alias".into(), term("tag").unwrap())];
        let domain = "(or (= tag #x00000001) false)";
        let predicate = term(&format!("(and (and {domain}) (= len (_ bv4 64)))")).unwrap();
        assert_eq!(
            project_constructor_domains(&predicate, &declarations, &definitions, BTreeSet::new())
                .to_string(),
            "(and (= len (_ bv4 64)))",
        );

        for dependent in [
            "(= alias #x00000002)",
            "(or (= tag #x00000002) false)",
            "(= tag #x00000002)",
        ] {
            let predicate = term(&format!("(and {domain} {dependent})")).unwrap();
            assert_eq!(
                project_constructor_domains(
                    &predicate,
                    &declarations,
                    &definitions,
                    BTreeSet::new()
                )
                .to_string(),
                predicate.to_string(),
            );
        }

        for non_private in [
            "(or (= input #x00000001) false)",
            "(or (= tag #x01) false)",
            "(or (= tag input) false)",
            "(or (= tag #x00000001) guard)",
        ] {
            let predicate = term(non_private).unwrap();
            assert_eq!(
                project_constructor_domains(
                    &predicate,
                    &declarations,
                    &definitions,
                    BTreeSet::new()
                )
                .to_string(),
                non_private,
            );
        }
        let predicate = term(domain).unwrap();
        let via_definition = BTreeSet::from(["alias".into()]);
        assert_eq!(
            project_constructor_domains(&predicate, &declarations, &definitions, via_definition)
                .to_string(),
            domain,
        );
    }
}
