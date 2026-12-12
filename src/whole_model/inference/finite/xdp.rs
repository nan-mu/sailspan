//! Close a forest in its own native solver scopes. A terminal checkpoint
//! already extends the migration guards and each committed event prefix.
use std::{
    collections::{BTreeMap, VecDeque},
    sync::Arc,
};

use isla_lib::{
    bitvector::{BV, b129::B129},
    smt::{self, Model, ModelVal, SmtResult, Solver, smtlib::bits64},
    source_loc::SourceLoc,
};

use super::super::{Expression as E, Forest, GlobalRelation, ObservationRef, Occurrence, suffix};
use super::{Contract, Event, Evidence, Input, Object, Observed, Projection};
use crate::{
    relation::value_smt,
    whole_model::{
        MAX_PACKET_LENGTH,
        ebpf::{Direction, LogicalObject, ObjectId},
    },
};

impl Evidence {
    /// Evaluate every exit case against every assignment. The returned
    /// references point into `forest`, which need not retain its LocalProgram.
    pub fn from_forest(forest: &Forest, contract: &Contract) -> Result<Self, String> {
        let length = contract
            .inputs
            .first()
            .ok_or("empty input domain")?
            .packet
            .len();
        if length > MAX_PACKET_LENGTH || contract.inputs.iter().any(|i| i.packet.len() != length) {
            return Err("expected a single supported packet length".into());
        }
        let entry = forest.entry.as_ref().ok_or("missing entry")?;
        validate(forest, entry)?;
        let exits = forest.query_where(|_, o| o.event.kind == "finish");
        if exits.instances.len() != forest.instances.len() {
            return Err("history without a resolved exit".into());
        }
        let mut histories = BTreeMap::new();
        for exit in exits.cases.into_iter().flatten() {
            let end = &forest.instances[exit.instance].output.global;
            let mut events = Vec::new();
            for at in forest.history(exit).ok_or("missing observation history")? {
                let o = forest.occurrence(at).ok_or("missing occurrence")?;
                if contract.projection == Projection::Ordered || at == exit {
                    events.push(o);
                }
            }

            let ctx = smt::Context::new(smt::Config::new());
            let mut solver = Solver::from_checkpoint(&ctx, end.checkpoint().clone());
            for input in &contract.inputs {
                let guard = input.bind(entry)?;
                match solver.check_sat_with(&guard, SourceLoc::unknown()) {
                    SmtResult::Unsat => continue,
                    SmtResult::Unknown => return Err("unknown exit feasibility".into()),
                    SmtResult::Sat => (),
                }
                let row = evaluate(&mut solver, guard, &events)?;
                if histories.insert(input.clone(), row).is_some() {
                    return Err(format!("multiple feasible exit cases at {input:?}"));
                }
            }
        }
        if let Some(input) = contract.inputs.iter().find(|i| !histories.contains_key(*i)) {
            return Err(format!("no complete history at {input:?}"));
        }
        Ok(Self {
            projection: contract.projection,
            histories,
        })
    }
}

// The forest uses canonical references for shared prefixes. Check them
// before following the graph through query_where and history.
fn validate(forest: &Forest, entry: &Arc<GlobalRelation>) -> Result<(), String> {
    if let Some(pending) = forest.pending.first() {
        return Err(format!("unresolved history: {}", pending.detail));
    }
    for (id, node) in forest.instances.iter().enumerate() {
        if node.fault.is_some() || node.terminated != node.successors.is_empty() {
            return Err("fault or incomplete history".into());
        }

        validate_migrations(forest, id, entry)?;
        let mut accesses = node.accesses.iter().filter(|a| a.object != ObjectId::Stack);
        let mut prefix = &node.input.global;
        for (event, o) in node.observations.iter().enumerate() {
            let canonical = forest
                .occurrence(o.reference)
                .ok_or("invalid observation reference")?;
            if !std::ptr::eq(canonical, o.as_ref()) || o.helper.is_some() || o.helper_read.is_some()
            {
                return Err("unbound observation or helper".into());
            }
            extends(prefix, &o.relation.global)?;
            prefix = &o.relation.global;
            if o.event.kind == "finish" {
                if !node.terminated
                    || event + 1 != node.observations.len()
                    || o.reference
                        != (ObservationRef {
                            instance: id,
                            event,
                        })
                {
                    return Err("invalid finish occurrence".into());
                }
                continue;
            }
            let access = accesses.next().ok_or("observation without access")?;
            let (_, direction) = classify(o)?;
            if access.rule.direction != direction
                || access.memory_key() != o.key
                || access.data.as_ref() != o.event.fields.get("value")
            {
                return Err("observation disagrees with access".into());
            }
        }
        if accesses.next().is_some() {
            return Err("missing access observation".into());
        }
        extends(prefix, &node.output.global)?;
    }
    Ok(())
}

// Sequential edges can have identical input and output checkpoints. Follow
// the migration chain back to the previous segment's exact output.
fn validate_migrations(
    forest: &Forest,
    id: usize,
    entry: &Arc<GlobalRelation>,
) -> Result<(), String> {
    let node = &forest.instances[id];
    let (start, previous) = if let Some(inlet) = &node.predecessor {
        let parent = forest.instances[..id]
            .get(inlet.predecessor)
            .ok_or("invalid predecessor")?;
        if !parent.successors.contains(&id)
            || node
                .migrations
                .as_ref()
                .is_none_or(|m| !Arc::ptr_eq(&m.output, &inlet.output))
        {
            return Err("missing incoming migration".into());
        }
        (&parent.output.global, parent.migrations.as_ref())
    } else {
        (entry, None)
    };
    let mut current = &node.input.global;
    let mut step = node.migrations.as_ref();
    while let Some(m) = step {
        if previous.is_some_and(|p| Arc::ptr_eq(m, p)) {
            break;
        }
        if !Arc::ptr_eq(current, &m.output.global) {
            return Err("disconnected migration output".into());
        }
        extends(&m.input.global, current)?;
        current = &m.input.global;
        step = m.previous.as_ref();
    }
    if !Arc::ptr_eq(current, start) || step.is_some() != previous.is_some() {
        return Err("disconnected history".into());
    }

    Ok(())
}

fn extends(prefix: &GlobalRelation, end: &GlobalRelation) -> Result<(), String> {
    if !Arc::ptr_eq(&prefix.original, &end.original)
        || prefix
            .symbols
            .iter()
            .any(|(id, symbol)| end.symbols.get(id) != Some(symbol))
    {
        return Err("incompatible forest scopes".into());
    }
    suffix(prefix.checkpoint(), end.checkpoint())?;
    Ok(())
}

impl Input {
    fn bind(&self, entry: &GlobalRelation) -> Result<E, String> {
        // An exact vocabulary check rejects parameters, maps and unbound
        // packet suffixes. Literal pins must also satisfy this assignment.
        if entry.original.len() != 1 + self.packet.len() + self.context.len() {
            return Err("unsupported or incomplete original input vocabulary".into());
        }
        let mut bindings = VecDeque::new();
        let mut bind = |key: &str, n: u64, width| -> Result<(), String> {
            let original = entry
                .original
                .get(key)
                .ok_or_else(|| format!("missing {key}"))?;
            bindings.push_back(E::Eq(value_smt(original)?.into(), bits64(n, width).into()));
            Ok(())
        };
        bind("packet_length", self.packet.len() as u64, 64)?;
        for (i, byte) in self.packet.iter().enumerate() {
            bind(&format!("packet_{i}"), (*byte).into(), 8)?;
        }
        for (i, byte) in self.context.iter().enumerate() {
            bind(&format!("ctx_{}", 8 + i), (*byte).into(), 8)?;
        }
        combine(bindings, E::And)
    }
}

// Keep the expression depth logarithmic even for long input vectors.
fn combine(mut terms: VecDeque<E>, op: fn(Box<E>, Box<E>) -> E) -> Result<E, String> {
    while terms.len() > 1 {
        let a = terms.pop_front().unwrap();
        let b = terms.pop_front().unwrap();
        terms.push_back(op(a.into(), b.into()));
    }
    terms.pop_front().ok_or_else(|| "missing evidence".into())
}

fn classify(o: &Occurrence) -> Result<(Object, Direction), String> {
    let key = o.key.as_ref().ok_or("missing memory key")?;
    match (o.event.kind, &key.object) {
        ("packet_read", LogicalObject::Packet) => Ok((Object::Packet, Direction::Read)),
        ("packet_write", LogicalObject::Packet) => Ok((Object::Packet, Direction::Write)),
        ("context_read", LogicalObject::Context) => Ok((Object::Context, Direction::Read)),
        ("context_write", LogicalObject::Context) => Ok((Object::Context, Direction::Write)),
        ("rodata_read", LogicalObject::ReadOnly) => Ok((Object::ReadOnly, Direction::Read)),
        _ => Err("unreliable observation family".into()),
    }
}

fn evaluate(
    solver: &mut Solver<B129>,
    guard: E,
    events: &[&Occurrence],
) -> Result<Vec<Observed>, String> {
    let mut model = Model::new(solver);
    let mut differences = VecDeque::new();
    let mut row = Vec::with_capacity(events.len());
    for o in events {
        let fields = &o.event.fields;
        let mut read = |name, bits| -> Result<u64, String> {
            let term = value_smt(fields.get(name).ok_or("missing observation field")?)?;
            if !term
                .variables()
                .iter()
                .all(|v| o.relation.global.symbols.contains_key(v))
            {
                return Err("field outside its observation scope".into());
            }
            let ModelVal::Exp(E::Bits64(value)) =
                model.get_exp(&term).map_err(|e| e.to_string())?
            else {
                return Err("unknown observation value".into());
            };
            if value.len() != bits {
                return Err("unexpected observation width".into());
            }
            differences.push_back(E::Neq(term.into(), E::Bits64(value).into()));
            Ok(value.lower_u64())
        };
        let event = match (o.event.kind, &o.key) {
            ("finish", None) if fields.len() == 1 => Event::Exit(read("action", 64)?),
            (_, Some(key)) if fields.len() == 3 => {
                let (object, direction) = classify(o)?;
                if !matches!(key.width, 1 | 2 | 4 | 8)
                    || read("width", 8)? != u64::from(key.width)
                    || fields.get("offset") != Some(&key.start)
                {
                    return Err("inconsistent access interval".into());
                }
                Event::Access {
                    object,
                    write: direction == Direction::Write,
                    offset: read("offset", 64)?,
                    width: key.width,
                    value: read("value", 8 * u32::from(key.width))?,
                }
            }
            _ => return Err("unsupported observation schema".into()),
        };
        row.push(Observed {
            at: o.reference,
            event,
        });
    }
    drop(model);
    // A single satisfying model is not a determinism proof. Exclude any
    // change to the joint tuple under this very same input and exit guard.
    let diff = combine(differences, E::Or)?;
    match solver.check_sat_with(&E::And(guard.into(), diff.into()), SourceLoc::unknown()) {
        SmtResult::Unsat => Ok(row),
        _ => Err("unproved observation determinism".into()),
    }
}
