//! Import native SSA into a common input vocabulary. Assertions are local
//! guards, never unconditional facts about a sibling or the opposite side.
use std::collections::{BTreeMap, HashMap, HashSet};

use isla_lib::{
    bitvector::{BV, b129::B129},
    ir::Name,
    smt::{
        Context, EnumId, Event, Model, ModelVal, SmtResult, Solver, Sym,
        smtlib::{Def, Ty, bits64},
    },
    source_loc::SourceLoc,
};

use super::{InputContract, NativeScope};
use crate::{
    relation::value_smt,
    whole_model::{
        Limits, MAX_PACKET_LENGTH, MapContract, Value, bv, inference::Expression as E, inputs, maps,
    },
};

pub(super) fn and(a: E, b: E) -> E {
    E::And(a.into(), b.into())
}
pub(super) fn or(a: E, b: E) -> E {
    E::Or(a.into(), b.into())
}
pub(super) fn not(a: E) -> E {
    E::Not(a.into())
}
pub(super) fn eq(a: E, b: E) -> E {
    E::Eq(a.into(), b.into())
}

pub(super) use crate::relation::combine;

pub(super) struct Engine<'ctx> {
    solver: Solver<'ctx, B129>,
    next_enum: u32,
    pub packet_capacity: u64,
    inputs: BTreeMap<String, (Sym, u32)>,
    free: BTreeMap<String, (Sym, u32)>,
    fixed: BTreeMap<String, u64>,
    replay_domain: Option<E>,
    replay_bindings: BTreeMap<BTreeMap<String, u64>, E>,
    ownership: Option<E>,
    map: Option<MapContract>,
}

impl<'ctx> Engine<'ctx> {
    pub fn new(context: &'ctx Context, contract: &InputContract) -> Result<Self, String> {
        let mut solver = Solver::new(context);
        let limits = Limits {
            packet_capacity: contract.packet_capacity,
            parameters: contract.parameters.clone(),
            map: contract.map.clone(),
            ..Default::default()
        };
        if limits.packet_capacity > MAX_PACKET_LENGTH
            || contract.min_packet_length > limits.packet_capacity
        {
            return Err("invalid packet length range".into());
        }
        if let Some(map) = &limits.map {
            map.validate_shape()?;
        }
        let mut declarations = BTreeMap::new();
        let mut free = BTreeMap::new();
        for input in inputs(&limits) {
            if !(1..=64).contains(&input.width) {
                return Err(format!("unsupported input width for {}", input.name));
            }
            // Substitute only a contract constant. A producer pin outside
            // this set is a guard and must still pass entry coverage.
            let v = if let Some(&n) = contract.fixed_inputs.get(&input.name) {
                if input.width < 64 && n >= 1 << input.width {
                    return Err(format!("out of range pin for {}", input.name));
                }
                solver.define_const(bits64(n, input.width), SourceLoc::unknown())
            } else {
                let sym = solver.declare_const(Ty::BitVec(input.width), SourceLoc::unknown());
                free.insert(input.name.clone(), (sym, input.width));
                sym
            };
            if declarations
                .insert(input.name.clone(), (v, input.width))
                .is_some()
            {
                return Err(format!("duplicate input name {}", input.name));
            }
        }
        let var = |name: &str| E::Var(declarations[name].0);
        solver.assert(E::Bvule(
            bits64(contract.min_packet_length as u64, 64).into(),
            var("packet_length").into(),
        ));
        solver.assert(E::Bvule(
            var("packet_length").into(),
            bits64(limits.packet_capacity as u64, 64).into(),
        ));
        for name in contract.fixed_inputs.keys() {
            if !declarations.contains_key(name) {
                return Err(format!("unknown contract input {name}"));
            }
        }
        let mut ownership = None;
        if let Some(map) = &limits.map {
            ownership = map
                .hash_ownership(&mut solver, |name, width| {
                    match contract.fixed_inputs.get(name) {
                        Some(n) => bv(*n, width),
                        None => Value::Symbolic(declarations[name].0),
                    }
                })?
                .map(|expr| E::Var(solver.define_const(expr, SourceLoc::unknown())));
        }
        let mut engine = Self {
            ownership,
            solver,
            next_enum: 0,
            inputs: declarations,
            free,
            fixed: contract.fixed_inputs.clone(),
            replay_domain: None,
            replay_bindings: BTreeMap::new(),
            map: limits.map,
            packet_capacity: limits.packet_capacity as u64,
        };
        if !engine.sat(&E::Bool(true))? {
            return Err("empty legal input domain".into());
        }
        Ok(engine)
    }

    /// Names in the imported definitions have already been separated by
    /// forest and scope. Read them in binding order, never as bare source IDs.
    pub fn definitions(&self) -> impl Iterator<Item = &Def> {
        self.solver
            .trace()
            .to_vec()
            .into_iter()
            .rev()
            .filter_map(|event| match event {
                Event::Smt(def, ..) => Some(def),
                _ => None,
            })
    }

    pub fn map_slot(&self, i: usize, key: E) -> (E, E) {
        let input = |name: String| E::Var(self.inputs[&name].0);
        let selected = match self.map.as_ref().unwrap().kind {
            crate::whole_model::MapKind::Array => eq(key, bits64(i as u64, 32)),
            crate::whole_model::MapKind::Hash => and(
                eq(input(format!("map_present_{i}")), bits64(1, 1)),
                eq(key, input(format!("map_key_{i}"))),
            ),
        };
        (selected, input(format!("map_value_{i}")))
    }

    pub fn packet_byte(&self, offset: u64) -> E {
        E::Var(self.inputs[&format!("packet_{offset}")].0)
    }

    pub fn packet_length(&self) -> E {
        E::Var(self.inputs["packet_length"].0)
    }

    pub fn bind(&mut self, term: E) -> E {
        E::Var(self.solver.define_const(term, SourceLoc::unknown()))
    }

    // Synthesis variables are disjoint from contract inputs and native symbols.
    pub fn selector(&mut self) -> E {
        E::Var(self.solver.declare_const(Ty::Bool, SourceLoc::unknown()))
    }

    pub fn clear_selection(&mut self) {
        self.replay_domain = None;
    }

    pub fn width(&mut self, value: &E) -> Result<u32, String> {
        let E::Var(sym) = value else {
            return Err("unbound scalar".into());
        };
        self.solver
            .length(*sym)
            .filter(|n| (1..=64).contains(n))
            .ok_or_else(|| "unsupported observation sort".into())
    }

    /// R is the full guarded candidate mismatch. If R is impossible even
    /// with duplicate active keys, then ownership && R is impossible too.
    /// A satisfying assignment over this larger domain proves nothing.
    /// Keep all native definitions, branch guards, payloads and input pins.
    pub fn residual(&mut self, term: &E) -> Result<bool, String> {
        if self.ownership.is_some() && self.replay_domain.is_none() {
            match self.solver.check_sat_with(term, SourceLoc::unknown()) {
                SmtResult::Unsat => return Ok(false),
                SmtResult::Sat => (),
                SmtResult::Unknown => {
                    return Err("solver returned unknown without hash ownership".into());
                }
            }
        }
        self.sat(term)
    }

    /// All positive witnesses and coverage checks use the complete domain.
    /// This is also the only query that can supply a model for replay.
    pub fn sat(&mut self, term: &E) -> Result<bool, String> {
        let mut query = std::borrow::Cow::Borrowed(term);
        for restriction in self.replay_domain.iter().chain(&self.ownership) {
            query = std::borrow::Cow::Owned(and(restriction.clone(), query.into_owned()));
        }
        match self.solver.check_sat_with(&query, SourceLoc::unknown()) {
            SmtResult::Sat => Ok(true),
            SmtResult::Unsat => Ok(false),
            SmtResult::Unknown => Err("solver returned unknown".into()),
        }
    }

    pub fn exclude(&mut self, bad: E, reason: &str) -> Result<(), String> {
        match self.sat(&bad) {
            Ok(false) => Ok(()),
            Ok(true) => Err(reason.to_owned()),
            Err(e) => Err(format!("{reason} ({e})")),
        }
    }

    /// Only called after the unconditioned comparison. A replay assignment
    /// replaces the previous local assumption, not the common input domain.
    pub fn select(&mut self, assignment: &BTreeMap<String, u64>) -> Result<(), String> {
        // Cache only the binding of a previously checked total assignment.
        // The subsequent candidate query still runs under that binding.
        if let Some(binding) = self.replay_bindings.get(assignment) {
            self.replay_domain = Some(binding.clone());
            return Ok(());
        }
        if !assignment.keys().eq(self.inputs.keys()) {
            return Err("incomplete or extraneous replay inputs".into());
        }
        let mut constraints = Vec::new();
        for (key, &value) in assignment {
            let (symbol, width) = self.inputs[key];
            if width < 64 && value >= 1 << width {
                return Err(format!("out of range replay value for {key}"));
            }
            if let Some(pin) = self.fixed.get(key) {
                if *pin != value {
                    return Err(format!("replay changed the fixed input {key}"));
                }
            } else {
                constraints.push(eq(E::Var(symbol), bits64(value, width)));
            }
        }
        let binding = self.bind(combine(constraints, true));
        self.replay_domain = Some(binding.clone());
        if !self.sat(&E::Bool(true))? {
            return Err("replay input outside contract".into());
        }
        self.replay_bindings.insert(assignment.clone(), binding);
        Ok(())
    }

    /// Restore names in the same order used by Values::free_input.
    pub fn assignment(&self, values: Vec<u64>) -> Result<BTreeMap<String, u64>, String> {
        if values.len() != self.free.len() {
            return Err("incomplete model assignment".into());
        }
        let mut complete = self.fixed.clone();
        complete.extend(self.free.keys().cloned().zip(values));
        Ok(complete)
    }

    /// Called immediately after a SAT query. Model completion supplies all
    /// unused bytes so the same input can be pinned in an independent check.
    pub fn model(&self) -> Values<'_> {
        let mut model = Model::new(&self.solver);
        model.set_complete_model(true);
        Values {
            model,
            inputs: &self.free,
        }
    }
}

pub(super) struct Values<'a> {
    model: Model<'a, B129>,
    inputs: &'a BTreeMap<String, (Sym, u32)>,
}

impl Values<'_> {
    pub fn scalar(&mut self, exp: &E) -> Result<u64, String> {
        match self.model.get_exp(exp).map_err(|e| e.to_string())? {
            ModelVal::Exp(E::Bits64(v)) => Ok(v.lower_u64()),
            ModelVal::Exp(E::Bool(b)) => Ok(u64::from(b)),
            _ => Err("incomplete scalar witness".into()),
        }
    }

    /// Fixed assignments are reattached once, after edge selection.
    pub fn free_input(&mut self) -> Result<Vec<u64>, String> {
        self.inputs
            .values()
            .map(|&(sym, _)| self.scalar(&E::Var(sym)))
            .collect()
    }
}

fn same_sort(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Bool, Ty::Bool) | (Ty::RoundingMode, Ty::RoundingMode) => true,
        (Ty::BitVec(x), Ty::BitVec(y)) => x == y,
        (Ty::Enum(x), Ty::Enum(y)) => x == y,
        (Ty::Array(i, x), Ty::Array(j, y)) => same_sort(i, j) && same_sort(x, y),
        (Ty::Float(m, n), Ty::Float(r, s)) => (m, n) == (r, s),
        _ => false,
    }
}

// Enum names come from a model's own intern table. Isla's get_enum
// returns the first sort for a name, regardless of later cardinalities.
// Keep a stable fresh name per producer, but only authorize uses following
// the declaration in this particular prefix.
type EnumNames = HashMap<Name, (EnumId, usize)>;

fn import_sort(sort: &mut Ty, enums: &EnumNames) -> Result<(), String> {
    match sort {
        Ty::Enum(id) => {
            *id = enums
                .get(&id.to_name())
                .ok_or("undeclared native enum sort")?
                .0;
        }
        Ty::Array(index, element) => {
            import_sort(index, enums)?;
            import_sort(element, enums)?;
        }
        Ty::Bool | Ty::BitVec(_) | Ty::Float(..) | Ty::RoundingMode => {}
    }
    Ok(())
}

/// An independent namespace for each side and each determinacy check.
/// Retain common definitions within a forest, including across siblings.
pub(super) struct Scope<'a, S: NativeScope> {
    entry: &'a S,
    definitions: HashMap<(S::Id, Sym), (Sym, Option<E>)>,
    sorts: HashMap<(S::Id, Sym), &'a Ty>,
    enums: EnumNames,
    projected: HashSet<(S::Id, Sym)>,
    // Record each declaration once, in first-use order. The scope identity
    // disambiguates sibling prefixes that reuse a native symbol number.
    pub private: Vec<((S::Id, Sym), Ty, Sym)>,
    pub pins: HashMap<(S::Id, Sym), (Ty, E)>,
}

pub(super) struct Imported {
    pub guard: E,
    names: HashMap<Sym, Sym>,
    enums: EnumNames,
}

impl Imported {
    fn rename(&self, term: &E) -> Result<E, String> {
        let mut term = crate::whole_model::local_relation::rename(term, &self.names)?;
        let mut error = None;
        term.modify(&mut |e| match e {
            E::Enum(literal) => match self.enums.get(&literal.enum_id.to_name()) {
                Some(&(id, n)) if literal.member < n => literal.enum_id = id,
                Some(_) => error = Some("out of range native enum member"),
                None => error = Some("undeclared native enum literal"),
            },
            E::App(..) => error = Some("unsupported native function application"),
            _ => {}
        });
        match error {
            Some(reason) => Err(reason.into()),
            None => Ok(term),
        }
    }

    pub fn value(&self, engine: &mut Engine<'_>, value: &Value) -> Result<E, String> {
        let term = engine.bind(self.rename(&value_smt(value)?)?);
        engine.width(&term)?;
        Ok(term)
    }
}

impl<'a, S: NativeScope> Scope<'a, S> {
    pub fn new(entry: &'a S) -> Self {
        Self {
            entry,
            definitions: HashMap::new(),
            sorts: HashMap::new(),
            enums: EnumNames::new(),
            projected: HashSet::new(),
            private: vec![],
            pins: HashMap::new(),
        }
    }

    fn link_enum(
        &mut self,
        engine: &mut Engine<'_>,
        name: Name,
        size: usize,
    ) -> Result<(EnumId, usize), String> {
        if size == 0 || u32::try_from(size).is_err() {
            return Err("invalid native enum cardinality".into());
        }
        if let Some(&(id, old)) = self.enums.get(&name) {
            if old != size {
                return Err("inconsistent native enum cardinality".into());
            }
            return Ok((id, old));
        }
        let fresh = Name::from_u32(engine.next_enum);
        engine.next_enum = engine
            .next_enum
            .checked_add(1)
            .ok_or("enum name space exhausted")?;
        let binding = (engine.solver.get_enum(fresh, size), size);
        self.enums.insert(name, binding);
        Ok(binding)
    }

    pub fn import(&mut self, engine: &mut Engine<'_>, prefix: &'a S) -> Result<Imported, String> {
        if !prefix.inputs().keys().eq(engine.inputs.keys()) {
            return Err("logical input vocabulary differs from the contract".into());
        }
        if prefix.inputs() != self.entry.inputs() {
            return Err("original input bindings changed after entry".into());
        }
        let mut inputs = HashMap::new();
        let mut guards = Vec::new();
        for (name, value) in prefix.inputs() {
            let (shared, width) = engine.inputs[name];
            match value {
                Value::Symbolic(native) => {
                    if prefix.symbol_scope(*native) != self.entry.symbol_scope(*native) {
                        return Err(format!(
                            "input {name} belongs to a different declaration scope"
                        ));
                    }
                    if inputs.insert(*native, (shared, width)).is_some() {
                        return Err(format!("aliased original input {name}"));
                    }
                }
                Value::Bits(bits) if bits.len() == width => {
                    if let Some(&pin) = engine.fixed.get(name) {
                        if pin != bits.lower_u64() {
                            guards.push(E::Bool(false));
                        }
                    } else {
                        guards.push(eq(E::Var(shared), value_smt(value)?))
                    }
                }
                _ => return Err(format!("invalid original input {name}")),
            }
        }
        let mut imported = Imported {
            guard: E::Bool(true),
            names: HashMap::new(),
            enums: EnumNames::new(),
        };
        let mut defs = prefix.definitions().peekable();
        let mut projected = None;
        while let Some(def) = defs.next() {
            let (name, body) = match def {
                Def::Assert(term) => {
                    guards.push(imported.rename(term)?);
                    continue;
                }
                Def::DefineEnum(name, size) => {
                    imported
                        .enums
                        .insert(*name, self.link_enum(engine, *name, *size)?);
                    continue;
                }
                Def::DeclareFun(..) => return Err("unsupported native function declaration".into()),
                Def::DeclareConst(name, _) => (*name, None),
                Def::DefineConst(name, term) => (*name, Some(imported.rename(term)?)),
            };
            let scope = prefix
                .symbol_scope(name)
                .ok_or_else(|| format!("missing scope for native symbol {name}"))?;
            let symbol = (scope, name);
            let declared = if let Def::DeclareConst(_, ty) = def {
                if let Some(old) = self.sorts.insert(symbol, ty)
                    && !same_sort(old, ty)
                {
                    return Err(format!("inconsistent declaration sort for {symbol:?}"));
                }
                // A reused declaration must still have its own sort in scope.
                let mut sort = ty.clone();
                import_sort(&mut sort, &imported.enums)?;
                Some(sort)
            } else {
                None
            };
            let shared = inputs.remove(&name);
            if let Some((_, width)) = shared
                && !matches!(def, Def::DeclareConst(_, Ty::BitVec(bits)) if *bits == width)
            {
                return Err(format!("wrong native declaration of input {name}"));
            }
            if projected == Some(name) || imported.names.contains_key(&name) {
                return Err(format!("rebound native symbol {name}"));
            }
            // The common contract already requires distinct live keys. Project
            // only an exact, isolated extension of those same original inputs.
            // Never put the witness in names. Any other use in a definition,
            // guard or event therefore fails the ordinary scope check.
            if shared.is_none()
                && projected.is_none()
                && let Def::DeclareConst(_, ty) = def
                && same_sort(ty, &maps::owner_sort())
                && let Some(Def::Assert(assertion)) = defs.peek()
                && let Some(map) = &engine.map
                && map.is_ownership(name, prefix.inputs(), assertion)?
                && assertion
                    .variables()
                    .iter()
                    .all(|v| *v == name || imported.names.contains_key(v))
            {
                if self.definitions.contains_key(&symbol) {
                    return Err(format!(
                        "ownership witness was previously observable: {symbol:?}"
                    ));
                }
                self.projected.insert(symbol);
                projected = Some(name);
                defs.next();
                continue;
            }
            if self.projected.contains(&symbol) {
                return Err(format!("ownership witness escaped its domain: {symbol:?}"));
            }
            let fresh = if let Some((v, old)) = self.definitions.get(&symbol) {
                if *old != body || shared.is_some_and(|(id, _)| id != *v) {
                    return Err(format!("inconsistent shared definition of {symbol:?}"));
                }
                *v
            } else {
                let v = match (declared, shared) {
                    (_, Some((v, _))) => v,
                    (Some(sort), None) => {
                        let id = if let Some((expected, value)) = self.pins.get(&symbol) {
                            if !same_sort(&sort, expected) {
                                return Err("private sort changed".into());
                            }
                            engine
                                .solver
                                .define_const(value.clone(), SourceLoc::unknown())
                        } else {
                            engine
                                .solver
                                .declare_const(sort.clone(), SourceLoc::unknown())
                        };
                        self.private.push((symbol, sort, id));
                        id
                    }
                    (None, None) => engine.solver.define_const(
                        body.clone().ok_or("missing definition")?,
                        SourceLoc::unknown(),
                    ),
                };
                self.definitions.insert(symbol, (v, body));
                v
            };
            imported.names.insert(name, fresh);
        }
        if !inputs.is_empty() {
            return Err("incomplete native scope".into());
        }
        imported.guard = engine.bind(combine(guards, true));
        Ok(imported)
    }
}

impl Engine<'_> {
    // Keep a seeded preference only if the entire path remains satisfiable.
    pub(super) fn diversify(&mut self, mut guard: E, mut seed: u64) -> Result<bool, String> {
        if !self.sat(&guard)? {
            return Ok(false);
        }
        let choices = self
            .free
            .values()
            .map(|&(sym, width)| {
                seed = seed
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                eq(E::Var(sym), bits64(seed >> (64 - width), width))
            })
            .collect::<Vec<_>>();
        // Most input bytes are unconstrained. Try a batch before splitting it.
        let mut batches = vec![choices.as_slice()];
        while let Some(batch) = batches.pop() {
            if batch.is_empty() {
                continue;
            }
            let query = and(guard.clone(), combine(batch.to_vec(), true));
            if self.sat(&query)? {
                guard = query;
            } else if batch.len() > 1 {
                let (left, right) = batch.split_at(batch.len() / 2);
                batches.extend([right, left]);
            }
        }
        self.sat(&guard)
    }
}
