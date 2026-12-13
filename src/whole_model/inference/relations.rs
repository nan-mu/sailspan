use std::{
    collections::{BTreeMap, HashMap, HashSet, hash_map::Entry},
    sync::Arc,
};

use isla_lib::{
    bitvector::b129::B129,
    ir::Name,
    smt::{
        self, Checkpoint, Event, SmtResult, Solver, Sym,
        smtlib::{Def, Exp},
    },
    source_loc::SourceLoc,
};

use super::{
    BoundAccess, Frame, InputOperand, LocalOutput, LocalRecord, MachineState, OperandInterface,
    SailInterface, State, Transfer, Value,
    ebpf::{PointerOrigin, Registers, StackWrite},
    fresh_domains, reg,
};

use crate::model::name;

pub type Expression = Exp<Sym>;

/// Isla may reuse native IDs in siblings and independent forests. The scope
/// identifies their allocation in this process and is preserved by shared prefixes.
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
pub struct GlobalSymbol {
    pub scope: usize,
    pub native: Sym,
}

/// Intern declarations from one evaluation by native trace event identity.
/// Checkpoints hold the trace alive while sibling results are being composed.
#[derive(Default)]
pub(super) struct Definitions {
    pub(super) scopes: HashMap<*const Event<B129>, usize>,
}

impl Definitions {
    pub(super) fn reissued(
        &mut self,
        input: &Checkpoint<B129>,
        output: &Checkpoint<B129>,
        declared: &HashMap<Sym, usize>,
    ) -> Result<(), String> {
        for event in suffix(input, output)? {
            if let Some(sym) = symbol(event) {
                let scope = *declared
                    .get(&sym)
                    .ok_or("unassigned migration definition")?;
                self.scopes.insert(event, scope);
            }
        }
        Ok(())
    }

    fn scope(&mut self, event: &Event<B129>, fallback: usize) -> usize {
        *self.scopes.entry(event).or_insert(fallback)
    }
}

#[derive(Clone)]
pub struct GlobalRelation {
    pub original: Arc<BTreeMap<String, Value>>,
    pub symbols: HashMap<Sym, GlobalSymbol>,
    /// Latest definition of each persistent Sail ABI entity.
    pub state: BTreeMap<&'static str, Arc<Value>>,
    provenance: Option<Arc<Registers>>,
    checkpoint: Checkpoint<B129>,
}

impl GlobalRelation {
    pub(super) fn retains_state(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.original, &other.original)
            && self.state == other.state
            && self.retains_bindings(other)
            && match (&self.provenance, &other.provenance) {
                (None, None) => true,
                (Some(a), Some(b)) => a.same_bindings(b),
                _ => false,
            }
    }

    // Replaying an expression gives its definition a fresh local scope.
    // The two identifiers stay distinct in the forests. Only a deterministic
    // abbreviation with the same ordered definition over the same free
    // input declarations may have a different scope here.
    fn retains_bindings(&self, other: &Self) -> bool {
        let mut changed = HashSet::new();
        for (&native, old) in &other.symbols {
            let Some(new) = self.symbols.get(&native) else {
                return false;
            };
            if new.native != native || old.native != native {
                return false;
            }
            if new != old {
                changed.insert(native);
            }
        }
        if changed.is_empty() {
            return true;
        }
        if !crate::whole_model::continuation::same_conditions(self.checkpoint(), other.checkpoint())
        {
            return false;
        }
        for def in other.definitions() {
            if let Def::DefineConst(name, _) = def {
                changed.remove(name);
            }
        }
        changed.is_empty()
    }

    pub(super) fn bindings(&self) -> Option<&Registers> {
        self.provenance.as_deref()
    }

    /// Check a well-typed Boolean expression in this checkpoint's native IDs.
    /// Callers must establish their origin. Use `check_scoped` to verify identity.
    pub fn check(&self, condition: &Expression) -> Result<SmtResult, String> {
        if !condition
            .variables()
            .iter()
            .all(|v| self.symbols.contains_key(v))
        {
            return Err("query is not closed over the selected global scope".into());
        }
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, self.checkpoint.clone());
        Ok(solver.check_sat_with(condition, SourceLoc::unknown()))
    }

    /// Check a well-typed Boolean expression with explicit global symbol identities.
    pub fn check_scoped(&self, condition: &Exp<GlobalSymbol>) -> Result<SmtResult, String> {
        let native = condition.map_var(&mut |symbol: &GlobalSymbol| {
            if self.symbols.get(&symbol.native) != Some(symbol) {
                return Err("query uses a symbol from a different global scope".to_owned());
            }
            Ok(Exp::Var(symbol.native))
        })?;
        self.check(&native)
    }

    /// All native declarations, definitions and assertions from entry to
    /// this exact prefix, in solver order. Use `symbols` to distinguish
    /// native names from different scopes when combining two prefixes.
    pub fn definitions(&self) -> impl Iterator<Item = &Def> {
        let trace = fresh_domains::sat_prefix(&self.checkpoint);
        trace.into_iter().rev().filter_map(|event| match event {
            Event::Smt(definition, ..) => Some(definition),
            _ => None,
        })
    }

    pub fn constraints(&self) -> impl Iterator<Item = &Expression> {
        self.definitions()
            .filter_map(|definition| match definition {
                Def::Assert(condition) => Some(condition),
                _ => None,
            })
    }

    pub fn register_binding(&self, register: usize) -> Option<&super::ebpf::Register> {
        self.provenance.as_ref()?.binding(register)
    }

    pub fn register_dirty_mask(&self) -> Option<&Value> {
        self.state.get("ebpf_dirty_gprs").map(Arc::as_ref)
    }

    /// Writes preceding this relation's state, newest first.
    pub fn stack_writes(&self) -> impl Iterator<Item = &StackWrite> {
        self.provenance
            .iter()
            .flat_map(|registers| registers.stack_writes())
    }

    pub(super) fn checkpoint(&self) -> &Checkpoint<B129> {
        &self.checkpoint
    }

    pub(super) fn initial(
        scope: usize,
        original: BTreeMap<String, Value>,
        state: &MachineState<'_>,
        entities: &Entities,
    ) -> Self {
        let prefix = fresh_domains::sat_prefix(state.checkpoint());
        Self {
            original: Arc::new(original),
            symbols: prefix
                .into_iter()
                .filter_map(symbol)
                .map(|native| (native, GlobalSymbol { scope, native }))
                .collect(),
            state: entities.snapshot(&state.frame),
            provenance: state.provenance.clone().map(Arc::new),
            checkpoint: state.checkpoint().clone(),
        }
    }
}

/// Values and authority are jointly bound under one global checkpoint.
pub enum BoundOperand {
    Value(Arc<Value>),
    Provenance(Arc<Registers>),
    /// This potential map operand is inapplicable at entry.
    NoLookup,
}

/// One input interface is shared by all exits from the same evaluation. In
/// particular a source and an observation do not allocate independent inputs.
pub struct InputRelation {
    /// Free native symbols of the bound operand values, before choosing an
    /// exit. The global checkpoint and mapping still retain older names.
    pub i: HashSet<Sym>,
    pub global: Arc<GlobalRelation>,
    pub mapping: HashMap<Sym, GlobalSymbol>,
    pub operands: BTreeMap<InputOperand, BoundOperand>,
}

impl InputRelation {
    pub fn operand_value(&self, operand: InputOperand) -> Option<&Value> {
        match self.operands.get(&operand)? {
            BoundOperand::Value(value) => Some(value),
            _ => None,
        }
    }

    pub fn bindings(&self) -> Option<&Registers> {
        match self.operands.get(&InputOperand::Provenance)? {
            BoundOperand::Provenance(bindings) => Some(bindings),
            _ => None,
        }
    }

    pub(super) fn bind(global: Arc<GlobalRelation>) -> Arc<Self> {
        Self::with_operands(global, BTreeMap::new(), false, None)
    }

    pub(super) fn bind_operands(
        global: Arc<GlobalRelation>,
        interface: &OperandInterface,
        entities: &Entities,
    ) -> Result<Arc<Self>, String> {
        let operands = interface
            .inputs
            .iter()
            .map(|&operand| {
                let value = match operand {
                    InputOperand::Provenance => BoundOperand::Provenance(Arc::clone(
                        global
                            .provenance
                            .as_ref()
                            .ok_or("missing XDP entry bindings")?,
                    )),
                    InputOperand::Frame(slot) => {
                        let value = entities
                            .registers
                            .iter()
                            .find_map(|&(entity, register)| {
                                (register == slot.register).then_some(entity)
                            })
                            .and_then(|entity| global.state.get(entity))
                            .ok_or("source operand is absent from its global frame")?;
                        BoundOperand::Value(match slot.index {
                            None => Arc::clone(value),
                            Some(_) => Arc::new(slot.select(value)?.clone()),
                        })
                    }
                    InputOperand::Lookup { pointer, .. } => pointer
                        .value(global.provenance.as_deref())
                        .map(|value| BoundOperand::Value(Arc::new(value.clone())))
                        .unwrap_or(BoundOperand::NoLookup),
                };
                Ok((operand, value))
            })
            .collect::<Result<_, String>>()?;
        let may_restore = interface
            .selectors
            .values()
            .any(|rule| rule.width == 8 && matches!(rule.direction, super::ebpf::Direction::Read));
        let gprs = entities
            .registers
            .iter()
            .find_map(|&(entity, id)| (entity == "xdp_regs").then_some(id))
            .ok_or("missing GPR vector")?;
        let input = Self::with_operands(global, operands, may_restore, Some(gprs));
        if let Some(missing) = input.i.iter().find(|s| !input.mapping.contains_key(s)) {
            return Err(format!("unbound local input {missing}"));
        }
        Ok(input)
    }

    /// Before dispatch the static interface ranges over all possible source
    /// objects. Publish only the operands that reach a selected alternative
    /// at this arrival, taking the union *across* its sibling results. Keep
    /// the whole incoming state and do not specialize using any later guard.
    pub(super) fn at_arrival(
        mut self: Arc<Self>,
        factors: &[super::LocalStep],
        interface: &OperandInterface,
        exits: &[LocalOutput<'_>],
        entities: &Entities,
    ) -> Result<Arc<Self>, String> {
        if interface.live {
            Self::complete_live(&mut self, exits, entities)?;
            return Ok(self);
        }
        if exits.is_empty()
            || exits
                .iter()
                .any(|e| matches!(e.transfer, Transfer::Unresolved { .. }))
        {
            // An open prefix does not certify a complete selection.
            return Ok(self);
        }
        let mut selected = OperandInterface::default();
        for exit in exits {
            let p = super::SourceRelation::project_from(factors, interface, &exit.factors)
                .ok_or("invalid local factor sequence at arrival")?;
            selected.inputs.extend(p.i);
            for choice in &exit.factors {
                if let Some(&rule) = interface.selectors.get(&choice.pc) {
                    selected.selectors.insert(choice.pc, rule);
                }
            }
        }
        if selected.inputs == interface.inputs && selected.selectors == interface.selectors {
            return Ok(self);
        }
        if !selected.inputs.is_subset(&interface.inputs) {
            return Err("arrival requires an unbound entry operand".into());
        }
        Self::bind_operands(Arc::clone(&self.global), &selected, entities)
    }

    /// Live steps have no prior template for every operand. Complete the
    /// interface from all native alternatives before publishing this arrival.
    /// Inherited frame components which merely pass through are not reads.
    fn complete_live(
        input: &mut Arc<Self>,
        exits: &[LocalOutput<'_>],
        entities: &Entities,
    ) -> Result<(), String> {
        let entry = Arc::get_mut(input).ok_or("published a live input before binding")?;
        let mut used = Default::default();
        let mut prefix = |checkpoint: &Checkpoint<B129>,
                          state: &BTreeMap<&'static str, Arc<Value>>,
                          fields: Vec<&Value>|
         -> Result<(), String> {
            for (&key, value) in state {
                let prior = entry.global.state.get(key).map(Arc::as_ref);
                changed(prior, value, |v| v.collect_symbolic_variables(&mut used));
            }
            for value in fields {
                value.collect_symbolic_variables(&mut used);
            }
            // Walk backwards from the writes, observations and guards.
            // A direct register-to-register copy may have no SMT definition.
            for event in suffix(entry.global.checkpoint(), checkpoint)? {
                match event {
                    Event::ReadReg(_, _, v) => v.collect_symbolic_variables(&mut used),
                    Event::Smt(Def::Assert(term), ..) => term.collect_variables(&mut used),
                    Event::Smt(Def::DefineConst(k, term), ..) if used.contains(k) => {
                        term.collect_variables(&mut used)
                    }
                    _ => (),
                }
            }
            Ok(())
        };
        for exit in exits {
            let frame;
            let (checkpoint, state) = match &exit.transfer {
                Transfer::Continue { state, .. } => {
                    frame = entities.snapshot(&state.frame);
                    (state.checkpoint(), &frame)
                }
                Transfer::Terminate {
                    frame: out,
                    checkpoint,
                    ..
                } => {
                    frame = entities.snapshot(out);
                    (checkpoint, &frame)
                }
                Transfer::Unresolved {
                    checkpoint,
                    prefix: Some(state),
                    ..
                } => (checkpoint, &state.entities),
                Transfer::Unresolved {
                    checkpoint,
                    prefix: None,
                    ..
                } => (checkpoint, &entry.global.state),
            };
            let mut values: Vec<_> = exit.accesses.iter().flat_map(access_values).collect();
            if let Transfer::Terminate {
                fault: Some(fault), ..
            } = &exit.transfer
            {
                values.extend(fault.fields.values());
            }
            prefix(checkpoint, state, values)?;
            for record in &exit.records {
                let (cut, fields) = match record {
                    LocalRecord::Observation(o) => (&o.snapshot, o.event.fields.values().collect()),
                    LocalRecord::HelperKey(k) => (
                        &k.snapshot,
                        vec![&k.read.value, &k.read.key.start, &k.map_id],
                    ),
                };
                prefix(&cut.checkpoint, &cut.state.entities, fields)?;
            }
        }
        if used
            .iter()
            .any(|id| entry.mapping.contains_key(id) && !entry.i.contains(id))
        {
            let mut available = Default::default();
            for value in entry.global.state.values() {
                value.collect_symbolic_variables(&mut available);
            }
            entry.i.extend(
                used.into_iter()
                    .filter(|id| available.contains(id) && entry.mapping.contains_key(id)),
            );
        }
        Ok(())
    }

    fn with_operands(
        global: Arc<GlobalRelation>,
        operands: BTreeMap<InputOperand, BoundOperand>,
        may_restore: bool,
        gprs: Option<Name>,
    ) -> Arc<Self> {
        let mapping = global.symbols.clone();
        let mut live = Default::default();
        let mut include = |value: &Value| value.collect_symbolic_variables(&mut live);
        fn pointer_terms(binding: &super::ebpf::Register) -> Option<&super::ebpf::Pointer> {
            match binding {
                super::ebpf::Register::Pointer(pointer) => Some(pointer),
                _ => None,
            }
        }
        for (role, binding) in &operands {
            if let BoundOperand::Value(value) = binding {
                include(value);
            }
            // Restoring a register's authority also restores the captured
            // offset terms. A later write of the same GPR is unrelated.
            if let InputOperand::Frame(slot) = role
                && Some(slot.register) == gprs
                && let Some(pointer) = slot
                    .index
                    .and_then(|i| global.register_binding(i))
                    .and_then(pointer_terms)
            {
                pointer.sources().for_each(&mut include);
            }
        }
        if may_restore && let Some(registers) = global.provenance.as_ref() {
            // A full-width spill load depends on the intervening ranges
            // and on any pointer that can still reach it, not on a second
            // copy of stack bytes or on unrelated GPRs.
            for write in registers.stack_writes() {
                include(&write.offset);
                if let Some(pointer) = write.binding.as_ref().and_then(pointer_terms) {
                    pointer.sources().for_each(&mut include);
                }
            }
        }
        Arc::new(Self {
            i: live.into_iter().collect(),
            global,
            mapping,
            operands,
        })
    }
}

/// Each expression in P is evaluated under the ordered Isla definitions.
/// Keep intermediate names bound once, including shared memory versions.
/// Constants stay in the corresponding state value or observation.
#[derive(Clone)]
pub struct OutputRelation {
    pub o: HashSet<Sym>,
    pub p: HashMap<Sym, Expression>,
    pub guards: Vec<Expression>,
    pub definitions: Vec<Def>,
    pub updates: BTreeMap<&'static str, Arc<Value>>,
    pub mapping: HashMap<Sym, GlobalSymbol>,
    pub global: Arc<GlobalRelation>,
}

impl OutputRelation {
    pub(super) fn identity(input: &InputRelation) -> Self {
        Self {
            o: HashSet::new(),
            p: HashMap::new(),
            guards: Vec::new(),
            definitions: Vec::new(),
            updates: BTreeMap::new(),
            mapping: input.mapping.clone(),
            global: Arc::clone(&input.global),
        }
    }

    pub(super) fn record_prefix<'value>(
        scope: usize,
        definitions_by_event: &mut Definitions,
        input: &InputRelation,
        checkpoint: &Checkpoint<B129>,
        state_values: &BTreeMap<&'static str, Arc<Value>>,
        provenance: Option<&Registers>,
        projection: Option<(
            impl IntoIterator<Item = &'value Value>,
            &'value [BoundAccess],
        )>,
    ) -> Result<Self, String> {
        let events = suffix(input.global.checkpoint(), checkpoint)?;
        let mut mapping = input.mapping.clone();
        let mut definitions = Vec::new();
        let mut guards = Vec::new();
        let mut expressions = HashMap::new();
        // A path guard may refer to a private choice introduced here,
        // but cannot silently read a historical symbol outside the interface.
        let mut hidden = HashSet::new();
        let mut choices = HashSet::new();
        for &event in events.iter().rev() {
            let Event::Smt(def, ..) = event else { continue };
            if let Some(native) = symbol(event) {
                match mapping.entry(native) {
                    Entry::Vacant(entry) => {
                        entry.insert(GlobalSymbol {
                            scope: definitions_by_event.scope(event, scope),
                            native,
                        });
                    }
                    Entry::Occupied(_) => return Err(format!("native symbol {native} redefined")),
                }
            }
            let missing = |v: &Sym| {
                hidden.contains(v) || (!input.i.contains(v) && input.mapping.contains_key(v))
            };
            match def {
                Def::DeclareConst(name, _) => {
                    choices.insert(*name);
                }
                Def::Assert(guard) => {
                    if projection.is_some()
                        && let Some(id) = guard.variables().iter().find(|v| missing(v))
                    {
                        return Err(format!(
                            "Sail guard depends on {id} outside the local input"
                        ));
                    }
                    guards.push(guard.clone());
                }
                Def::DefineConst(output, expression) => {
                    let vars = expression.variables();
                    if vars.iter().any(missing) {
                        hidden.insert(*output);
                    } else if vars.iter().all(|v| {
                        input.i.contains(v) || choices.contains(v) || expressions.contains_key(v)
                    }) {
                        expressions.insert(*output, expression);
                    }
                }
                _ => {}
            }
            definitions.push(def.clone());
        }

        let mut state = input.global.state.clone();
        let mut updates = BTreeMap::new();
        for (&key, value) in state_values {
            if state.get(key).is_none_or(|prior| prior != value) {
                state.insert(key, Arc::clone(value));
                updates.insert(key, Arc::clone(value));
            }
        }

        let mut p = HashMap::new();
        let mut o = HashSet::new();
        if let Some((projected_values, accesses)) = projection {
            let mut used = Default::default();
            // A changed GPR vector also carries every untouched register.
            // Only changed components contribute to this local expression.
            for (&key, value) in &updates {
                changed(input.global.state.get(key).map(Arc::as_ref), value, |v| {
                    v.collect_symbolic_variables(&mut used)
                });
            }
            for value in projected_values
                .into_iter()
                .chain(accesses.iter().flat_map(access_values))
            {
                value.collect_symbolic_variables(&mut used);
            }
            for native in used {
                if input.i.contains(&native) || choices.contains(&native) {
                    // Fresh declarations are bound once by the retained
                    // ordered definitions, not by a cyclic assignment.
                    continue;
                }
                let expression = expressions.get(&native).ok_or_else(|| {
                    format!("Sail output {native} has no definition over the local input")
                })?;
                o.insert(native);
                p.insert(native, (*expression).clone());
            }
        }
        let global = Arc::new(GlobalRelation {
            original: Arc::clone(&input.global.original),
            symbols: mapping.clone(),
            state,
            provenance: provenance
                .map(|value| Arc::new(value.clone()))
                .or_else(|| input.global.provenance.clone()),
            checkpoint: checkpoint.clone(),
        });
        Ok(Self {
            o,
            p,
            guards,
            definitions,
            updates,
            mapping,
            global,
        })
    }
}

fn changed(prior: Option<&Value>, value: &Value, mut use_value: impl FnMut(&Value)) {
    match (prior, value) {
        (Some(Value::Vector(old)), Value::Vector(new)) if old.len() == new.len() => {
            for (before, after) in old.iter().zip(new) {
                if before != after {
                    use_value(after);
                }
            }
        }
        (Some(before), after) if before == after => (),
        _ => use_value(value),
    }
}

fn access_values(access: &BoundAccess) -> impl Iterator<Item = &Value> {
    let native_address = match access.origin.as_ref() {
        PointerOrigin::Native { address, .. } => Some(address),
        _ => None,
    };
    let lookup = match access.origin.as_ref() {
        PointerOrigin::Lookup { key, result, .. }
        | PointerOrigin::Native {
            address: result,
            business_key: Some(key),
        } => Some([key, result]),
        _ => None,
    };
    [&access.base, &access.offset]
        .into_iter()
        .chain(lookup.into_iter().flatten())
        .chain(native_address)
        .chain(access.data.iter())
        .chain(access.key.iter())
        .chain(access.variable_offset.iter().map(|term| &term.operand))
}

fn symbol(event: &Event<B129>) -> Option<Sym> {
    match event {
        Event::Smt(
            Def::DeclareConst(sym, _) | Def::DeclareFun(sym, _, _) | Def::DefineConst(sym, _),
            ..,
        ) => Some(*sym),
        _ => None,
    }
}

pub(in crate::whole_model::local) use crate::whole_model::fresh_domains::suffix;

pub(in crate::whole_model) struct Entities {
    registers: Vec<(&'static str, Name)>,
}

impl Entities {
    pub(super) fn new(
        shared: &State<'_>,
        interface: &'static SailInterface,
    ) -> Result<Self, String> {
        Ok(Self {
            registers: interface
                .entities
                .iter()
                .copied()
                .map(|key| Ok((key, name(shared, key)?)))
                .collect::<Result<_, String>>()?,
        })
    }

    fn read<'f>(&self, frame: &'f Frame<'_>) -> impl Iterator<Item = (&'static str, &'f Value)> {
        self.registers
            .iter()
            .filter_map(|&(key, id)| Some((key, reg(frame, id)?)))
    }

    pub(in crate::whole_model) fn snapshot(
        &self,
        frame: &Frame<'_>,
    ) -> BTreeMap<&'static str, Arc<Value>> {
        self.read(frame)
            .map(|(key, value)| (key, Arc::new(value.clone())))
            .collect()
    }

    pub(in crate::whole_model) fn apply_prefix_write(
        &self,
        state: &mut BTreeMap<&'static str, Arc<Value>>,
        register: Name,
        value: &Value,
    ) {
        // save_ebpf_state exports PC and GPRs together. A prefix without a
        // resolved successor still uses the incoming register bindings and
        // dirty mask, while keeping effects such as completed memory writes.
        if let Some(&(key, _)) = self.registers.iter().find(|&&(_, id)| id == register)
            && !matches!(key, "xdp_pc" | "xdp_regs" | "ebpf_dirty_gprs")
        {
            state.insert(key, Arc::new(value.clone()));
        }
    }

    /// The checkpoint and evaluated ABI frame must both be those represented
    /// by the composed global output at the next entry.
    pub(super) fn install<'a>(
        &self,
        state: &mut MachineState<'a>,
        global: &GlobalRelation,
        shared: &State<'a>,
    ) -> Result<(), String> {
        if !std::ptr::eq(state.checkpoint().trace(), global.checkpoint().trace())
            || self.read(&state.frame).any(|(key, value)| {
                global
                    .state
                    .get(key)
                    .is_none_or(|bound| bound.as_ref() != value)
            })
        {
            return Err("machine continuation disagrees with its composed global output".into());
        }
        for &(key, id) in &self.registers {
            if let Some(value) = global.state.get(key) {
                state
                    .frame
                    .regs_mut()
                    .assign(id, value.as_ref().clone(), shared);
            }
        }
        state.checkpoint = global.checkpoint.clone();
        // The source or migration binds provenance through InputRelation.
        Ok(())
    }
}

#[cfg(test)]
#[path = "t01/query.rs"]
mod query;

#[cfg(test)]
#[path = "mapping.rs"]
mod mapping;
