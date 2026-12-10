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
    BoundAccess, Frame, MachineState, NativeObservation, State, Value, fresh_domains, name, reg,
};

pub type Expression = Exp<Sym>;

/// Numeric Isla symbols may be reused in siblings. The allocating scope is
/// part of a symbol's identity in the forest.
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
pub struct GlobalSymbol {
    pub scope: usize,
    pub native: Sym,
}

#[derive(Clone)]
pub struct GlobalRelation {
    pub original: Arc<BTreeMap<String, Value>>,
    pub symbols: HashMap<Sym, GlobalSymbol>,
    /// Latest definition of each persistent Sail ABI entity.
    pub state: BTreeMap<&'static str, Arc<Value>>,
    checkpoint: Checkpoint<B129>,
}

impl GlobalRelation {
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

    pub fn constraints(&self) -> impl Iterator<Item = &Expression> {
        let trace = fresh_domains::sat_prefix(&self.checkpoint);
        trace.into_iter().rev().filter_map(|event| match event {
            Event::Smt(Def::Assert(condition), ..) => Some(condition),
            _ => None,
        })
    }

    pub(super) fn checkpoint(&self) -> &Checkpoint<B129> {
        &self.checkpoint
    }

    pub(super) fn initial(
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
                .map(|native| (native, GlobalSymbol { scope: 0, native }))
                .collect(),
            state: entities
                .read(&state.frame)
                .map(|(key, value)| (key, Arc::new(value.clone())))
                .collect(),
            checkpoint: state.checkpoint().clone(),
        }
    }
}

/// One input interface is shared by all exits from the same evaluation. In
/// particular a source and an observation do not allocate independent inputs.
pub struct InputRelation {
    pub i: HashSet<Sym>,
    pub global: Arc<GlobalRelation>,
    pub mapping: HashMap<Sym, GlobalSymbol>,
}

impl InputRelation {
    pub(super) fn bind(global: Arc<GlobalRelation>) -> Arc<Self> {
        let mapping = global.symbols.clone();
        Arc::new(Self {
            i: mapping.keys().copied().collect(),
            global,
            mapping,
        })
    }
}

/// Output definitions and guards are the actual Isla suffix. P expands local
/// definitions until only input symbols remain. Constants are carried by the
/// state update or observation value, with no artificial output variable.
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
    pub(super) fn compose(
        scope: usize,
        input: &InputRelation,
        checkpoint: &Checkpoint<B129>,
        frame: Option<&Frame<'_>>,
        entities: &Entities,
        observations: &[NativeObservation],
        accesses: &[BoundAccess],
    ) -> Result<Self, String> {
        let events = suffix(input.global.checkpoint(), checkpoint)?;
        let mut mapping = input.mapping.clone();
        let mut definitions = Vec::new();
        let mut guards = Vec::new();
        let mut expressions = HashMap::new();
        for event in events.into_iter().rev() {
            let Event::Smt(def, ..) = event else { continue };
            if let Some(native) = symbol(event) {
                match mapping.entry(native) {
                    Entry::Vacant(entry) => {
                        entry.insert(GlobalSymbol { scope, native });
                    }
                    Entry::Occupied(_) => return Err(format!("native symbol {native} redefined")),
                }
            }
            match def {
                Def::Assert(guard) => guards.push(guard.clone()),
                Def::DefineConst(output, expression) => {
                    expressions.insert(*output, expression);
                }
                _ => {}
            }
            definitions.push(def.clone());
        }

        let mut state = input.global.state.clone();
        let mut updates = BTreeMap::new();
        for (key, value) in frame.into_iter().flat_map(|frame| entities.read(frame)) {
            if state.get(key).is_none_or(|prior| prior.as_ref() != value) {
                let value = Arc::new(value.clone());
                state.insert(key, Arc::clone(&value));
                updates.insert(key, value);
            }
        }

        let mut used = Default::default();
        for value in updates
            .values()
            .map(Arc::as_ref)
            .chain(observations.iter().flat_map(|event| event.fields.values()))
            .chain(accesses.iter().flat_map(access_values))
        {
            value.collect_symbolic_variables(&mut used);
        }
        let mut p = HashMap::new();
        let mut o = HashSet::new();
        for native in used {
            if input.i.contains(&native) {
                continue;
            }
            o.insert(native);
            expand(native, &input.i, &expressions, &mut p)?;
        }
        p.retain(|output, _| o.contains(output));
        let global = Arc::new(GlobalRelation {
            original: Arc::clone(&input.global.original),
            symbols: mapping.clone(),
            state,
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

fn access_values(access: &BoundAccess) -> impl Iterator<Item = &Value> {
    [&access.base, &access.offset]
        .into_iter()
        .chain(access.data.iter())
        .chain(access.key.iter())
        .chain(access.variable_offset.iter().map(|term| &term.operand))
}

fn expand(
    id: Sym,
    inputs: &HashSet<Sym>,
    definitions: &HashMap<Sym, &Expression>,
    expanded: &mut HashMap<Sym, Expression>,
) -> Result<(), String> {
    if inputs.contains(&id) || expanded.contains_key(&id) {
        return Ok(());
    }
    let mut expression = (*definitions
        .get(&id)
        .ok_or_else(|| format!("Sail output {id} has no definition over the local input"))?)
    .clone();
    for raw in expression.variables() {
        expand(raw, inputs, definitions, expanded)?;
    }
    expression.modify(&mut |exp| {
        if let Exp::Var(symbol) = exp
            && let Some(definition) = expanded.get(symbol)
        {
            *exp = definition.clone();
        }
    });
    expanded.insert(id, expression);
    Ok(())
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

pub(super) fn suffix<'a>(
    input: &Checkpoint<B129>,
    output: &'a Checkpoint<B129>,
) -> Result<Vec<&'a Event<B129>>, String> {
    let prefix = fresh_domains::sat_prefix(input);
    let mut trace = fresh_domains::sat_prefix(output);
    let count = trace
        .len()
        .checked_sub(prefix.len())
        .ok_or("short Isla exit trace")?;
    if !trace[count..]
        .iter()
        .zip(prefix)
        .all(|(&out, input)| std::ptr::eq(out, input))
    {
        return Err("Isla exit trace is not an extension of its bound input".into());
    }
    trace.truncate(count);
    Ok(trace)
}

pub(super) struct Entities(Vec<(&'static str, Name)>);

impl Entities {
    pub(super) fn new(shared: &State<'_>) -> Result<Self, String> {
        // Step-persistent register, storage and helper state of the typed XDP ABI.
        let entities = [
            "xdp_pc",
            "xdp_regs",
            "xdp_len",
            "xdp_packet",
            "xdp_ctx_extra",
            "xdp_stack",
            "xdp_packet_base",
            "xdp_packet_extent",
            "xdp_ctx_base",
            "xdp_stack_top",
            "xdp_map_keys",
            "xdp_map_values",
            "xdp_map_present",
            "xdp_map_base",
            "xdp_map_values_base",
            "xdp_map_entries",
            "xdp_map_id",
            "xdp_map_is_array",
            "xdp_map_value_width",
            "xdp_last_map_ptr",
            "xdp_last_map_key",
            "xdp_lookup_target",
            "xdp_rodata_base",
            "xdp_rodata_len",
            "xdp_rodata",
        ];
        Ok(Self(
            entities
                .into_iter()
                .map(|key| Ok((key, name(shared, key)?)))
                .collect::<Result<_, String>>()?,
        ))
    }

    fn read<'f>(&self, frame: &'f Frame<'_>) -> impl Iterator<Item = (&'static str, &'f Value)> {
        self.0
            .iter()
            .filter_map(|&(key, id)| Some((key, reg(frame, id)?)))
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
        for &(key, id) in &self.0 {
            if let Some(value) = global.state.get(key) {
                state
                    .frame
                    .regs_mut()
                    .assign(id, value.as_ref().clone(), shared);
            }
        }
        state.checkpoint = global.checkpoint.clone();
        Ok(())
    }
}
