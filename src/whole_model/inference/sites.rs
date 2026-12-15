//! Register observation positions before exploring any input history.
//! Only object-location facts flow here. Directions and the original
//! guarded expressions remain in the native program.
use super::*;
use crate::whole_model::{
    AccessTable, Transport,
    access::{Direction, LogicalObject},
    as_u64, local_relation,
};
use isla_lib::smt::{Sym, smtlib::Def};
use std::collections::VecDeque;
#[path = "sites/bounds.rs"]
mod bounds;
use bounds::Span;

/// A candidate of an existing native prefix under a structural incoming
/// edge. The choice also indexes the parent chain in its segment.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct SiteAlternative {
    pub source: Address,
    pub from: Option<Edge>,
    pub choice: FactorChoice,
    pub candidate: usize,
}

impl LocalProgram {
    pub fn site_prefix(&self, a: &SiteAlternative) -> Option<(&NativeExit, &NativeCandidate)> {
        let step = if let Some(source) = self.sources.get(&a.source) {
            source
                .factors
                .iter()
                .find(|f| f.instruction.pc == a.choice.pc)?
        } else {
            self.migrations.get(&a.choice.pc)?
        };
        let native = step
            .relation
            .as_ref()?
            .cases
            .get(&a.choice.case)?
            .exits
            .get(a.choice.exit)?;
        Some((native, native.candidates.get(a.candidate)?))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Word {
    definition: Option<FactorChoice>,
    value: Span,
}

type Cells = BTreeMap<Slot, Word>;
type Sites = BTreeMap<ObservationKey, BTreeSet<SiteAlternative>>;
type Reach = (Address, Option<Edge>, Vec<(Slot, Option<FactorChoice>)>);

/// One correlated environment. A loop can revisit a definition with a
/// different value. Retain the common constants, never pick a sample.
#[derive(Clone, Default)]
struct Local {
    cells: Cells,
    values: HashMap<Sym, Value>,
    bounds: HashMap<Sym, Span>,
}

impl Local {
    fn span(&self, v: &Value) -> Option<Span> {
        match v {
            Value::Symbolic(id) => self.bounds.get(id).copied(),
            Value::Bits(v) => {
                use isla_lib::bitvector::BV;
                as_u64(&Value::Bits(*v)).map(|x| Span::word(x, x, v.len()))
            }
            _ => None,
        }
    }
    fn set(&mut self, id: Sym, range: Span, width: u32) {
        if let Some(n) = range.number()
            && width <= 64
        {
            self.values.insert(id, bv(n, width));
        }
        self.bounds.insert(id, range);
    }

    fn extend(&mut self, native: &NativeExit) {
        for def in &native.definitions {
            if let Def::DefineConst(id, term) = def {
                if let Some(value) = local_relation::constant(term, &self.values) {
                    if let Ok(literal) = crate::relation::value_smt(&value)
                        && let Some(range) = bounds::enclose(&literal, &self.bounds)
                    {
                        self.bounds.insert(*id, range);
                    }
                    self.values.insert(*id, value);
                } else if let Some(range) = bounds::enclose(term, &self.bounds) {
                    self.bounds.insert(*id, range);
                }
            }
        }
    }
}

struct Layout<'a> {
    binding: &'a Binding,
    image: &'a Image,
    limits: &'a Limits,
    slots: BTreeMap<usize, Slot>,
    registers: BTreeSet<Slot>,
}

impl<'a> Layout<'a> {
    fn new(eval: &'a Evaluator, access: &AccessTable) -> Self {
        let slots = access
            .gprs()
            .iter()
            .filter_map(|r| {
                let root = r.root?;
                let (register, index) = if r.transfer == Some(Transport::LoadSave) {
                    (access.bank, Some(r.index))
                } else {
                    (root, None)
                };
                Some((
                    r.index,
                    Slot {
                        register,
                        index,
                        width: r.width,
                        array: false,
                    },
                ))
            })
            .collect::<BTreeMap<_, _>>();
        Self {
            binding: eval.binding,
            image: eval.image,
            limits: eval.limits,
            registers: slots.values().copied().collect(),
            slots,
        }
    }

    fn entry(&self) -> Cells {
        let mut result = Cells::new();
        let (context, stack) = self.binding.isa.entry_registers();
        for (index, value) in [
            (context, self.binding.ctx_base),
            (stack, self.binding.stack_top),
        ] {
            result.insert(
                self.slots[&index],
                Word {
                    definition: None,
                    value: Span::word(value, value, self.slots[&index].width),
                },
            );
        }
        result
    }

    /// These are the platform reservation ranges, not a second access
    /// check. Runtime length and active slots are never assumed here.
    fn permits(&self, m: &NativeMemory, address: Option<Span>) -> bool {
        let (base, len) = match m.key.object {
            LogicalObject::Packet => (self.binding.packet_base, self.limits.packet_extent()),
            LogicalObject::Context => (self.binding.ctx_base, 16),
            LogicalObject::Stack => (self.binding.stack_top - 1024, 1024),
            LogicalObject::ReadOnly => {
                let Some((base, bytes)) = &self.image.rodata else {
                    return false;
                };
                (*base, bytes.len() as u64)
            }
            LogicalObject::MapValue { id, .. } => {
                let (Some(map), Some(shape)) = (&self.binding.map, &self.limits.map) else {
                    return false;
                };
                if shape.id != id {
                    return false;
                }
                (map.values_base, 8 * shape.entries as u64)
            }
        };
        let n = m.key.width as u64;
        n <= len
            && address
                .is_none_or(|x| x.hi >= base as u128 && x.lo <= base as u128 + (len - n) as u128)
    }

    fn context_read(
        &self,
        next: &mut Local,
        native: &NativeExit,
        loaded: &Value,
        pointer: u64,
    ) -> bool {
        use isla_lib::{
            bitvector::b129::B129,
            smt::{
                self, Solver,
                smtlib::{Exp, bits64},
            },
            source_loc::SourceLoc,
        };
        let ctx = smt::Context::new(smt::Config::new());
        let mut q = Solver::<B129>::new(&ctx);
        for d in native.origin.definitions() {
            match d {
                Def::DefineEnum(t, n) => {
                    q.get_enum(*t, *n);
                }
                _ => q.add(d.clone()),
            }
        }
        for &sym in native.origin.formal_inputs().values() {
            if let Some(value) = next.values.get(&sym)
                && let Ok(constant) = crate::relation::value_smt(value)
            {
                q.assert(Exp::Eq(Exp::Var(sym).into(), constant.into()));
            }
        }
        // This is the read-only data field of the input ABI, independent
        // of packet length, packet bytes and current reachability.
        if let Value::Symbolic(id) = loaded
            && let Some(width @ (32 | 64)) = q.length(*id)
        {
            q.assert(Exp::Eq(Exp::Var(*id).into(), bits64(pointer, width).into()));
        } else if as_u64(loaded).is_some_and(|v| v != pointer) {
            return false;
        }
        let loc = SourceLoc::unknown();
        match q.check_sat(loc) {
            SmtResult::Unsat => return false,
            SmtResult::Unknown => return true,
            SmtResult::Sat => (),
        }
        for (slot, v) in &native.writes {
            if self.registers.contains(slot)
                && let Value::Symbolic(id) = v
            {
                let bad = Exp::Neq(Exp::Var(*id).into(), bits64(pointer, slot.width).into());
                if q.check_sat_with(&bad, loc) == SmtResult::Unsat {
                    next.set(*id, Span::word(pointer, pointer, slot.width), slot.width);
                }
            }
        }
        true
    }

    /// Fold only expressions that the native result actually defines.
    /// A load from the ABI's context data field supplies the packet base.
    /// Neither user-specified input bytes nor forward case choices enter.
    fn step(&self, prev: &Local, native: &NativeExit, choice: FactorChoice) -> Option<Local> {
        let mut next = prev.clone();
        if native.origin.parent.is_none() {
            for (slot, word) in &prev.cells {
                if let Some(&id) = native.origin.formal_inputs().get(slot) {
                    next.set(id, word.value, slot.width);
                }
            }
        }
        next.extend(native);
        if let Some(m) = &native.memory {
            let address = next.span(&m.address);
            if !self.permits(m, address) {
                return None;
            }
            if matches!(m.key.object, LogicalObject::Context)
                && m.direction == Direction::Read
                && m.key.width == 4
                && address.and_then(Span::number) == Some(self.binding.ctx_base)
            {
                let pointer = self.binding.packet_base & u64::from(u32::MAX);
                // Some implementations rebuild a load from a symbolic
                // fragment mask. Prove its actual destination from the
                // original definitions before transmitting a constant.
                if !self.context_read(&mut next, native, &m.value, pointer) {
                    return None;
                }
            }
        }
        // On a hit, the ABI supplies a slot in the one bound map. Keep
        // the choice that owns the hit. The payload's symbolic business
        // key and all subsequent stores still belong to that choice.
        if let Some(map) = &self.binding.map
            && let Some(shape) = &self.limits.map
            && native
                .candidates
                .iter()
                .any(|c| c.kind == "map_lookup" && c.hit == Some(true))
        {
            let ret = self.slots[&self.binding.isa.result_register()];
            if let Some(Value::Symbolic(id)) = native.writes.get(&ret) {
                let end = map.values_base + 8 * (shape.entries as u64 - 1);
                next.set(*id, Span::word(map.values_base, end, ret.width), ret.width);
            }
        }
        for (slot, value) in &native.writes {
            if !self.registers.contains(slot) {
                continue;
            }
            if let Some(value) = next.span(value) {
                next.cells.insert(
                    *slot,
                    Word {
                        definition: Some(choice),
                        value,
                    },
                );
            } else {
                next.cells.remove(slot);
            }
        }
        Some(next)
    }
}

fn collect(
    layout: &Layout,
    steps: &[LocalStep],
    start: Address,
    from: Option<Edge>,
    cells: &Cells,
    sites: &mut Sites,
) -> BTreeSet<Cells> {
    let entry = Local {
        cells: cells.clone(),
        ..Default::default()
    };
    let mut earlier = BTreeMap::new();
    for step in steps {
        let mut next = BTreeMap::new();
        let pc = step.instruction.pc;
        let Some(relation) = &step.relation else {
            continue;
        };
        for (&case, branch) in &relation.cases {
            for (exit, native) in branch.exits.iter().enumerate() {
                if native.candidates.is_empty() && native.disposition != Some(0) {
                    continue;
                }
                let previous = match native.origin.parent {
                    Some(parent) => {
                        let Some(state) = earlier.get(&parent) else {
                            continue;
                        };
                        state
                    }
                    None => &entry,
                };
                let choice = FactorChoice { pc, case, exit };
                let state = layout.step(previous, native, choice);
                for (index, action) in native.candidates.iter().enumerate() {
                    // A request precedes the checked memory operand. Its
                    // occurrence cannot be refuted by a later invalid key.
                    if state.is_none() && !matches!(action.kind, "helper_call" | "finish") {
                        continue;
                    }
                    let key = ObservationKey {
                        pc,
                        ordinal: action.ordinal,
                        kind: action.kind,
                    };
                    sites.entry(key).or_default().insert(SiteAlternative {
                        source: start,
                        from,
                        choice,
                        candidate: index,
                    });
                }
                if native.disposition == Some(0)
                    && let Some(state) = state
                {
                    next.insert(choice, state);
                }
            }
        }
        earlier = next;
    }
    earlier.into_values().map(|l| l.cells).collect()
}

pub(super) fn register(
    program: &LocalProgram,
    migrations: &BTreeMap<Address, Migration>,
    eval: &Evaluator,
) -> BTreeMap<ObservationKey, Vec<SiteAlternative>> {
    let mut sites = Sites::new();
    let access = eval.declarations.checked().expect("checked architecture");
    let layout = Layout::new(eval, access);
    for c in program.sources.values().flat_map(|s| &s.candidates) {
        if c.finish || c.helper {
            sites
                .entry(ObservationKey {
                    pc: c.pc,
                    ordinal: 0,
                    kind: if c.finish { "finish" } else { "helper_call" },
                })
                .or_default();
        }
    }
    let mut queue = VecDeque::from([(eval.image.entry, None, layout.entry())]);
    let mut seen = BTreeMap::<Reach, Cells>::new();
    let mut visited = BTreeSet::new();
    let mut roots = program.sources.keys().chain(program.migrations.keys());
    loop {
        let Some((pc, from, incoming)) = queue.pop_front() else {
            // A component with no incoming edge still has local semantics.
            let Some(&start) = roots.find(|pc| !visited.contains(*pc)) else {
                break;
            };
            queue.push_back((start, None, Cells::new()));
            continue;
        };
        visited.insert(pc);
        let identity = incoming
            .iter()
            .map(|(&s, w)| (s, w.definition))
            .collect::<Vec<_>>();
        let key = (pc, from, identity);
        let cells = match seen.entry(key) {
            std::collections::btree_map::Entry::Vacant(e) => e.insert(incoming),
            std::collections::btree_map::Entry::Occupied(e) => {
                let prior = e.into_mut();
                let before = prior.len();
                prior.retain(|slot, v| incoming.get(slot) == Some(v));
                if before == prior.len() {
                    continue;
                }
                prior
            }
        };
        let (steps, edges) = if let Some(s) = program.sources.get(&pc) {
            (s.factors.as_slice(), s.exits.as_slice())
        } else if let Some(m) = migrations.get(&pc) {
            (
                std::slice::from_ref(&program.migrations[&pc]),
                m.edges.as_slice(),
            )
        } else {
            continue;
        };
        // An incompatible binding has no normal outgoing value. Do not
        // invent an unconstrained successor beside a different, valid one.
        // Components with no supplied entry are handled separately above.
        let results = collect(&layout, steps, pc, from, cells, &mut sites);
        for output in results {
            for &edge in edges {
                if let Some(target) = edge.target {
                    queue.push_back((target, Some(edge), output.clone()));
                }
            }
        }
    }
    sites
        .into_iter()
        .map(|(k, choices)| (k, choices.into_iter().collect()))
        .collect()
}
