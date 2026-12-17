//! Register observation positions before exploring any input history.
//! Only object-location facts flow here. Directions and the original
//! guarded expressions remain in the native program.
use super::*;
use crate::whole_model::{
    AccessTable,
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
    scope: usize,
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
        if native.scope != a.scope {
            return None;
        }
        let action = native.candidates.get(a.candidate)?;
        let site = ObservationKey {
            pc: a.choice.pc,
            ordinal: action.ordinal,
            kind: action.kind,
        };
        self.sites
            .get(&site)?
            .contains(a)
            .then_some((native, action))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Word {
    definition: Option<FactorChoice>,
    value: Span,
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Cell {
    Register(Slot),
    Stack { address: u64, width: u8 },
    ActiveFrame,
}
type Cells = BTreeMap<Cell, Word>;
type Sites = BTreeMap<ObservationKey, BTreeSet<SiteAlternative>>;
type Positions = BTreeMap<FactorChoice, BytePosition>;
type Reach = (Address, Option<Edge>, Vec<(Cell, Option<FactorChoice>)>);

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
    length: isla_lib::ir::Name,
    link: Option<isla_lib::ir::Name>,
    registers: BTreeSet<Slot>,
}

impl<'a> Layout<'a> {
    fn new(eval: &'a Evaluator, access: &AccessTable) -> Self {
        let slots = access
            .gprs()
            .iter()
            .filter_map(|r| Some((r.index, access.live_slot(r.index)?)))
            .collect::<BTreeMap<_, _>>();
        Self {
            binding: eval.binding,
            length: access.length,
            link: access.link,
            image: eval.image,
            limits: eval.limits,
            registers: slots.values().copied().collect(),
            slots,
        }
    }

    fn thresholds(&self) -> Vec<u128> {
        let mut boundaries = Vec::new();
        let mut range = |base: u64, len: u64| {
            let start = u128::from(base);
            let end = start + u128::from(len);
            boundaries.extend([start.saturating_sub(1), start, end.saturating_sub(1), end]);
        };
        range(self.binding.ctx_base, 16);
        range(self.binding.packet_base, self.limits.packet_extent());
        range(self.binding.stack_top - 1024, 1024);
        if let Some((base, bytes)) = &self.image.rodata {
            range(*base, bytes.len() as u64);
        }
        if let (Some(map), Some(shape)) = (&self.binding.map, &self.limits.map) {
            range(map.values_base, 8 * shape.entries as u64);
        }
        boundaries
    }

    fn entry(&self) -> Cells {
        let mut result = Cells::new();
        let (context, stack) = self.binding.isa.entry_registers();
        for (index, value) in [
            (context, self.binding.ctx_base),
            (stack, self.binding.stack_top),
        ] {
            result.insert(
                Cell::Register(self.slots[&index]),
                Word {
                    definition: None,
                    value: Span::word(value, value, self.slots[&index].width),
                },
            );
        }
        result.insert(
            Cell::ActiveFrame,
            Word {
                definition: None,
                value: Span::word(self.binding.stack_top, self.binding.stack_top, 64),
            },
        );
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

    /// Save the address fact from this exact predecessor and native
    /// choice. Offsets are relative to the bound object, independent of
    /// the architecture's memory operation or byte-array representation.
    fn position(&self, m: &NativeMemory, local: &Local) -> BytePosition {
        let mut at = BytePosition::unknown(m);
        at.entry_frame = matches!(m.key.object, LogicalObject::Stack)
            && local.cells.contains_key(&Cell::ActiveFrame);
        let base = match &m.key.object {
            LogicalObject::Context => Some(self.binding.ctx_base),
            LogicalObject::Stack => Some(self.binding.stack_top),
            LogicalObject::Packet => Some(self.binding.packet_base),
            LogicalObject::ReadOnly => self.image.rodata.as_ref().map(|(p, _)| *p),
            LogicalObject::MapValue { business_key, .. } => {
                at.map_key = local.span(business_key).and_then(Span::number);
                None
            }
        };
        at.offsets = if let Some(base) = base {
            local.span(&m.address).and_then(|s| {
                let relative =
                    |x: u128| i64::try_from(i128::try_from(x).ok()? - i128::from(base)).ok();
                Some((relative(s.lo)?, relative(s.hi)?))
            })
        } else {
            local
                .span(&m.key.start)
                .and_then(|s| Some((s.lo.try_into().ok()?, s.hi.try_into().ok()?)))
        };
        at
    }

    fn key_outside_contract(&self, native: &NativeExit) -> bool {
        use isla_lib::{
            bitvector::b129::B129,
            smt::{
                self, Solver,
                smtlib::{Exp, bits64},
            },
            source_loc::SourceLoc,
        };
        let Some(candidate) = native.candidates.iter().find(|c| c.kind == "context_read") else {
            return false;
        };
        let Some((&slot, &length)) = native
            .origin
            .formal_inputs()
            .iter()
            .find(|(slot, _)| slot.register == self.length)
        else {
            return false;
        };
        let ctx = smt::Context::new(smt::Config::new());
        let mut q = Solver::<B129>::new(&ctx);
        for d in native
            .origin
            .inherited()
            .chain(native.definitions.iter().take(candidate.prefix_definitions))
        {
            match d {
                Def::DefineEnum(t, n) => {
                    q.get_enum(*t, *n);
                }
                _ => q.add(d.clone()),
            }
        }
        q.assert(Exp::Bvule(
            Exp::Var(length).into(),
            bits64(self.limits.packet_capacity as u64, slot.width).into(),
        ));
        q.check_sat(SourceLoc::unknown()) == SmtResult::Unsat
    }

    fn native_solver<'ctx>(
        &self,
        ctx: &'ctx isla_lib::smt::Context,
        native: &NativeExit,
        next: &Local,
    ) -> isla_lib::smt::Solver<'ctx, isla_lib::bitvector::b129::B129> {
        use isla_lib::{
            bitvector::b129::B129,
            smt::{Solver, smtlib::Exp},
        };
        let mut q = Solver::<B129>::new(ctx);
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
        q
    }

    /// A symbolic fragment can denote a single whole value. Only the
    /// refutation of every other value permits keeping a precise fact.
    fn stored_word(&self, native: &NativeExit, next: &Local, m: &NativeMemory) -> Option<Span> {
        use isla_lib::{
            bitvector::BV,
            smt::{self, Model, ModelVal, smtlib::Exp},
            source_loc::SourceLoc,
        };
        let width = 8 * u32::from(m.key.width);
        let range = next.span(&m.value).and_then(|r| r.extract(width - 1, 0));
        if range.is_some_and(|s| s.number().is_some()) {
            return range;
        }
        let ctx = smt::Context::new(smt::Config::new());
        let mut q = self.native_solver(&ctx, native, next);
        let loc = SourceLoc::unknown();
        let Ok(term) = crate::relation::value_smt(&m.value) else {
            return range;
        };
        let low = Exp::Extract(width - 1, 0, term.into());
        if q.check_sat(loc) != SmtResult::Sat {
            return range;
        }
        let value = {
            let mut model = Model::new(&q);
            model.set_complete_model(true);
            let Ok(ModelVal::Exp(Exp::Bits64(v))) = model.get_exp(&low) else {
                return range;
            };
            v
        };
        if q.check_sat_with(&Exp::Neq(low.into(), Exp::Bits64(value).into()), loc)
            == SmtResult::Unsat
        {
            return Some(Span::word(value.lower_u64(), value.lower_u64(), width));
        }
        range
    }

    /// A later read can recover an exact saved word in the same frame.
    /// A may-alias write always invalidates it. Disjoint writes leave it
    /// intact, even across an unrelated change of storage version.
    fn stack_effect(
        &self,
        next: &mut Local,
        native: &NativeExit,
        choice: FactorChoice,
        m: &NativeMemory,
        address: Option<Span>,
    ) -> bool {
        if !next.cells.contains_key(&Cell::ActiveFrame) {
            return true;
        }
        let width = m.key.width;
        if m.direction == Direction::Write {
            next.cells.retain(|k, _| match k {
                Cell::Stack {
                    address: base,
                    width: n,
                } => address.is_some_and(|a| {
                    a.lo >= *base as u128 + *n as u128
                        || a.hi.saturating_add(width as u128) <= *base as u128
                }),
                _ => true,
            });
        }
        let Some(address) = address.and_then(Span::number) else {
            return true;
        };
        let word = self.slots[&self.binding.isa.entry_registers().1].width;
        if u32::from(width) * 8 != word {
            return true;
        }
        let cell = Cell::Stack { address, width };
        match m.direction {
            Direction::Write => {
                if let Some(value) = self.stored_word(native, next, m) {
                    next.cells.insert(
                        cell,
                        Word {
                            definition: Some(choice),
                            value,
                        },
                    );
                }
            }
            Direction::Read => {
                if let Some(saved) = next.cells.get(&cell) {
                    return self.bind_read(next, native, &m.value, saved.value);
                }
            }
            Direction::LookupKey => (),
        }
        true
    }

    fn bind_read(
        &self,
        next: &mut Local,
        native: &NativeExit,
        loaded: &Value,
        range: Span,
    ) -> bool {
        use isla_lib::{
            smt::{
                self,
                smtlib::{Exp, bits64},
            },
            source_loc::SourceLoc,
        };
        let ctx = smt::Context::new(smt::Config::new());
        let mut q = self.native_solver(&ctx, native, next);
        // Apply a fixed context field or an intact prior store. Nothing
        // here depends on packet bytes, pins or a forward history.
        let (Ok(lo), Ok(hi)) = (u64::try_from(range.lo), u64::try_from(range.hi)) else {
            return true;
        };
        // A saved word can be the sum of a base and a bounded symbolic
        // displacement. Keep the enclosure, never substitute one endpoint.
        let outside = |id, width| {
            if lo == hi {
                Exp::Neq(Exp::Var(id).into(), bits64(lo, width).into())
            } else {
                Exp::Or(
                    Exp::Bvult(Exp::Var(id).into(), bits64(lo, width).into()).into(),
                    Exp::Bvugt(Exp::Var(id).into(), bits64(hi, width).into()).into(),
                )
            }
        };
        if let Value::Symbolic(id) = loaded
            && let Some(width @ (32 | 64)) = q.length(*id)
            && (hi as u128) < (1u128 << width)
        {
            q.assert(Exp::Not(outside(*id, width).into()));
            next.set(*id, Span::word(lo, hi, width), width);
        } else if as_u64(loaded).is_some_and(|v| !(lo..=hi).contains(&v)) {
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
                && (hi as u128) < (1u128 << slot.width)
                && q.check_sat_with(&outside(*id, slot.width), loc) == SmtResult::Unsat
            {
                next.set(*id, Span::word(lo, hi, slot.width), slot.width);
            }
        }
        true
    }

    /// A flat request has no object at extraction. Only a proven singleton
    /// address in the incoming layout can establish an exact byte position.
    fn locate_flat(&self, native: &NativeExit, local: &Local) -> Option<BytePosition> {
        if native.deferred.is_none() {
            return None;
        }
        let r = native.origin.memory_requests().next()?;
        let a = local.span(r.address)?.number()?;
        use crate::whole_model::access::ObjectId;
        let mut regions = vec![
            (
                ObjectId::Packet,
                self.binding.packet_base,
                self.limits.packet_extent(),
            ),
            (ObjectId::Context, self.binding.ctx_base, 16),
            (
                ObjectId::Stack,
                self.binding.stack_top.checked_sub(1024)?,
                1024,
            ),
        ];
        if let Some((base, bytes)) = &self.image.rodata {
            regions.push((ObjectId::ReadOnly, *base, bytes.len() as u64));
        }
        for (object, base, len) in regions {
            if a >= base && a.checked_add(r.bytes.into())? <= base.checked_add(len)? {
                let offset = i64::try_from(
                    i128::from(a)
                        - i128::from(if object == ObjectId::Stack {
                            self.binding.stack_top
                        } else {
                            base
                        }),
                )
                .ok()?;
                return Some(BytePosition {
                    object,
                    offsets: Some((offset, offset)),
                    entry_frame: object == ObjectId::Stack
                        && local.cells.contains_key(&Cell::ActiveFrame),
                    map_key: None,
                });
            }
        }
        None
    }
    /// Fold only expressions that the native result actually defines.
    /// A load from the ABI's context data field supplies the packet base.
    /// Neither user-specified input bytes nor forward case choices enter.
    fn step(&self, prev: &Local, native: &NativeExit, choice: FactorChoice) -> Option<Local> {
        let mut next = prev.clone();
        if native.origin.parent.is_none() {
            for (cell, word) in &prev.cells {
                if let Cell::Register(slot) = cell
                    && let Some(&id) = native.origin.formal_inputs().get(slot)
                {
                    next.set(id, word.value, slot.width);
                }
            }
        }
        next.extend(native);
        // The formal helper can take its packet arm with a length
        // larger than any legal input. Keep its request and raw case.
        // A successful external read is constrained by the guard at
        // that marker, before any lookup outcome or later instruction.
        if let Some(m) = &native.memory
            && m.direction == Direction::LookupKey
            && matches!(m.key.object, LogicalObject::Context)
            && self.key_outside_contract(native)
        {
            return None;
        }
        let bound = self
            .locate_flat(native, &next)
            .and_then(|at| native.flat_interval(at));
        if let Some(m) = native.memory.as_ref().or(bound.as_ref()) {
            let address = next.span(&m.address);
            if !self.permits(m, address) {
                return None;
            }
            if matches!(m.key.object, LogicalObject::Stack)
                && !self.stack_effect(&mut next, native, choice, m, address)
            {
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
                if !self.bind_read(
                    &mut next,
                    native,
                    &m.value,
                    Span::word(pointer, pointer, 32),
                ) {
                    return None;
                }
            }
        }
        if self
            .link
            .is_some_and(|r| native.frame_writes.get(&r) == Some(&Value::Bool(true)))
            || (self.link.is_some() && native.candidates.iter().any(|c| c.kind == "helper_call"))
        {
            next.cells.retain(|key, _| matches!(key, Cell::Register(_)));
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
                    Cell::Register(*slot),
                    Word {
                        definition: Some(choice),
                        value,
                    },
                );
            } else {
                next.cells.remove(&Cell::Register(*slot));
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
    positions: &mut Positions,
    ambiguous: &mut BTreeSet<FactorChoice>,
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
                if let (Some(m), Some(local)) = (&native.memory, &state) {
                    let at = layout.position(m, local);
                    positions
                        .entry(choice)
                        .and_modify(|p| p.include(at))
                        .or_insert(at);
                }
                let located = state
                    .as_ref()
                    .and_then(|local| layout.locate_flat(native, local));
                if native.deferred.is_some() {
                    if let Some(at) = located
                        && !ambiguous.contains(&choice)
                        && positions.get(&choice).is_none_or(|p| p.object == at.object)
                    {
                        positions
                            .entry(choice)
                            .and_modify(|p| p.include(at))
                            .or_insert(at);
                    } else {
                        positions.remove(&choice);
                        ambiguous.insert(choice);
                    }
                }
                for (index, action) in native.candidates.iter().enumerate() {
                    if let Some(at) = located {
                        use crate::whole_model::access::ObjectId;
                        let prefix = match at.object {
                            ObjectId::Stack => continue,
                            ObjectId::Packet => "packet_",
                            ObjectId::Context => "context_",
                            ObjectId::ReadOnly => "rodata_",
                            ObjectId::MapValue(_) => "map_",
                        };
                        if !action.kind.starts_with(prefix) {
                            continue;
                        }
                    }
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
                        scope: native.scope,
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
) -> (BTreeMap<ObservationKey, Vec<SiteAlternative>>, Positions) {
    let mut sites = Sites::new();
    let mut positions = Positions::new();
    let mut ambiguous = BTreeSet::new();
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
    let mut ordinary = BTreeSet::new();
    let mut feedback = BTreeMap::<Reach, Cells>::new();
    let mut edge_hits = BTreeMap::<(Address, Option<Edge>), usize>::new();
    let mut widened = BTreeMap::<(Address, Option<Edge>), Cells>::new();
    let thresholds = layout.thresholds();
    let mut visited = BTreeSet::new();
    let mut roots = program.sources.keys().chain(program.migrations.keys());
    const MAX_EXACT_PER_EDGE: usize = 8;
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
        let hits = edge_hits.entry((pc, from)).or_insert(0);
        // Every cycle in a finite, totally ordered position set has a
        // non-increasing edge. Only these need widening. Other joins
        // retain whole tuples up to a small per-edge budget before widening
        // into a single sound over-approximation per (pc, from) edge.
        let cells = if *hits >= MAX_EXACT_PER_EDGE {
            match widened.entry((pc, from)) {
                std::collections::btree_map::Entry::Vacant(e) => e.insert(incoming),
                std::collections::btree_map::Entry::Occupied(e) => {
                    let prior = e.into_mut();
                    let mut changed = false;
                    prior.retain(|slot, word| {
                        let Some(other) = incoming.get(slot) else {
                            changed = true;
                            return false;
                        };
                        let Some(wider) = word.value.widen(other.value, &thresholds) else {
                            changed = true;
                            return false;
                        };
                        if word.definition != other.definition {
                            changed |= word.definition.is_some();
                            word.definition = None;
                        }
                        changed |= wider != word.value;
                        word.value = wider;
                        true
                    });
                    if !changed {
                        continue;
                    }
                    prior
                }
            }
        } else if from.is_some_and(|edge: Edge| edge.source >= pc) {
            let identity = incoming.iter().map(|(&s, w)| (s, w.definition)).collect();
            match feedback.entry((pc, from, identity)) {
                std::collections::btree_map::Entry::Vacant(e) => {
                    *hits += 1;
                    e.insert(incoming)
                }
                std::collections::btree_map::Entry::Occupied(e) => {
                    let prior = e.into_mut();
                    let mut changed = false;
                    prior.retain(|slot, word| {
                        let Some(wider) = incoming
                            .get(slot)
                            .and_then(|w| word.value.widen(w.value, &thresholds))
                        else {
                            changed = true;
                            return false;
                        };
                        changed |= wider != word.value;
                        word.value = wider;
                        true
                    });
                    if !changed {
                        continue;
                    }
                    prior
                }
            }
        } else {
            if !ordinary.insert((pc, from, incoming.clone())) {
                continue;
            }
            *hits += 1;
            &incoming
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
        let results = collect(
            &layout,
            steps,
            pc,
            from,
            cells,
            &mut sites,
            &mut positions,
            &mut ambiguous,
        );
        for output in results {
            for &edge in edges {
                if let Some(target) = edge.target {
                    queue.push_back((target, Some(edge), output.clone()));
                }
            }
        }
    }
    (
        sites
            .into_iter()
            .map(|(k, choices)| (k, choices.into_iter().collect()))
            .collect(),
        positions,
    )
}

impl NativeExit {
    pub(in crate::whole_model) fn flat_interval(&self, at: BytePosition) -> Option<NativeMemory> {
        use crate::whole_model::access::{MemoryKey, ObjectId};
        let r = self.origin.memory_requests().next()?;
        let (lo, hi) = at.offsets?;
        if lo != hi {
            return None;
        }
        let object = match at.object {
            ObjectId::Packet => LogicalObject::Packet,
            ObjectId::Context => LogicalObject::Context,
            ObjectId::ReadOnly => LogicalObject::ReadOnly,
            ObjectId::Stack => LogicalObject::Stack,
            ObjectId::MapValue(_) => return None,
        };
        Some(NativeMemory {
            key: MemoryKey {
                object,
                start: bv(lo as u64, 64),
                width: r.bytes.try_into().ok()?,
            },
            rule: None,
            direction: if r.write {
                Direction::Write
            } else {
                Direction::Read
            },
            address: r.address.clone(),
            value: r.data.clone(),
            lookup_map: None,
        })
    }
}
