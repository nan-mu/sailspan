//! One operation is an existing native cut. No instruction is decoded or
//! evaluated here. Read the demanded outputs in parallel in the old state.
use super::*;
use crate::whole_model::access::LogicalObject;
use bits::Widths;
use isla_lib::smt::smtlib::Ty;

pub(super) struct Operation<'a> {
    pub choice: FactorChoice,
    pub exit: &'a NativeExit,
    flat: Option<NativeMemory>,
    access: &'a AccessTable,
    inputs: HashMap<Sym, Vec<Slot>>,
    width: Widths,
    position: Option<BytePosition>,
    condition: Requirements,
    has_condition: bool,
    lookup: &'a BTreeMap<Slot, LookupOperand>,
}

impl<'a> Operation<'a> {
    pub(super) fn new(
        choice: FactorChoice,
        case: &'a NativeCase,
        exit: &'a NativeExit,
        access: &'a AccessTable,
        position: Option<BytePosition>,
    ) -> Self {
        let mut inputs = HashMap::<Sym, Vec<Slot>>::new();
        let mut width = Widths::default();
        // Only the reads in this instruction establish the current end
        // of a copy chain. A formal symbol can survive many register moves.
        for u in exit.register_uses().filter(|u| !u.access.write) {
            if let Value::Symbolic(id) = u.access.value {
                inputs.entry(*id).or_default().push(u.slot);
                width.bind(*id, Ty::BitVec(u.slot.width));
            }
        }
        for (&slot, v) in &exit.operands {
            if let Value::Symbolic(id) = v {
                inputs.entry(*id).or_insert_with(|| vec![slot]);
                width.bind(*id, ty(slot));
            }
        }
        for (&slot, &id) in exit.origin.formal_inputs() {
            width.bind(id, ty(slot));
        }
        let mut has_condition = false;
        for d in &exit.definitions {
            match d {
                Def::DeclareConst(id, t) => width.bind(*id, t.clone()),
                Def::DefineConst(id, e) => width.infer(*id, e),
                Def::Assert(_) => has_condition = true,
                _ => (),
            }
        }
        let mut op = Self {
            flat: position
                .filter(|_| exit.deferred.is_some())
                .and_then(|at| exit.flat_interval(at)),
            choice,
            exit,
            access,
            inputs,
            width,
            position,
            has_condition,
            condition: Requirements::default(),
            lookup: &case.lookup_operands,
        };
        op.condition = op.guard(exit.definitions.len());
        op
    }

    fn trace(&self, target: &mut Requirements, mut need: HashMap<Sym, u128>) -> u128 {
        let load = self
            .exit
            .memory
            .as_ref()
            .or(self.flat.as_ref())
            .filter(|m| m.direction != Direction::Write);
        let mut payload = 0;
        // A load is the boundary between scalar equations and versioned
        // memory. Never expand its Select through an entire backing array.
        if let Some(m) = load
            && let Value::Symbolic(x) = m.value
            && let Some(bits) = need.remove(&x)
        {
            payload |= bits;
        }
        for d in self.exit.definitions.iter().rev() {
            if need.is_empty() {
                break;
            }
            if let Def::DefineConst(id, e) = d
                && let Some(bits) = need.remove(id)
            {
                if load.is_some_and(|m| m.value == Value::Symbolic(*id)) {
                    payload |= bits;
                } else {
                    self.width.propagate(e, bits, &mut need);
                }
            }
        }
        for (sym, bits) in need {
            if let Some(m) = load
                && m.value == Value::Symbolic(sym)
            {
                payload |= bits;
                continue;
            }
            if let Some(slots) = self.inputs.get(&sym) {
                for &slot in slots {
                    self.operand(target, slot, bits);
                }
            } else if let Some((&slot, _)) = self
                .exit
                .origin
                .formal_inputs()
                .iter()
                .find(|&(_, &id)| id == sym)
            {
                self.operand(target, slot, bits);
            } else {
                *target.carried.entry(sym).or_default() |= bits;
            }
        }
        if let (Some(m), Some(at)) = (load, self.position) {
            payload &= low(8 * u32::from(m.key.width));
            target.read(at, m.key.width, payload);
        }
        payload
    }

    fn operand(&self, target: &mut Requirements, slot: Slot, bits: u128) {
        if let Some(lookup) = self.lookup.get(&slot) {
            target.insert(lookup.source, u128::MAX);
            target.provenance = true;
        } else {
            target.insert(slot, bits);
        }
    }

    fn guard(&self, end: usize) -> Requirements {
        let mut r = Requirements::default();
        let mut need = HashMap::new();
        for d in self.exit.definitions.iter().take(end) {
            if let Def::Assert(e) = d {
                self.width.propagate(e, 1, &mut need);
            }
        }
        self.trace(&mut r, need);
        r
    }

    fn expression(&self, target: &mut Requirements, value: &Value, mask: u128) -> u128 {
        if mask == 0 {
            return 0;
        }
        let mut terms = HashMap::new();
        if let Ok(e) = crate::relation::value_smt(value) {
            self.width.propagate(&e, mask, &mut terms);
        } else {
            for sym in value.symbolic_variables() {
                terms.insert(sym, u128::MAX);
            }
        }
        self.trace(target, terms)
    }

    fn arguments(&self, incoming: &mut Demand) {
        let (id, handle, address) = self.access.isa.lookup_registers();
        for i in id.into_iter().chain([handle]) {
            if let Some(s) = self.access.live_slot(i) {
                incoming.value.insert(s, u128::MAX);
            }
        }
        if let Some(s) = self.access.live_slot(address) {
            incoming.address.insert(s, u128::MAX);
        }
        incoming.address.provenance = true;
    }

    fn address(&self, r: &mut Requirements, m: &NativeMemory) {
        r.provenance = true;
        self.expression(r, &m.address, u128::MAX);
        self.expression(r, &m.key.start, u128::MAX);
        if let Some(slot) = m
            .rule
            .and_then(|rule| self.access.live_slot(rule.base_register))
        {
            r.insert(slot, u128::MAX);
        }
        if let LogicalObject::MapValue { business_key, .. } = &m.key.object {
            self.expression(r, business_key, u128::MAX);
        }
    }

    pub(super) fn direct(&self, case: &NativeCase, candidate: usize) -> DirectDemand {
        let c = &self.exit.candidates[candidate];
        let lookup = matches!(c.kind, "helper_call" | "map_lookup");
        let mut current = Demand::default();
        let mut symbols = c
            .payload
            .symbolic_variables()
            .into_iter()
            .collect::<std::collections::HashSet<_>>();
        if c.kind == "finish" {
            if let Some(slot) = self.access.live_slot(self.access.isa.result_register()) {
                // Only the low 32 bits feed the published XDP action.
                current.value.insert(slot, low(32));
            }
        } else {
            if lookup {
                self.arguments(&mut current);
            }
            self.expression(&mut current.value, &c.payload, u128::MAX);
        }
        for v in case.fields_at(self.exit, c.event, c.kind == "map_lookup", self.access) {
            symbols.extend(v.symbolic_variables());
            // The register marker can include a handle, offset and key.
            // Keep the pointer result at membership even when it is
            // delivered separately from the marker's payload.
            if c.kind == "map_lookup" && !matches!(v, Value::Struct(_)) {
                self.expression(&mut current.value, v, u128::MAX);
            }
        }
        let at = self.point(
            c.event,
            c.prefix_definitions,
            current,
            symbols,
            !lookup && c.kind != "finish",
        );
        let key_read = if !lookup {
            KeyRead::NotApplicable
        } else if let Some(disposition @ 2..) = self.exit.disposition {
            KeyRead::StoppedBeforeRead { disposition }
        } else if self.exit.deferred.is_some() {
            // A potential dereference is retained at the ABI boundary.
            // Its byte interval becomes known only on the arriving arm.
            KeyRead::Read(Box::new(self.point(
                c.event,
                c.prefix_definitions,
                Demand::default(),
                c.payload.symbolic_variables().into_iter().collect(),
                true,
            )))
        } else if let Some(m) = &self.exit.memory
            && m.direction == Direction::LookupKey
        {
            if self.position.is_none() {
                KeyRead::OutsideContract
            } else if let Some((event, end)) = case.key_marker(self.exit) {
                let fields = case
                    .fields_at(self.exit, event, false, self.access)
                    .flat_map(Value::symbolic_variables)
                    .collect();
                KeyRead::Read(Box::new(self.point(
                    event,
                    end,
                    Demand::default(),
                    fields,
                    true,
                )))
            } else {
                KeyRead::Missing("missing native key-read marker")
            }
        } else if c.kind == "helper_call"
            && case.key_marker(self.exit).is_none()
            && let Some(disposition @ 2..) = self.exit.disposition
        {
            KeyRead::StoppedBeforeRead { disposition }
        } else {
            KeyRead::Missing("lookup has no bound native dereference")
        };
        DirectDemand {
            candidate,
            at,
            key_read,
        }
    }

    fn point(
        &self,
        event: usize,
        end: usize,
        mut inputs: Demand,
        mut free: std::collections::HashSet<Sym>,
        memory: bool,
    ) -> OperationDemand {
        inputs.condition.join(&self.guard(end));
        let mut read = 0;
        let mut written = 0;
        let mut request = None;
        if memory
            && let (Some(m), Some(at)) = (
                self.exit.memory.as_ref().or(self.flat.as_ref()),
                self.position,
            )
        {
            let mask = low(8 * u32::from(m.key.width));
            self.address(&mut inputs.address, m);
            self.address(&mut inputs.condition, m);
            if m.direction == Direction::Write {
                written = mask;
                self.expression(&mut inputs.value, &m.value, mask);
            } else {
                read = mask;
                inputs.value.read(at, m.key.width, mask);
            }
            for v in [&m.address, &m.key.start, &m.value] {
                free.extend(v.symbolic_variables());
            }
            if let LogicalObject::MapValue { business_key, .. } = &m.key.object {
                free.extend(business_key.symbolic_variables());
            }
            if let Some(r) = self.exit.origin.memory_requests().next() {
                free.insert(r.before);
                request = Some(r.at);
            }
        }
        for channel in [&inputs.value, &inputs.address, &inputs.condition] {
            for slot in channel.slots.keys() {
                if let Some(v) = self.exit.operands.get(slot) {
                    free.extend(v.symbolic_variables());
                }
            }
        }
        for d in self.exit.definitions[..end].iter().rev() {
            match d {
                Def::Assert(t) => free.extend(t.variables()),
                Def::DefineConst(x, t) if free.remove(x) => free.extend(t.variables()),
                _ => (),
            }
        }
        OperationDemand {
            scope: self.exit.scope,
            event,
            prefix_definitions: end,
            free,
            inputs,
            read,
            written,
            request,
        }
    }

    /// Kill all demanded results before adding any simultaneous input.
    fn transfer(&self, r: &mut Requirements, chosen: &mut Selected) -> bool {
        let mut need = std::mem::take(&mut r.carried);
        for (&slot, v) in &self.exit.writes {
            if let Some(mask) = r.slots.remove(&slot) {
                *chosen.outputs.entry(slot).or_default() |= mask;
                if let Ok(e) = crate::relation::value_smt(v) {
                    self.width.propagate(&e, mask, &mut need);
                } else {
                    for x in v.symbolic_variables() {
                        need.insert(x, u128::MAX);
                    }
                }
            }
        }
        let mut use_memory = false;
        if let (Some(at), Some(m)) = (
            self.position,
            self.exit.memory.as_ref().or(self.flat.as_ref()),
        ) && m.direction == Direction::Write
        {
            let bits = r.before_write(at, m.key.width);
            if bits != 0 {
                chosen.written |= bits;
                self.expression(r, &m.value, bits);
                use_memory = true;
            }
        }
        let read = self.trace(r, need);
        chosen.read |= read;
        use_memory || read != 0
    }

    pub(super) fn reverse(
        &self,
        mut incoming: Demand,
        root: Option<&DirectDemand>,
        last_cut: bool,
        chosen: &mut Selected,
    ) -> Demand {
        let m = self.exit.memory.as_ref().or(self.flat.as_ref());
        let data = self.transfer(&mut incoming.value, chosen);
        let addr = self.transfer(&mut incoming.address, chosen);
        let guard = self.transfer(&mut incoming.condition, chosen);
        if (data || addr || guard)
            && let Some(m) = m
        {
            self.address(&mut incoming.address, m);
        }
        if let Some(map) = self.exit.deferred.filter(|_| self.flat.is_none()) {
            use crate::whole_model::access::ObjectId::*;
            for req in [
                &mut incoming.value,
                &mut incoming.address,
                &mut incoming.condition,
            ] {
                for &slot in self.exit.operands.keys() {
                    self.operand(req, slot, low(slot.width));
                }
                for object in [Packet, Context, Stack, ReadOnly, MapValue(map)] {
                    req.bytes.insert(
                        BytePosition {
                            object,
                            offsets: None,
                            entry_frame: false,
                            map_key: None,
                        },
                        255,
                    );
                }
            }
            chosen.condition = true;
        }
        if let Some(seed) = root {
            chosen.observation = true;
            seed.at.inject(&mut incoming, chosen);
            if let KeyRead::Read(read) = &seed.key_read {
                // A second seed at the dereference. This is a union of
                // static requirements, not a conjunction of the guards.
                read.inject(&mut incoming, chosen);
            }
        }
        if !last_cut || root.is_none() {
            chosen.condition |= self.has_condition;
            incoming.condition.join(&self.condition);
            if let Some(m) = m {
                self.address(&mut incoming.condition, m);
                chosen.condition = true;
            }
        }
        for d in [
            &mut incoming.value,
            &mut incoming.address,
            &mut incoming.condition,
        ] {
            d.carried.retain(|&sym, &mut bits| {
                // Carried names are traced further only through the
                // predecessor of this very same Isla execution.
                if self.exit.origin.parent.is_none()
                    || self
                        .exit
                        .definitions
                        .iter()
                        .any(|d| matches!(d,Def::DeclareConst(x,_) if *x==sym))
                {
                    *chosen
                        .local_terms
                        .entry(self.choice)
                        .or_default()
                        .entry(sym)
                        .or_default() |= bits;
                    return false;
                }
                true
            });
        }
        incoming
    }
}

fn ty(slot: Slot) -> Ty {
    if slot.array {
        Ty::Array(Ty::BitVec(128).into(), Ty::BitVec(slot.width).into())
    } else {
        Ty::BitVec(slot.width)
    }
}
