//! Project a native call against a formal frame. Inputs, writes, guards,
//! fork identities, step disposition and the case partition all come
//! from the same run. No arrival assertion enters this compiler.
use super::*;
use crate::whole_model::inference::SailInstruction;
use isla_lib::smt::smtlib::Exp;

impl NativeCase {
    pub(super) fn compile(
        eval: &Evaluator<'_, '_>,
        instruction: SailInstruction,
        tag: u64,
        selector: Option<ebpf::AccessRule>,
        conditional: bool,
    ) -> Result<Self, String> {
        let shared = eval.shared;
        let address = instruction.pc;
        let bound;
        let formals = match &eval.abi {
            abi::Abi::Typed(template) => {
                bound = Formals::for_object(shared, template, tag, selector)?;
                &bound
            }
            abi::Abi::Registers(machine) => &machine.formals,
        };
        let mut frame = unfreeze_frame(&freeze_frame(&formals.frame));
        frame.regs_mut().assign(eval.pc, bv(address, 64), shared);
        if let Some((key, width)) = eval.abi.interface().architectural_pc {
            frame
                .regs_mut()
                .assign(name(shared, key)?, bv(address, width), shared);
        }
        eval.abi.select_site(address, &mut frame)?;
        let layout = eval.abi.bank(shared)?;
        let gprs = name(shared, "xdp_regs")?;
        let business_key = if tag == 5 {
            let key = name(shared, ebpf::LOOKUP_KEY)?;
            Some(Value::Symbolic(
                *formals
                    .slots
                    .iter()
                    .find(|(slot, _)| slot.register == key)
                    .ok_or("missing map key operand")?
                    .1,
            ))
        } else {
            None
        };
        let mut trace_events = Vec::new();
        let mut event_ids = HashMap::new();
        let mut retained = Vec::new();

        let exits = step::invoke(
            shared,
            &frame,
            &eval.task,
            formals.start.clone(),
            instruction,
            eval.isa,
            |outcome, solver| -> Result<NativeExit, String> {
                let end = smt::checkpoint(solver);
                let trace = inference::suffix(&formals.start, &end)?;
                let mut registers = BTreeSet::new();
                for event in &trace {
                    if let Event::WriteReg(id, ..) = event {
                        registers.insert(*id);
                    }
                }
                let (profile, trace) =
                    eval.abi
                        .projection(shared, &frame, outcome.as_ref().ok(), trace)?;
                let mut callbacks = trace::Callbacks::new(&trace);
                let mut definitions = Vec::new();
                let mut written_gprs = BTreeSet::new();
                let mut executing = false;
                let mut loaded = false;
                let mut events = Vec::new();
                let mut used_inputs = Default::default();
                let mut frame_writes = BTreeMap::new();
                let mut actions = trace::Actions::new(business_key.clone(), tag, selector);
                for raw in trace {
                    let Some(event) = callbacks.normalize(raw)? else {
                        continue;
                    };
                    match event.as_ref() {
                        Event::Smt(definition, ..) => {
                            match definition {
                                Def::DeclareFun(..) => {
                                    return Err("unexpected function in native step".into());
                                }
                                Def::DeclareConst(..) if layout.is_none() => {
                                    return Err("private choice requires live execution".into());
                                }
                                Def::DefineConst(_, Exp::Select(..) | Exp::Store(..))
                                    if layout.is_none() =>
                                {
                                    return Err("requires live storage".into());
                                }
                                Def::Assert(term) | Def::DefineConst(_, term) => {
                                    term.collect_variables(&mut used_inputs)
                                }
                                _ => (),
                            }
                            definitions.push(definition.clone());
                        }
                        Event::ReadReg(register, _, value) => {
                            if let Some(layout) = &layout {
                                if executing && layout.gprs.contains_key(register) {
                                    value.collect_symbolic_variables(&mut used_inputs);
                                }
                                continue;
                            }
                            value.collect_symbolic_variables(&mut used_inputs);
                        }
                        Event::WriteReg(register, path, value) => {
                            if let Some(layout) = &layout {
                                if *register == layout.observe {
                                    executing = *value == Value::Bool(true);
                                    loaded |= executing;
                                }
                                if loaded && let Some(&index) = layout.gprs.get(register) {
                                    written_gprs.insert(index);
                                }
                                if !shared.symtab.to_str(*register).starts_with("zxdp_")
                                    || *register == gprs
                                {
                                    continue;
                                }
                                if path.is_empty() {
                                    // A native memory callback can update a register
                                    // in the trace but not in the calling frame.
                                    frame_writes.insert(*register, value.clone());
                                }
                            }
                            value.collect_symbolic_variables(&mut used_inputs);
                        }
                        Event::Fork(_, condition, ..) => {
                            used_inputs.insert(*condition);
                        }
                        Event::ReadMem { .. } | Event::WriteMem { .. } => {
                            event.collect_memory_symbolic_variables(&mut used_inputs);
                        }
                        _ => continue,
                    }
                    // An equal last event after different slices is not a
                    // shared prefix. Retain checkpoints while interning.
                    let key = (events.last().copied(), std::ptr::from_ref(raw));
                    let id = *event_ids.entry(key).or_insert_with(|| {
                        let id = trace_events.len();
                        trace_events.push(event.into_owned());
                        id
                    });
                    events.push(id);
                    actions.record(id, &trace_events[id], definitions.len(), shared, &frame)?;
                }
                retained.push(end);
                if let Some(memory) = &actions.memory
                    && let LogicalObject::MapValue { business_key, .. } = &memory.key.object
                {
                    business_key.collect_symbolic_variables(&mut used_inputs);
                }
                let mut writes = BTreeMap::new();
                let mut target = None;
                let mut taken = None;
                let mut disposition = None;
                let fault = match outcome {
                    Ok(after) => {
                        target = reg(&after, eval.pc).and_then(as_u64);
                        disposition = Some(step::status(shared, &after)?);
                        if conditional && disposition == Some(0) {
                            taken = Some(step::direction(shared, &after)?);
                        }
                        let saved = registers.remove(&gprs);
                        for register in registers {
                            if let Some(layout) = &layout
                                && (layout.gprs.contains_key(&register)
                                    || (register == layout.dirty && !saved))
                            {
                                // A tentative change to a validity bit must
                                // not outlive a failed register commit.
                                continue;
                            }
                            if let std::collections::btree_map::Entry::Vacant(entry) =
                                frame_writes.entry(register)
                            {
                                let value =
                                    reg(&after, register).ok_or("missing written Sail register")?;
                                entry.insert(value.clone());
                            }
                        }
                        for (&slot, &symbol) in &formals.slots {
                            let value = if let Some(index) = slot.index {
                                if slot.register != gprs
                                    || !saved
                                    || (layout.is_some() && !written_gprs.contains(&index))
                                {
                                    continue;
                                }
                                let value = slot.read(&after)?;
                                if layout.is_none() && value == &Value::Symbolic(symbol) {
                                    continue;
                                }
                                value
                            } else {
                                let Some(value) = frame_writes.get(&slot.register) else {
                                    continue;
                                };
                                if layout.is_some() && value == &Value::Symbolic(symbol) {
                                    continue;
                                }
                                value
                            };
                            writes.insert(slot, value.clone());
                        }
                        if layout.is_some() {
                            for (entity, width) in [
                                ("xdp_last_map_key", 32),
                                ("xdp_last_map_hit", 1),
                                ("xdp_last_map_ptr", 64),
                            ] {
                                let register = name(shared, entity)?;
                                if let Some(value) = frame_writes.get(&register) {
                                    writes.insert(
                                        Slot {
                                            register,
                                            index: None,
                                            width,
                                            array: false,
                                        },
                                        value.clone(),
                                    );
                                }
                            }
                        }
                        after.get_exception().map(|(value, loc)| {
                            format!("model exception at {loc}: {}", value.to_string(shared))
                        })
                    }
                    Err(detail) => Some(detail),
                };
                for value in writes.values().chain(frame_writes.values()) {
                    value.collect_symbolic_variables(&mut used_inputs);
                }
                for definition in &definitions {
                    if let Def::DefineConst(id, _) | Def::DeclareConst(id, _) = definition {
                        used_inputs.remove(id);
                    }
                }
                let reads = formals
                    .slots
                    .iter()
                    .filter_map(|(&slot, &sym)| used_inputs.remove(&sym).then_some((slot, sym)))
                    .collect();
                if !used_inputs.is_empty() {
                    return Err("unbound local dependency in native step".into());
                }
                let trace::Actions {
                    memory,
                    candidates,
                    markers,
                    ..
                } = actions;
                Ok(NativeExit {
                    profile,
                    definitions,
                    reads,
                    writes,
                    target,
                    taken,
                    fault,
                    disposition,
                    memory,
                    candidates,
                    markers,
                    events,
                    frame_writes,
                })
            },
        )?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        if layout.is_none() {
            for (i, arm) in exits.iter().enumerate() {
                if !exits[..i]
                    .iter()
                    .all(|other| common_bindings(arm, other, &trace_events))
                {
                    return Err("diverging declarations before an Isla fork".into());
                }
            }
        }
        local_relation::check_partition(&exits)
            .map_err(|e| format!("Sail step {address:#x} object {tag}: {e}"))?;
        let mut inputs = BTreeMap::new();
        for exit in &exits {
            for (&slot, &symbol) in &exit.reads {
                if inputs.insert(slot, symbol).is_some_and(|old| old != symbol) {
                    return Err("inconsistent formal across Sail alternatives".into());
                }
            }
        }
        let register_names = inputs
            .keys()
            .chain(exits.iter().flat_map(|exit| exit.writes.keys()))
            .map(|slot| {
                (
                    slot.register,
                    isla_lib::zencode::decode(shared.symtab.to_str(slot.register)),
                )
            })
            .collect();
        let mut lookup_operands = BTreeMap::new();
        if tag == 5 {
            let register = selector
                .ok_or("map value case has no instruction access rule")?
                .base_register;
            for (entity, field) in [
                ("xdp_ebpf_map_pointer", LookupField::Result),
                (ebpf::LOOKUP_KEY, LookupField::BusinessKey),
            ] {
                let entity = name(shared, entity)?;
                if let Some(&slot) = inputs.keys().find(|slot| slot.register == entity) {
                    let source = Slot {
                        register: gprs,
                        index: Some(register),
                        width: 64,
                        array: false,
                    };
                    lookup_operands.insert(slot, LookupOperand { source, field });
                }
            }
        }
        let mut shared_prefixes = BTreeSet::new();
        for (index, exit) in exits.iter().enumerate() {
            for sibling in &exits[..index] {
                if let Some((&id, _)) = exit
                    .events
                    .iter()
                    .zip(&sibling.events)
                    .take_while(|(left, right)| left == right)
                    .last()
                {
                    shared_prefixes.insert(id);
                }
            }
        }
        Ok(Self {
            inputs,
            exits,
            lookup_operands,
            register_names,
            events: trace_events,
            shared_prefixes,
        })
    }
}

// Compaction may retain a different subset on each exit. Share a
// scope only if the same dynamic names must be allocated up to the
// first distinct fork. No private declaration is admitted here.
fn common_bindings(first: &NativeExit, other: &NativeExit, pool: &[Event<B129>]) -> bool {
    fn allocations(e: &&Event<B129>) -> bool {
        matches!(
            e,
            Event::Fork(..) | Event::Smt(Def::DefineConst(..) | Def::DefineEnum(..), ..)
        )
    }
    if first.profile.lazy != other.profile.lazy {
        return false;
    }
    let mut a = first.events.iter().map(|&id| &pool[id]).filter(allocations);
    let mut b = other.events.iter().map(|&id| &pool[id]).filter(allocations);
    loop {
        match (a.next(), b.next()) {
            (
                Some(Event::Smt(Def::DefineConst(x, e), ..)),
                Some(Event::Smt(Def::DefineConst(y, f), ..)),
            ) if x == y && e == f => {}
            (
                Some(Event::Smt(Def::DefineEnum(x, e), ..)),
                Some(Event::Smt(Def::DefineEnum(y, f), ..)),
            ) if x == y && e == f => {}
            (Some(Event::Fork(i, x, u, _)), Some(Event::Fork(j, y, v, _))) if i == j && x == y => {
                if u != v {
                    return true;
                }
            }
            (None, None) => return true,
            _ => return false,
        }
    }
}
