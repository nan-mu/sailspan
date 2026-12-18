//! Project a native call against a formal frame. Inputs, writes, guards,
//! fork identities, step disposition and the case partition all come
//! from the same run. No arrival assertion enters this compiler.
use super::*;
use crate::whole_model::inference::SailInstruction;

use super::execution::{Run, Slice};

#[derive(Default)]
struct Projection {
    events: Vec<Event<B129>>,
    ids: HashMap<(Option<usize>, *const Event<B129>), usize>,
    exits: Vec<NativeExit>,
}

fn aligned_stack_frame_regs(eval: &Evaluator<'_, '_>, steps: &[SailInstruction]) -> BTreeSet<Name> {
    if steps.len() < 2 || !matches!(eval.abi, abi::Abi::Registers(_)) {
        return BTreeSet::new();
    }
    let mut regs = BTreeSet::new();
    let mut count = 0usize;
    for step in steps {
        let w = step.word as u32;
        let rs1 = if (w & 0x3) == 0x3 {
            let op = w & 0x7f;
            let funct3 = (w >> 12) & 0x7;
            if (op == 0x03 || op == 0x23) && funct3 == 0x2 {
                Some((w >> 15) & 0x1f)
            } else {
                None
            }
        } else {
            let q = w & 0x3;
            let f3 = (w >> 13) & 0x7;
            match (q, f3) {
                (2, 2 | 6) => Some(2),
                (0, 2 | 6) => Some(8 + ((w >> 7) & 0x7)),
                _ => None,
            }
        };
        if let Some(r @ (2 | 8 | 21)) = rs1 {
            count += 1;
            let key = match r {
                2 => "x2",
                8 => "x8",
                21 => "x21",
                _ => unreachable!(),
            };
            if let Ok(id) = name(eval.shared, key) {
                regs.insert(id);
            }
        }
    }
    if count >= 2 { regs } else { BTreeSet::new() }
}

fn live_in_dirty_mask(eval: &Evaluator<'_, '_>, steps: &[SailInstruction]) -> u32 {
    if steps.len() < 2 || !matches!(eval.abi, abi::Abi::Registers(_)) {
        return 0;
    }
    let mut written: u32 = 1; // x0 is never dirty
    let mut live_in: u32 = 0;
    let use_reg = |r: u32, written: u32, live_in: &mut u32| {
        if r != 0 && (written & (1u32 << r)) == 0 {
            *live_in |= 1u32 << r;
        }
    };
    for step in steps {
        let w = step.word as u32;
        if (w & 0x3) == 0x3 {
            let op = w & 0x7f;
            let rd = (w >> 7) & 0x1f;
            let rs1 = (w >> 15) & 0x1f;
            let rs2 = (w >> 20) & 0x1f;
            match op {
                0x03 | 0x13 | 0x67 => {
                    use_reg(rs1, written, &mut live_in);
                    if rd != 0 {
                        written |= 1u32 << rd;
                    }
                }
                0x23 | 0x63 => {
                    use_reg(rs1, written, &mut live_in);
                    use_reg(rs2, written, &mut live_in);
                }
                0x33 => {
                    use_reg(rs1, written, &mut live_in);
                    use_reg(rs2, written, &mut live_in);
                    if rd != 0 {
                        written |= 1u32 << rd;
                    }
                }
                0x37 | 0x17 | 0x6f => {
                    if rd != 0 {
                        written |= 1u32 << rd;
                    }
                }
                0x0f => {}
                _ => {
                    live_in |= !written;
                    break;
                }
            }
        } else {
            let q = w & 0x3;
            let f3 = (w >> 13) & 0x7;
            let rd_full = (w >> 7) & 0x1f;
            let rs2_full = (w >> 2) & 0x1f;
            let rd_c = 8 + ((w >> 2) & 0x7);
            let rs1_c = 8 + ((w >> 7) & 0x7);
            match (q, f3) {
                (0, 0) => {
                    use_reg(2, written, &mut live_in);
                    written |= 1u32 << rd_c;
                }
                (0, 2) => {
                    use_reg(rs1_c, written, &mut live_in);
                    written |= 1u32 << rd_c;
                }
                (0, 6) => {
                    use_reg(rs1_c, written, &mut live_in);
                    use_reg(rd_c, written, &mut live_in);
                }
                (1, 0) => {
                    use_reg(rd_full, written, &mut live_in);
                    if rd_full != 0 {
                        written |= 1u32 << rd_full;
                    }
                }
                (1, 1) => {
                    written |= 1u32 << 1;
                }
                (1, 2) => {
                    if rd_full != 0 {
                        written |= 1u32 << rd_full;
                    }
                }
                (1, 3) => {
                    if rd_full == 2 {
                        use_reg(2, written, &mut live_in);
                    }
                    if rd_full != 0 {
                        written |= 1u32 << rd_full;
                    }
                }
                (1, 4) => {
                    use_reg(rs1_c, written, &mut live_in);
                    if ((w >> 10) & 0x3) == 0x3 {
                        use_reg(rd_c, written, &mut live_in);
                    }
                    written |= 1u32 << rs1_c;
                }
                (1, 5) => {}
                (1, 6 | 7) => {
                    use_reg(rs1_c, written, &mut live_in);
                }
                (2, 0) => {
                    use_reg(rd_full, written, &mut live_in);
                    if rd_full != 0 {
                        written |= 1u32 << rd_full;
                    }
                }
                (2, 2) => {
                    use_reg(2, written, &mut live_in);
                    if rd_full != 0 {
                        written |= 1u32 << rd_full;
                    }
                }
                (2, 4) => {
                    let bit12 = (w >> 12) & 1;
                    match (bit12, rs2_full == 0) {
                        (0, true) => use_reg(rd_full, written, &mut live_in),
                        (0, false) => {
                            use_reg(rs2_full, written, &mut live_in);
                            if rd_full != 0 {
                                written |= 1u32 << rd_full;
                            }
                        }
                        (1, true) => {
                            use_reg(rd_full, written, &mut live_in);
                            written |= 1u32 << 1;
                        }
                        (1, false) => {
                            use_reg(rd_full, written, &mut live_in);
                            use_reg(rs2_full, written, &mut live_in);
                            if rd_full != 0 {
                                written |= 1u32 << rd_full;
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                (2, 6) => {
                    use_reg(2, written, &mut live_in);
                    use_reg(rs2_full, written, &mut live_in);
                }
                _ => {
                    live_in |= !written;
                    break;
                }
            }
        }
    }
    live_in & !1u32
}

impl NativeRelation {
    pub(in crate::whole_model::local) fn compile_block(
        eval: &Evaluator<'_, '_>,
        steps: &[SailInstruction],
        selectors: &BTreeMap<u64, ebpf::AccessRule>,
        conditional: bool,
        notify: &mut dyn FnMut(inference::PreparationEvent),
    ) -> Result<Vec<Arc<Self>>, String> {
        use inference::PreparationEvent::*;
        use std::time::Instant;
        let pc = steps.first().ok_or("empty native source")?.pc;
        notify(Started {
            pc,
            instructions: steps.len(),
        });
        let local;
        let aligned_regs = aligned_stack_frame_regs(eval, steps);
        let clean_dirty_mask = live_in_dirty_mask(eval, steps);
        let formals = match &eval.abi {
            abi::Abi::Typed(template) => {
                let tags = if selectors.is_empty() {
                    &[][..]
                } else {
                    &[1, 2, 3, 4, 5][..]
                };
                local = Formals::for_tags(
                    eval.shared,
                    template,
                    tags,
                    selectors
                        .values()
                        .any(|r| r.direction == Direction::LookupKey),
                )?;
                &local
            }
            abi::Abi::Registers(machine) => {
                if aligned_regs.is_empty() && clean_dirty_mask == 0 {
                    &machine.formals
                } else {
                    let ctx = smt::Context::new(smt::Config::new());
                    let mut solver =
                        Solver::from_checkpoint(&ctx, machine.formals.start.clone());
                    for &reg_id in &aligned_regs {
                        if let Some(Value::Symbolic(sym)) = reg(&machine.formals.frame, reg_id) {
                            solver.assert(smt::smtlib::Exp::Eq(
                                Box::new(smt::smtlib::Exp::Extract(
                                    1,
                                    0,
                                    Box::new(smt::smtlib::Exp::Var(*sym)),
                                )),
                                Box::new(smt::smtlib::bits64(0, 2)),
                            ));
                        }
                    }
                    let frame = unfreeze_frame(&freeze_frame(&machine.formals.frame));
                    if clean_dirty_mask != 0
                        && let Ok(dirty_id) = name(eval.shared, "rv32_dirty_gprs")
                        && let Some(Value::Symbolic(sym)) = reg(&machine.formals.frame, dirty_id)
                    {
                        solver.assert(smt::smtlib::Exp::Eq(
                            Box::new(smt::smtlib::Exp::Bvand(
                                Box::new(smt::smtlib::Exp::Var(*sym)),
                                Box::new(smt::smtlib::bits64(u64::from(clean_dirty_mask), 32)),
                            )),
                            Box::new(smt::smtlib::bits64(0, 32)),
                        ));
                    }
                    local = Formals {
                        frame,
                        start: smt::checkpoint(&mut solver),
                        slots: machine.formals.slots.clone(),
                    };
                    &local
                }
            }
        };
        let start = Instant::now();
        let results = eval.run_block(steps, formals, selectors)?;
        if std::env::var_os("SAILSPAN_RULE_COUNTS").is_some()
            && matches!(eval.abi, abi::Abi::Registers(_))
        {
            let elapsed = start.elapsed();
            let mut seen = std::collections::HashSet::new();
            let mut totals = BTreeMap::new();
            for (_, cp) in &results {
                for event in fresh_domains::sat_prefix(cp) {
                    if let Event::Abstract { name, .. } = event
                        && crate::whole_model::rv32::reductions::evidence(
                            &eval.shared.symtab,
                            *name,
                        )
                        && seen.insert(std::ptr::from_ref(event))
                    {
                        *totals
                            .entry(eval.shared.symtab.to_str(*name))
                            .or_insert(0usize) += 1;
                    }
                }
            }
            eprintln!(
                "RULES pc={pc} instructions={} us={} paths={} hits={totals:?}",
                steps.len(),
                elapsed.as_micros(),
                results.len()
            );
        }
        notify(Executed {
            pc,
            paths: results.len(),
            elapsed: start.elapsed(),
        });
        let start = Instant::now();
        if results.is_empty() {
            return Err("empty native segment".into());
        }
        let mut columns: Vec<BTreeMap<u64, Projection>> =
            (0..steps.len()).map(|_| BTreeMap::new()).collect();
        let mut shared_cuts = HashMap::new();
        let access = eval.declarations.checked()?;
        let roles = Arc::new(eval.abi.roles(access));
        for (result, checkpoint) in &results {
            let mut frame = unfreeze_frame(&freeze_frame(&formals.frame));
            frame
                .regs_mut()
                .assign(eval.pc, bv(steps[0].pc, 64), eval.shared);
            if let Some((key, width)) = eval.abi.interface().architectural_pc {
                frame.regs_mut().assign(
                    name(eval.shared, key)?,
                    bv(steps[0].pc, width),
                    eval.shared,
                );
            }
            let mut run = Run::new(eval, steps, formals, checkpoint, roles.clone())?;
            let mut parent = None;
            if let Err(reason) = result {
                return Err(format!("unresolved native execution: {reason}"));
            }
            for (inst, column) in steps.iter().zip(&mut columns) {
                eval.abi.select_site(inst.pc, &mut frame)?;
                let before = unfreeze_frame(&freeze_frame(&frame));
                let Some(slice) = run.advance(parent, &mut frame)? else {
                    break;
                };
                if let Some(&prior) = shared_cuts.get(&slice.marker) {
                    parent = Some(prior);
                    continue;
                }
                let marker = slice.marker;
                let tag = slice.tag;
                let col = column.entry(tag).or_default();
                let exit = col.extract(
                    eval,
                    slice,
                    &before,
                    Ok(&frame),
                    selectors.get(&inst.pc).copied(),
                    conditional,
                )?;
                let choice = FactorChoice {
                    pc: inst.pc,
                    case: tag,
                    exit: col.exits.len(),
                };
                col.exits.push(exit);
                shared_cuts.insert(marker, choice);
                parent = Some(choice);
            }
        }
        // Event addresses are only interning keys during extraction.
        // Each retained NativeCut owns its checkpoint and trace independently.
        drop(shared_cuts);
        for projection in columns.iter_mut().flat_map(|col| col.values_mut()) {
            drop(std::mem::take(&mut projection.ids));
        }
        drop(results);
        if eval.abi.has_bindings() {
            let mut preceding = BTreeMap::new();
            for (inst, col) in steps.iter().zip(&mut columns) {
                let mut next = BTreeMap::new();
                for (&tag, projection) in col {
                    contracts::project(
                        eval,
                        inst.pc,
                        tag,
                        &mut projection.exits,
                        &preceding,
                        &mut next,
                    )?;
                }
                preceding = next;
            }
        }
        let relations = steps
            .iter()
            .zip(columns)
            .enumerate()
            .map(|(idx, (inst, col))| {
                let cases = col
                    .into_iter()
                    .map(|(tag, c)| {
                        Ok((
                            tag,
                            c.finish(eval.shared, access, tag, selectors.get(&inst.pc).copied())?,
                        ))
                    })
                    .collect::<Result<_, String>>()?;
                Ok(Arc::new(Self {
                    cases,
                    aligned_regs: if idx == 0 {
                        aligned_regs.clone()
                    } else {
                        BTreeSet::new()
                    },
                    clean_dirty_mask: if idx == 0 { clean_dirty_mask } else { 0 },
                }))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let exits = relations
            .iter()
            .flat_map(|r| r.cases.values())
            .map(|case| case.exits.len())
            .sum();
        notify(Extracted {
            pc,
            exits,
            elapsed: start.elapsed(),
        });
        Ok(relations)
    }
}
impl Projection {
    fn extract(
        &mut self,
        eval: &Evaluator<'_, '_>,
        slice: Slice<'_>,
        frame: &Frame<'_>,
        outcome: Result<&Frame<'_>, String>,
        selector: Option<ebpf::AccessRule>,
        conditional: bool,
    ) -> Result<NativeExit, String> {
        let Slice {
            raw: trace,
            mut origin,
            tag,
            carried,
            ..
        } = slice;
        let shared = eval.shared;
        let access = eval.declarations.checked()?;
        let layout = eval.abi.bank(access);
        let gprs = access.bank;
        let business_key = if tag == 5 {
            let key = name(shared, ebpf::LOOKUP_KEY)?;
            Some(Value::Symbolic(
                *origin
                    .arguments
                    .iter()
                    .find(|(slot, _)| slot.register == key)
                    .ok_or("missing map key operand")?
                    .1,
            ))
        } else {
            None
        };
        let trace_events = &mut self.events;
        let event_ids = &mut self.ids;
        let mut registers = BTreeSet::new();
        for event in &trace {
            if let Event::WriteReg(id, ..) = event {
                registers.insert(*id);
            }
        }
        let (profile, trace) =
            eval.abi
                .projection(shared, frame, outcome.as_ref().ok().copied(), trace)?;
        let mut callbacks = trace::Callbacks::new(if layout.is_some() { &trace } else { &[] });
        let mut definitions = Vec::new();
        let mut written_gprs = BTreeSet::new();
        let mut executing = false;
        let mut uses = BTreeSet::new();
        let mut transfer = false;
        let mut updated = BTreeSet::new();
        let load = access.ports.load;
        let save = access.ports.save;
        let vector = access.ports.vector;
        let mut loaded = false;
        let mut events = Vec::new();
        let mut used_inputs = Default::default();
        let mut frame_writes = BTreeMap::new();
        let mut actions = trace::Actions::new(business_key.clone(), tag, selector);
        for raw in trace {
            // Identify physical uses even if a previous step assigned a
            // constant, or the same name is passed to another register.
            match raw {
                Event::Function { name, call } if Some(*name) == load || Some(*name) == save => {
                    transfer = *call
                }
                Event::ReadReg(id, ..) if !transfer => {
                    if let Some(layout) = &layout
                        && let Some(&index) = layout.gprs.get(id)
                    {
                        uses.insert((gprs, Some(index)));
                    } else if !updated.contains(id) {
                        uses.insert((*id, None));
                    }
                }
                Event::WriteReg(id, ..) => {
                    updated.insert(*id);
                }
                Event::Abstract { name, args, .. } if *name == vector && !transfer => {
                    if let [_, Value::Ref(id), Value::I128(i), Value::Bool(false)] = args.as_slice()
                        && let Ok(i) = usize::try_from(*i)
                    {
                        uses.insert((*id, Some(i)));
                    }
                }
                _ => (),
            }

            let Some(event) = callbacks.normalize(raw)? else {
                continue;
            };
            match event.as_ref() {
                Event::Smt(definition, ..) => {
                    match definition {
                        Def::DeclareFun(..) => {
                            return Err("unexpected function in native step".into());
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
                        // Both the GPR vector and its validity mask commit
                        // at save. A refused operation can provisionally
                        // clear a bit without ever reaching that transfer.
                        if !access.ports.retained.contains(register)
                            || *register == gprs
                            || *register == layout.dirty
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
            if layout.is_some() {
                actions.record(
                    id,
                    &trace_events[id],
                    definitions.len(),
                    shared,
                    frame,
                    &access.ports,
                )?;
            }
        }
        if layout.is_some() {
            let call = name(shared, "ebpf_call_boundary")?;
            if tag != 0
                && let Some(&event) = events
                    .iter()
                    .find(|&&i| matches!(&trace_events[i],Event::WriteReg(id,..) if *id==call))
            {
                let Event::WriteReg(_, _, site) = &trace_events[event] else {
                    unreachable!()
                };
                for (ordinal, kind) in [(2, "map_lookup")] {
                    if kind.is_empty() {
                        continue;
                    }
                    actions.candidates.push(NativeCandidate {
                        event,
                        kind,
                        ordinal,
                        prefix_definitions: definitions.len(),
                        payload: site.clone(),
                        marker: Some(call),
                        key: None,
                        hit: None,
                    });
                }
            }
        }
        let mut first_marker = actions.markers.first().map(|m| m.event);
        if let abi::Abi::Registers(m) = &eval.abi
            && let Ok(after) = &outcome
        {
            (actions.candidates, actions.memory) = crate::whole_model::rv32::index(
                &m.engine,
                origin.instruction.pc,
                frame,
                after,
                &events,
                trace_events,
                &mut first_marker,
            )?;
            if let Some(memory) = &actions.memory {
                origin.index_request(shared, frame, after, memory)?;
            }
        }
        if let Some(memory) = &actions.memory
            && let LogicalObject::MapValue { business_key, .. } = &memory.key.object
        {
            business_key.collect_symbolic_variables(&mut used_inputs);
        }
        // Store-version witnesses belong to the formal trace, not a
        // second arrival store. Keep their original operations in NativeCut.
        if layout.is_some() {
            if let Some((register, _)) = origin.storage {
                registers.remove(&register);
                frame_writes.remove(&register);
            }
        }
        let mut writes = BTreeMap::new();
        let mut target = None;
        let mut taken = None;
        let mut disposition = None;
        let fault = match outcome {
            Ok(after) => {
                target = reg(after, eval.pc).and_then(as_u64);
                disposition = Some(step::status(shared, after)?);
                if conditional && disposition == Some(0) {
                    taken = Some(step::direction(shared, after)?);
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
                        let value = reg(after, register).ok_or("missing written Sail register")?;
                        entry.insert(value.clone());
                    }
                }
                for (&slot, &symbol) in &origin.arguments {
                    let value = if let Some(index) = slot.index {
                        if slot.register != gprs
                            || !saved
                            || (layout.is_some() && !written_gprs.contains(&index))
                        {
                            continue;
                        }
                        let value = slot.read(after)?;
                        if layout.is_none() && value == slot.read(frame)? {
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
        let mut operands = BTreeMap::new();
        let reads: BTreeMap<_, _> = origin
            .arguments
            .iter()
            .filter_map(|(&slot, &sym)| used_inputs.remove(&sym).then_some((slot, sym)))
            .collect();
        let deferred = if layout.is_none() && actions.candidates.iter().any(|c| c.kind != "finish")
        {
            Some(
                reg(frame, name(shared, "xdp_map_id")?)
                    .and_then(as_u64)
                    .ok_or("missing map identity")?,
            )
        } else {
            None
        };
        let buffer = crate::whole_model::ebpf::storage::array(tag)?
            .map(|(n, _)| name(shared, n))
            .transpose()?;
        for (&slot, &sym) in &origin.arguments {
            let entry = reads.contains_key(&slot);
            // A raw name that reached the slice by copying through some
            // other location does not establish a physical use of its slot.
            let physical = uses.contains(&(slot.register, slot.index));
            if tag == 5
                && (access.ports.lookup == Some(slot.register)
                    || access.ports.role(slot.register)
                        == Some(crate::whole_model::architecture::Port::ObjectPointer))
            {
                if entry {
                    operands.insert(slot, Value::Symbolic(sym));
                }
            } else if layout.is_some() && slot.register == gprs {
                if physical {
                    operands.insert(slot, slot.read(frame)?.clone());
                }
            } else if entry
                || (layout.is_some()
                    && ((tag == 1 && slot.register == name(shared, "xdp_len")?)
                        || (tag == 3 && slot.register == name(shared, "xdp_stack_initialized")?)
                        || (actions.candidates.iter().any(|c| c.kind == "map_lookup")
                            && (slot.register == name(shared, "xdp_map_present")?
                                || slot.register == name(shared, "xdp_map_keys")?))))
                || (deferred.is_some()
                    && (slot.array
                        || [
                            "xdp_len",
                            "xdp_map_keys",
                            "xdp_map_present",
                            "rv32_dirty_stack_top",
                            "xdp_last_map_ptr",
                            "xdp_last_map_key",
                        ]
                        .into_iter()
                        .any(|key| name(shared, key) == Ok(slot.register))))
                || (physical
                    && (slot.array || layout.as_ref().is_some_and(|l| l.dirty == slot.register)))
                || (buffer == Some(slot.register) && actions.memory.is_some())
            {
                operands.insert(slot, slot.read(frame)?.clone());
            }
        }
        used_inputs.retain(|id| !carried.contains(id));
        if layout.is_none() {
            for &id in &profile.initialized {
                let mut names = Default::default();
                if let Some(value) = reg(frame, id) {
                    value.collect_symbolic_variables(&mut names);
                    used_inputs.retain(|x| !names.contains(x));
                }
            }
        }
        if !used_inputs.is_empty() {
            return Err(format!(
                "unbound local dependency in native step at {}: {:?}",
                origin.instruction.pc, used_inputs
            ));
        }
        let trace::Actions {
            memory,
            candidates,
            markers,
            ..
        } = actions;
        Ok(NativeExit {
            projection: None,
            effects: BTreeMap::new(),
            scope: inference::fresh_scope()?,
            origin,
            profile,
            definitions,
            reads,
            operands,
            writes,
            target,
            taken,
            fault,
            disposition,
            deferred,
            memory,
            candidates,
            markers,
            first_marker,
            events,
            frame_writes,
        })
    }

    fn finish(
        self,
        shared: &State<'_>,
        access: &crate::whole_model::AccessTable,
        tag: u64,
        selector: Option<ebpf::AccessRule>,
    ) -> Result<NativeCase, String> {
        let Self {
            events: trace_events,
            exits,
            ..
        } = self;
        let gprs = access.bank;
        let inputs: BTreeSet<_> = exits
            .iter()
            .flat_map(|exit| exit.operands.keys().copied())
            .collect();
        let register_names = inputs
            .iter()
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
                if let Some(&slot) = inputs.iter().find(|slot| slot.register == entity) {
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
        // An event ID already includes the entire path to that event.
        // Distinct successors (including an end) identify maximal forks.
        let mut successor = HashMap::new();
        for exit in &exits {
            for (i, &id) in exit.events.iter().enumerate() {
                let next = exit.events.get(i + 1).copied();
                if let Some(other) = successor.insert(id, next)
                    && (next != other || next.is_none())
                {
                    shared_prefixes.insert(id);
                }
            }
        }
        let register_cuts = trace_events
            .iter()
            .enumerate()
            .filter_map(|(i, raw)| match raw {
                Event::WriteReg(r, _, _) if access.ports.cut(*r) => Some(i),
                _ => None,
            })
            .collect();
        Ok(NativeCase {
            inputs,
            exits,
            lookup_operands,
            register_names,
            events: trace_events,
            shared_prefixes,
            register_cuts,
        })
    }
}
