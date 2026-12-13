//! Interpret the XDP request registers at their native write markers.
//! No scheduler, history, graph or query state is available in this module.
use super::*;
use crate::whole_model::{
    access::{BoundAccess, Direction, ObjectId, PointerOrigin},
    helper::HelperRead,
    inference::Entities,
    local::{
        LocalHelperKey, LocalObservation, LocalRecord, MachineState, ObservationState,
        RelationState,
        scopes::{Allocations, Choices, Scopes},
    },
};
use isla_lib::smt::Sym;

#[derive(Default, Clone)]
struct Action {
    records: Vec<LocalRecord>,
    request: Option<Arc<Access>>,
    access: Option<BoundAccess>,
    kind: Option<&'static str>,
    allocations: Allocations,
}

#[derive(Default)]
pub(in crate::whole_model) struct Capture {
    pub(in crate::whole_model) records: Vec<LocalRecord>,
    pub(in crate::whole_model) accesses: Vec<BoundAccess>,
    pub(in crate::whole_model) allocations: Allocations,
    kinds: Vec<&'static str>,
    call: Option<Arc<LocalObservation>>,
    key: Option<Arc<LocalHelperKey>>,
    key_source: Option<Arc<Access>>,
    map_read: Option<Arc<Access>>,
    request: Option<Arc<Access>>,
}

#[derive(Default)]
pub(in crate::whole_model) struct Markers {
    seen: BTreeMap<(usize, Choices), Action>,
}

enum Marker<'a> {
    Request(&'a Value),
    Key(&'a Value),
    Event(NativeObservation, usize),
    Load(&'a Value),
}

impl Marker<'_> {
    fn ordinal(&self) -> usize {
        match self {
            Self::Load(_) | Self::Request(_) => 0,
            Self::Key(_) => 1,
            Self::Event(_, ordinal) => *ordinal,
        }
    }
}

impl Capture {
    fn append(&mut self, action: Action) {
        if let Some(kind) = action.kind {
            self.kinds.push(kind);
        }
        if let Some(request) = action.request {
            if self.call.is_some() {
                if action.kind == Some("map_read") {
                    self.map_read = Some(request.clone());
                }
                self.key_source = Some(request);
            } else {
                self.request = Some(request);
            }
        }
        self.accesses.extend(action.access);
        self.allocations.extend(action.allocations);
        for record in action.records {
            match &record {
                LocalRecord::Observation(o) if o.event.kind == "helper_call" => {
                    self.call = Some(o.clone())
                }
                LocalRecord::HelperKey(key) => self.key = Some(key.clone()),
                _ => (),
            }
            self.records.push(record);
        }
    }

    pub(in crate::whole_model) fn completed(
        &mut self,
        engine: &Engine,
        after: &Frame,
        pc: u64,
    ) -> Result<Retirement, String> {
        let at = engine.image.instructions[&pc].file_offset;
        let retirement = engine.completed(after, at, &self.kinds, self.key_source.as_deref())?;
        if let Some(access) = &retirement.request {
            if access.completed && access.object == Object::Stack && access.write {
                let value = field(engine.shared, after, "rv32_request_data")?;
                self.accesses
                    .push(access.bind(engine, after, pc, None, value, false)?);
            } else if self.request.as_deref() != Some(access) {
                return Err("missing or mismatched native request marker".into());
            }
        }
        Ok(retirement)
    }
}

impl Access {
    #[allow(clippy::too_many_arguments)]
    fn bind(
        &self,
        engine: &Engine,
        before: &Frame,
        pc: u64,
        event: Option<&NativeObservation>,
        data: &Value,
        lookup: bool,
    ) -> Result<BoundAccess, String> {
        let get = |id: &str| field(engine.shared, before, id);
        let (object, base) = match self.object {
            Object::Packet => (ObjectId::Packet, get("xdp_packet_base")?),
            Object::Context => (ObjectId::Context, get("xdp_ctx_base")?),
            Object::ReadOnly => (ObjectId::ReadOnly, get("xdp_rodata_base")?),
            Object::Stack => (ObjectId::Stack, get("xdp_stack_top")?),
            Object::MapValue => (
                ObjectId::MapValue(as_u64(get("xdp_map_id")?).ok_or("symbolic map id")?),
                get("xdp_last_map_ptr")?,
            ),
        };
        let business_key = event.and_then(|e| e.fields.get("key")).cloned();
        if self.object == Object::MapValue && business_key.is_none() {
            return Err("map access lacks business key".into());
        }
        let offset = self.offset.clone();
        let key = if lookup {
            Some(data.clone())
        } else {
            business_key.clone()
        };
        Ok(BoundAccess {
            instruction: pc,
            file_offset: engine.image.instructions[&pc].file_offset,
            width: self.bytes,
            direction: if lookup {
                Direction::LookupKey
            } else if self.write {
                Direction::Write
            } else {
                Direction::Read
            },
            rule: None,
            object,
            origin: Arc::new(PointerOrigin::Native {
                address: self.address.clone(),
                business_key,
            }),
            constant_offset: None,
            variable_offset: vec![],
            base: base.clone(),
            offset,
            data: Some(data.clone()),
            key,
        })
    }
}

pub(in crate::whole_model) struct Cut<'a, 'ir> {
    pub engine: &'a Engine<'a, 'ir>,
    pub input: &'a MachineState<'ir>,
    pub entities: &'a Entities,
    pub pc: u64,
    pub next: Sym,
    pub scopes: &'a mut Scopes,
}

impl Markers {
    pub(in crate::whole_model) fn capture(
        &mut self,
        mut cut: Cut,
        trace: &[&Event<B129>],
        captured: &mut Capture,
    ) -> Result<(), String> {
        let shared = cut.engine.shared;
        let offset = cut.engine.image.instructions[&cut.pc].file_offset;
        let mut choices = Vec::new();
        let mut load = false;
        let mut cleared = false;
        let mut dirty_read = false;
        let mut helper = false;
        for i in (0..trace.len()).rev() {
            let (id, value) = match trace[i] {
                Event::Fork(fork, _, arm, _) => {
                    choices.push((*fork, *arm));
                    continue;
                }
                Event::WriteReg(id, _, value) => (*id, value),
                _ => continue,
            };
            let marker = match shared.symtab.to_str(id) {
                // The dispatcher rejects a dirty read after try_step. Its
                // provisional accesses are already invalid at their markers.
                "zrv32_dirty_read" => {
                    let Value::Bool(dirty) = value else {
                        return Err("symbolic RV32 read validity".into());
                    };
                    dirty_read = *dirty;
                    continue;
                }
                _ if dirty_read => continue,
                "zxdp_helper_site" => {
                    helper = true;
                    Marker::Request(value)
                }
                "zxdp_helper_key" => Marker::Key(value),
                "zxdp_event" | "zxdp_event2" => {
                    match event_code(shared, value)? {
                        // The late helper acknowledgement is already represented
                        // by the earlier request, even on a rejected lookup.
                        0 | 6 => continue,
                        5 => {
                            load = false;
                            continue;
                        }
                        _ => (),
                    }
                    let Some((event, _)) = observation(shared, Some(value), offset)? else {
                        continue;
                    };
                    // A keyed map read or fault already has its own marker.
                    load = false;
                    let ordinal = match event.kind {
                        "map_lookup" => 2,
                        _ if helper => 1,
                        _ => 0,
                    };
                    Marker::Event(event, ordinal)
                }
                "zrv32_request_kind_reg" => {
                    let Value::Enum(kind) = value else {
                        return Err("symbolic RV32 request kind".into());
                    };
                    let member = shared.type_info.enums[&kind.enum_id.to_name()][kind.member];
                    load = member == name(shared, "RV32_Load")?;
                    cleared = false;
                    continue;
                }
                // rv32_begin_request clears data. The next assignment is
                // xdp_access's whole load, before the destination write.
                // The fragment mask itself can be symbolic.
                "zrv32_request_data" if load => {
                    if !cleared {
                        cleared = true;
                        continue;
                    }
                    load = false;
                    Marker::Load(value)
                }
                _ => continue,
            };
            // A prior public MapValue read and the later key assignment
            // share a logical ordinal, but only the latter attaches the
            // read to the request. They are distinct Sail markers.
            let key = (
                if matches!(marker, Marker::Key(_)) {
                    3
                } else {
                    marker.ordinal()
                },
                choices.clone(),
            );

            let action = if let Some(action) = self.seen.get(&key) {
                action.clone()
            } else {
                let action = cut.record(&trace[i..], marker, captured)?;
                self.seen.insert(key, action.clone());
                action
            };
            captured.append(action);
        }
        Ok(())
    }
}

impl Cut<'_, '_> {
    fn record(
        &mut self,
        trace: &[&Event<B129>],
        marker: Marker<'_>,
        prior: &Capture,
    ) -> Result<Action, String> {
        let engine = self.engine;
        let shared = engine.shared;
        let pc = self.pc;
        let before = &self.input.frame;
        let offset = engine.image.instructions[&pc].file_offset;
        // Resolve only request registers written through this marker. A
        // persisting site from a previous instruction is never a new call.
        let get = |id: &str| {
            let register = name(shared, id)?;
            trace
                .iter()
                .find_map(|event| match event {
                    Event::WriteReg(r, _, value) if *r == register => Some(value),
                    _ => None,
                })
                .ok_or_else(|| format!("missing RV32 write to {id}"))
        };
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::from_checkpoint(&ctx, self.input.checkpoint().clone());
        let mut entities = self.entities.snapshot(before);
        for raw in trace.iter().rev() {
            if let Event::WriteReg(reg, path, v) = raw
                && path.is_empty()
            {
                self.entities.apply_prefix_write(&mut entities, *reg, v);
            }
        }
        checkpoint::append_with_roots(
            shared,
            &mut solver,
            trace.to_vec(),
            None,
            engine.inputs,
            self.next,
            entities.values().map(Arc::as_ref),
        );
        if solver.check_sat(SourceLoc::unknown()) != SmtResult::Sat {
            return Err("unconfirmed RV32 observation prefix".into());
        }

        let mut action = Action::default();
        let ordinal = marker.ordinal();
        let mut key_value = None;
        let mut value = None;
        let (event, request) = match marker {
            Marker::Request(site) => {
                let Value::Struct(site) = site else {
                    return Err("missing helper site".into());
                };
                let id = site.get(&name(shared, "id")?).ok_or("missing helper id")?;
                (
                    Some(NativeObservation {
                        file_offset: offset,
                        kind: "helper_call",
                        fields: BTreeMap::from([("helper_id".into(), id.clone())]),
                    }),
                    None,
                )
            }
            Marker::Key(key) => {
                let access = match &prior.map_read {
                    Some(read) => read.clone(),
                    None => Arc::new(memory::lookup_key(shared, get, false)?),
                };
                key_value = Some(key.clone());
                value = Some(key.clone());
                (access.read(offset, key), Some(access))
            }
            Marker::Load(data) => {
                let access = memory::request(shared, get, None)?.ok_or("missing data request")?;
                value = Some(data.clone());
                (access.read(offset, data), Some(Arc::new(access)))
            }
            Marker::Event(event, _) => {
                let request = if event.kind == "map_read" && prior.call.is_some() {
                    if prior.map_read.is_some()
                        || event.fields.get("width").and_then(as_u64) != Some(4)
                    {
                        return Err("invalid map-backed key read".into());
                    }
                    Some(Arc::new(memory::lookup_key(shared, get, true)?))
                } else {
                    memory::request(shared, get, Some(event.kind))?.map(Arc::new)
                };
                (Some(event), request)
            }
        };
        action.kind = event.as_ref().map(|e| e.kind);
        action.request = request.clone();
        if matches!(
            action.kind,
            Some("runtime_packet_bounds" | "runtime_uninitialized_stack")
        ) {
            // Faults occupy the common terminal channel.
            return Ok(action);
        }
        let key = if let Some(access) = request {
            if key_value.is_some() && prior.map_read.is_some() {
                // The read preceded the helper-key assignment. Never
                // reconstruct this address using the new lookup result.
                Some(
                    prior
                        .accesses
                        .last()
                        .and_then(BoundAccess::memory_key)
                        .ok_or("missing earlier map read")?,
                )
            } else {
                let data = value
                    .as_ref()
                    .or_else(|| event.as_ref()?.fields.get("value"))
                    .ok_or("missing request value")?;
                let bound = access.bind(
                    engine,
                    before,
                    pc,
                    event.as_ref(),
                    data,
                    key_value.is_some() || prior.call.is_some(),
                )?;
                let key = bound.memory_key().ok_or("unbound memory action")?;
                action.access = Some(bound);
                Some(key)
            }
        } else {
            None
        };
        let checkpoint = smt::checkpoint(&mut solver);
        self.scopes.record(
            self.input.checkpoint(),
            trace,
            &checkpoint,
            &mut action.allocations,
        )?;
        let snapshot = Arc::new(ObservationState {
            checkpoint,
            state: RelationState {
                entities,
                provenance: None,
            },
        });
        let helper_key = if let Some(value) = key_value {
            let key = Arc::new(LocalHelperKey {
                call: prior.call.clone().ok_or("missing key request")?,
                map_id: field(shared, before, "xdp_map_id")?.clone(),
                read: HelperRead {
                    key: key.clone().ok_or("key without read")?,
                    value,
                },
                snapshot: snapshot.clone(),
            });
            action.records.push(LocalRecord::HelperKey(key.clone()));
            Some(key)
        } else if action.kind == Some("map_lookup") {
            Some(
                prior
                    .key
                    .clone()
                    .ok_or("lookup result without successful key read")?,
            )
        } else {
            None
        };
        if let Some(event) = event {
            action
                .records
                .push(LocalRecord::Observation(Arc::new(LocalObservation {
                    pc,
                    ordinal,
                    event,
                    key,
                    helper_key,
                    snapshot,
                })));
        }
        Ok(action)
    }
}
