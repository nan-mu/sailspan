//! Adapter ABI, resolved once at the same load as the numbered operations.
//! These entry points belong to the XDP platform contract. They do not
//! determine the meaning of a numbered register or a dynamic address.
use super::*;
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::whole_model) enum Port {
    Offset,
    Status,
    Action,
    Call,
    Hit,
    Pointer,
    ObjectPointer,
    Event,
    Request,
    Key,
    Kind,
    Data,
    DirtyRead,
    Observe,
}

#[derive(Debug, Clone)]
pub(in crate::whole_model) struct Ports {
    roles: HashMap<Name, Port>,
    pub retained: HashSet<Name>,
    pub vector: Name,
    pub lookup: Option<Name>,
    pub load: Option<Name>,
    pub save: Option<Name>,
}

impl Ports {
    pub fn bind(state: &State, isa: Isa) -> Result<Self, String> {
        use Port::*;
        let spec = match isa {
            Isa::Ebpf => &ebpf::INTERFACE,
            Isa::Rv32 => &rv32::INTERFACE,
        };
        let mut retained = HashSet::new();
        let mut roles = HashMap::new();
        let mut add = |key: &str, port: Option<Port>| -> Result<(), String> {
            let id = name(state, key)?;
            if !state.registers.contains_key(&id) {
                return Err(format!("missing ABI declaration {key}"));
            }
            retained.insert(id);
            if let Some(port) = port
                && roles.insert(id, port).is_some()
            {
                return Err(format!("ambiguous ABI role {key}"));
            }
            Ok(())
        };
        for key in spec.entities {
            add(key, None)?;
        }
        for (key, port) in [
            ("xdp_object_offset", Offset),
            ("xdp_action", Action),
            ("xdp_status", Status),
            ("xdp_last_map_ptr", Pointer),
        ] {
            add(key, Some(port))?;
        }
        add("xdp_fault_width", None)?;
        let (lookup, load, save) = match isa {
            Isa::Ebpf => {
                for (key, role) in [
                    ("xdp_call_id", Call),
                    ("xdp_last_map_hit", Hit),
                    ("xdp_ebpf_map_pointer", ObjectPointer),
                ] {
                    add(key, Some(role))?;
                }
                add("xdp_ebpf_object", None)?;
                (
                    Some(name(state, ebpf::LOOKUP_KEY)?),
                    Some(name(state, "load_ebpf_state")?),
                    Some(name(state, "save_ebpf_state")?),
                )
            }
            Isa::Rv32 => {
                for (key, role) in [
                    ("xdp_event", Event),
                    ("xdp_event2", Event),
                    ("xdp_helper_site", Request),
                    ("xdp_helper_key", Key),
                    ("rv32_request_kind_reg", Kind),
                    ("rv32_request_data", Data),
                    ("rv32_dirty_read", DirtyRead),
                    ("rv32_observe_gprs", Observe),
                ] {
                    add(key, Some(role))?;
                }
                for key in [
                    "xdp_object",
                    "rv32_data_seen",
                    "rv32_request_address",
                    "rv32_request_width",
                    "rv32_request_mask",
                ] {
                    add(key, None)?;
                }
                (None, None, None)
            }
        };
        Ok(Self {
            roles,
            retained,
            vector: name(state, "sailspan_vector_item")?,
            lookup,
            load,
            save,
        })
    }
    pub fn role(&self, n: Name) -> Option<Port> {
        self.roles.get(&n).copied()
    }
    pub fn cut(&self, n: Name) -> bool {
        matches!(
            self.role(n),
            Some(Port::Request | Port::Key | Port::Event | Port::Data)
        )
    }
}
