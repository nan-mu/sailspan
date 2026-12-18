//! Environment storage belongs to the Rust runtime. None of these names
//! are operands of the compiled RV32 instruction model.
use isla_lib::{
    bitvector::b129::B129,
    ir::{Def, Name, Symtab, Ty},
};

pub(in crate::whole_model) fn declare<'a>(
    defs: &mut Vec<Def<Name, B129>>,
    symbols: &mut Symtab<'a>,
    ebpf: bool,
) -> Result<(), String> {
    schema(ebpf, |id: &'static str, ty| -> Result<(), String> {
        let encoded = id;
        if symbols.get(encoded).is_some() {
            return Err(format!("XDP environment name collision: {id}"));
        }
        let key = symbols.intern(encoded);
        defs.push(Def::Register(key, ty, Vec::new()));
        Ok(())
    })
}

pub(in crate::whole_model) fn schema(
    ebpf: bool,
    mut add: impl FnMut(&'static str, Ty<Name>) -> Result<(), String>,
) -> Result<(), String> {
    if ebpf {
        add("zxdp_ebpf_map_pointer", Ty::Bits(64))?;
        add("zxdp_last_map_hit", Ty::Bool)?;
        add("zxdp_stack_top", Ty::Bits(64))?;
        add("zxdp_lookup_target", Ty::Bits(64))?;
    }
    for (name, width) in [
        ("zxdp_len", 64),
        ("zxdp_packet_base", 64),
        ("zxdp_packet_extent", 64),
        ("zxdp_ctx_base", 64),
        ("zxdp_rodata_base", 64),
        ("zxdp_rodata_len", 64),
        ("zxdp_map_base", 64),
        ("zxdp_map_values_base", 64),
        ("zxdp_map_id", 64),
        ("zxdp_map_entries", 32),
        ("zxdp_map_value_width", 8),
        ("zxdp_last_map_key", 32),
        ("zxdp_last_map_ptr", 64),
        ("zxdp_object_offset", 64),
        ("zxdp_fault_width", 8),
        ("zxdp_object", 8),
        ("zxdp_helper_key", 32),
    ] {
        add(name, Ty::Bits(width))?;
    }
    for name in [
        "zxdp_map_is_array",
        "zxdp_check_stack_initializzation",
        "zxdp_uninitializzed_read",
    ] {
        add(name, Ty::Bool)?;
    }
    for (name, size, width) in [
        ("zxdp_packet", 8258, 8),
        ("zxdp_ctx_extra", 16, 8),
        ("zxdp_stack", 1024, 8),
        ("zxdp_stack_initializzed", 1024, 1),
        ("zxdp_rodata", 512, 8),
        ("zxdp_map_keys", 256, 32),
        ("zxdp_map_present", 256, 1),
        ("zxdp_map_values", 256, 64),
    ] {
        add(name, Ty::FixedVector(size, Box::new(Ty::Bits(width))))?;
    }
    Ok(())
}

pub(in crate::whole_model) fn consumers(symbols: &Symtab<'_>) -> Vec<Name> {
    [
        "zxdp_access",
        "zxdp_lookup",
        "zxdp_lookup_hash",
        "zxdp_live_map_key",
        "zxdp_stack_can_read",
        "zxdp_commit_stack",
        "zaccess",
        "zlookup",
    ]
    .into_iter()
    .filter_map(|name| symbols.get(name))
    .collect()
}

// Isla interns Sail identifiers in z-encoding (a literal z becomes zz).
// Keep the ABI spelling here so domain code only uses typed fields.
use super::state::Field;
use crate::whole_model::{Frame, State, Value, reg};
impl Field {
    fn encoded(self) -> &'static str {
        match self {
            Self::Action => "zxdp_action",
            Self::CheckStackInitialization => "zxdp_check_stack_initializzation",
            Self::CtxBase => "zxdp_ctx_base",
            Self::CtxExtra => "zxdp_ctx_extra",
            Self::FaultWidth => "zxdp_fault_width",
            Self::LastMapKey => "zxdp_last_map_key",
            Self::LastMapPtr => "zxdp_last_map_ptr",
            Self::Len => "zxdp_len",
            Self::MapBase => "zxdp_map_base",
            Self::MapEntries => "zxdp_map_entries",
            Self::MapId => "zxdp_map_id",
            Self::MapIsArray => "zxdp_map_is_array",
            Self::MapKeys => "zxdp_map_keys",
            Self::MapPresent => "zxdp_map_present",
            Self::MapValueWidth => "zxdp_map_value_width",
            Self::MapValues => "zxdp_map_values",
            Self::MapValuesBase => "zxdp_map_values_base",
            Self::ObjectOffset => "zxdp_object_offset",
            Self::Packet => "zxdp_packet",
            Self::PacketBase => "zxdp_packet_base",
            Self::PacketExtent => "zxdp_packet_extent",
            Self::Rodata => "zxdp_rodata",
            Self::RodataBase => "zxdp_rodata_base",
            Self::RodataLen => "zxdp_rodata_len",
            Self::Stack => "zxdp_stack",
            Self::StackInitialized => "zxdp_stack_initializzed",
            Self::StackTop => "zxdp_stack_top",
            Self::Status => "zxdp_status",
        }
    }
    pub(super) fn id(self, shared: &State) -> Result<Name, String> {
        shared
            .symtab
            .get(self.encoded())
            .ok_or_else(|| format!("missing XDP field {self:?}"))
    }
    pub(super) fn read<'a>(self, shared: &State, frame: &'a Frame) -> Result<&'a Value, String> {
        reg(frame, self.id(shared)?).ok_or_else(|| format!("unbound XDP field {self:?}"))
    }
}
