//! Environment storage belongs to the Rust runtime. None of these names
//! are operands of the compiled RV32 instruction model.
use isla_lib::{
    bitvector::b129::B129,
    ir::{Def, Name, Symtab, Ty},
};

pub(in crate::whole_model) fn declare<'a>(
    defs: &mut Vec<Def<Name, B129>>,
    symbols: &mut Symtab<'a>,
) -> Result<(), String> {
    schema(|id: &'static str, ty| -> Result<(), String> {
        let encoded = id;
        if symbols.get(encoded).is_some() {
            return Err(format!("RV32 environment name collision: {id}"));
        }
        let key = symbols.intern(encoded);
        defs.push(Def::Register(key, ty, Vec::new()));
        Ok(())
    })
}

pub(in crate::whole_model) fn schema(
    mut add: impl FnMut(&'static str, Ty<Name>) -> Result<(), String>,
) -> Result<(), String> {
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
