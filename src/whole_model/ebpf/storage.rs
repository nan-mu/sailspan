//! Map the typed eBPF selector to its prebound array and base.
type Array = (&'static str, u32);

pub(crate) fn binding(tag: u64) -> Result<Option<(Array, &'static str)>, String> {
    Ok(match tag {
        0 => None,
        1 => Some((("xdp_packet", 8), "xdp_packet_base")),
        2 => Some((("xdp_ctx_extra", 8), "xdp_ctx_base")),
        3 => Some((("xdp_stack", 8), "xdp_stack_top")),
        4 => Some((("xdp_rodata", 8), "xdp_rodata_base")),
        5 => Some((("xdp_map_values", 64), "xdp_map_values_base")),
        _ => return Err(format!("unknown XDP memory object {tag}")),
    })
}

/// Formal storage register and element width for the selected object.
pub(crate) fn array(tag: u64) -> Result<Option<Array>, String> {
    Ok(binding(tag)?.map(|(array, _)| array))
}
