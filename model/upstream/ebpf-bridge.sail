// Instruction ABI only. Program state is loaded from the caller's
// register bank. Object permissions and helpers are resolved at arrival.
register xdp_regs : vector(32,bits(64))
register xdp_pc : bits(64)
register xdp_ebpf_object : bits(8) = 0x00
register xdp_ebpf_map_pointer : bits(64) = 0x0000000000000000
register xdp_last_map_hit : bool = false
register xdp_call_id : bits(64) = 0x0000000000000000
register xdp_action : bits(64) = 0x0000000000000000
register xdp_status : bits(8) = 0x00
register ebpf_map_handle : bits(64)
register ebpf_helper_result : bits(64)
struct ebpf_call = { id : bits(64), handle : bits(64), key_addr : bits(64), frame_top : bits(64) }
register ebpf_call_boundary : ebpf_call
register ebpf_key_witness : bits(32)

function ebpf_check_address(address : int) -> unit = {
  if ebpf_dirty_read then throw(Xdp_stop(0x11));
  if address < 0 | address > unsigned(0xffffffffffffffff) then throw(Xdp_stop(0x27))
}
