// Flat physical requests and externally bound ABI signals only.
register xdp_pc : bits(64)
register xdp_regs : vector(32, bits(64))
register xdp_stack_top : bits(64)
register xdp_lookup_target : bits(64)
register xdp_status : bits(8) = 0x00
register xdp_action : bits(64) = 0x0000000000000000
register rv32_helper_result : bits(32)
register rv32_write_commit : bool
struct rv32_call = {
  id : bits(64), handle : bits(64), key_addr : bits(64),
  frame_base : bits(64), frame_top : bits(64)
}
register rv32_call_boundary : rv32_call
function xdp_unsupported(word : bits(64)) -> unit = xdp_status = 0x05

val rv32_flat_read = impure {isla: "platform_read_mem", c: "platform_read_mem"} :
  forall 'n, 1 <= 'n <= 8 . (unit, int, bits(64), int('n)) -> bits(8 * 'n)
val rv32_flat_write = impure {isla: "platform_write_mem", c: "platform_write_mem"} :
  forall 'n, 1 <= 'n <= 8 . (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
