// Keep the upstream step, including compressed fetch, address translation,
// protection, and architectural trap dispatch. The adapter supplies the
// modeled code window and detects the XDP caller's return sentinel.
function xdp_initialize(isa : bits(8)) -> bool = {
  if isa != 0x01 | xlen != 32 | xdp_pc[0] != 0b0 then return(false);
  set_pc_reset_address(xdp_pc);
  init_model("");
  init_xdp_probe_timer();
  mip.bits = zeros();
  mie.bits = zeros();
  minstretcfg.bits = zeros();
  minstret = zeros();
  PC = trunc(xdp_pc);
  nextPC = PC;
  true
}

function xdp_step(isa : bits(8), word : bits(64), extra : bits(64)) -> unit = {
  begin_xdp_step();
  if isa != 0x01 | base_E_enabled then { xdp_unsupported(word); return(()) };
  rv32_code_address = xdp_pc;
  rv32_code_word = word;
  let width = unsigned(extra);
  if width == 2 | width == 4 then rv32_code_size = width
  else { xdp_unsupported(word); return(()) };
  PC = trunc(xdp_pc);
  foreach (index from 1 to 31) {
    X(Regno(index)) = trunc(xdp_regs[index])
  };
  rv32_data_seen = false;
  let waiting = try_step(0,false);
  if waiting & xdp_event.kind == 0x00 then xdp_unsupported(word);
  xdp_pc = zero_extend(PC);
  foreach (index from 1 to 31) {
    xdp_regs[index] = zero_extend(X(Regno(index)))
  };
  if PC == trunc(0x00000000fffffffe) & xdp_event.kind == 0x00 then
    xdp_emit(0x01,sail_zeros(64),0,zero_extend(X(Regno(10))))
}
