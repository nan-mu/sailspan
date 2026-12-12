// Keep upstream fetch, execution and retirement. The platform supplies an
// immutable code window and recognizes only the bound external ABI edges.
register xdp_jit_frame : bool = false
register rv32_zero_helper_enabled : bool = false
register rv32_zero_helper_site : bool = false
register rv32_zero_helper_upper : bool = false
register rv32_zero_helper_prepared : bool = false
register rv32_frame_top : bits(64) = 0x0000000000000000
register rv32_frame_return : bits(64) = 0x0000000000000000
register rv32_frame_known : bool = true

function xdp_initialize(isa : bits(8)) -> bool = {
  if isa != 0x01 | xlen != 32 | xdp_pc[0] != 0b0 then return(false);
  if base_E_enabled then return(false);
  set_pc_reset_address(xdp_pc);
  init_model("");
  init_xdp_probe_timer();
  mip.bits = zeros();
  mie.bits = zeros();
  minstretcfg.bits = zeros();
  minstret = zeros();
  PC = trunc(xdp_pc);
  nextPC = PC;
  // Subsequent instructions inherit the upstream register file directly.
  foreach (index from 1 to 31) {
    X(Regno(index)) = trunc(xdp_regs[index])
  };
  true
}

function rv32_dispatch_helper(link : bits(64), word : bits(64)) -> unit = {
  if base_E_enabled then { xdp_unsupported(word); return(()) };
  let sp : bits(64) = zero_extend(X(Regno(2)));
  let frame_top : bits(64) =
    if xdp_jit_frame then zero_extend(X(Regno(21)))
    else if rv32_frame_return == sail_zeros(64) then xdp_stack_top else rv32_frame_top;
  let frame_base = if xdp_jit_frame then sub_bits(frame_top,0x0000000000000200) else sp;

  // The only supported helper is lookup. It consumes a0 (ID), a1 (handle)
  // and a2 (key pointer). Snapshotting a3-a5 does not consume them.
  if not(rv32_frame_known) | sp[3..0] != 0x0 | unsigned(frame_base) < unsigned(rv32_dirty_stack_top) |
     rv32_dirty_gprs[12..10] != 0b000 |
     (xdp_jit_frame & (frame_top != sub_bits(xdp_stack_top,0x0000000000000050) | frame_base != sp)) then {
    xdp_unsupported(word);
    return(())
  };
  let args : vector(5,bits(64)) = [
    zero_extend(X(Regno(15))), zero_extend(X(Regno(14))), zero_extend(X(Regno(13))),
    zero_extend(X(Regno(12))), zero_extend(X(Regno(11)))];

  // xdp_lookup validates the handle and requires the entire four-byte key
  // to fit in the caller frame, packet or read-only data. The frame bound
  // above keeps the dispatcher's private stack out of the caller frame.
  let id : bits(64) = zero_extend(X(Regno(10)));
  let result = invoke_helper(id,args,frame_base,frame_top,0x20,word);
  X(Regno(10)) = trunc(result);
  xdp_regs[10] = zero_extend(X(Regno(10)));
  // x1, t0–t6, and a1–a7 are caller-saved. x10 carries the helper return.
  rv32_dirty_gprs = 0xf003f8e2;
  rv32_dirty_stack_top = if unsigned(sp) > unsigned(rv32_dirty_stack_top) then sp else rv32_dirty_stack_top;
  PC = trunc(link);
  nextPC = PC
}

function xdp_step(isa : bits(8), word : bits(64), extra : bits(64)) -> unit = {
  begin_xdp_step();
  if isa != 0x01 | base_E_enabled then { xdp_unsupported(word); return(()) };
  rv32_code_address = xdp_pc;
  rv32_code_word = word;
  let width = unsigned(extra);
  if width == 2 | width == 4 then rv32_code_size = width
  else { xdp_unsupported(word); return(()) };
  if zero_extend(PC) != xdp_pc then { xdp_unsupported(word); return(()) };
  let helper_prepared = rv32_zero_helper_prepared;
  rv32_zero_helper_prepared = false;
  rv32_data_seen = false;
  rv32_dirty_read = false;
  rv32_wrote_link = false;
  rv32_return_edge = false;
  rv32_redirected = false;
  rv32_observe_gprs = true;
  let waiting = try_step(0,false);
  rv32_observe_gprs = false;
  if waiting | rv32_dirty_read then xdp_unsupported(word);

  if xdp_event.kind == 0x00 then {
    let link : bits(64) = zero_extend(X(Regno(1)));
    let target : bits(64) = zero_extend(PC);
    let called = rv32_wrote_link & rv32_redirected & (link == xdp_pc + extra);
    // The checked upper instruction must actually retire immediately
    // before the paired JALR. Every other step consumes the token.
    if rv32_zero_helper_upper & not(rv32_redirected) & extra == 0x0000000000000004
       & target == xdp_pc + extra then
      rv32_zero_helper_prepared = true;
    if target == 0x00000000fffffffe then {
      if rv32_return_edge & rv32_redirected
         & (link & 0x00000000fffffffe) == target then
        xdp_emit(0x01,sail_zeros(64),0,zero_extend(X(Regno(10))))
      else xdp_unsupported(word)
    } else if rv32_zero_helper_site |
              (target == xdp_lookup_target & xdp_lookup_target != sail_zeros(64)) then {
      if called & target == xdp_lookup_target & (not(rv32_zero_helper_site) | helper_prepared)
      then rv32_dispatch_helper(link,word)
      else xdp_unsupported(word)
    } else if rv32_zero_helper_enabled | xdp_lookup_target != sail_zeros(64) then {
      if called then {
        if rv32_frame_return != sail_zeros(64) then rv32_frame_known = false
        else {
          rv32_frame_top = zero_extend(X(Regno(2)));
          rv32_frame_return = link
        }
      } else if rv32_return_edge & target == rv32_frame_return then
        rv32_frame_return = sail_zeros(64)
    }
  };
  xdp_pc = zero_extend(PC)
}
