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
  // and a2 (key pointer).
  if not(rv32_frame_known) | sp[3..0] != 0x0 |
     rv32_dirty_gprs[12..10] != 0b000 |
     (xdp_jit_frame & (frame_top != sub_bits(xdp_stack_top,0x0000000000000050) | frame_base != sp)) then {
    xdp_unsupported(word);
    return(())
  };
  let id : bits(64) = zero_extend(X(Regno(10)));
  let handle : bits(64) = zero_extend(X(Regno(11)));
  let key_addr : bits(64) = zero_extend(X(Regno(12)));
  rv32_call_boundary = struct {id = id, handle = handle, key_addr = key_addr, frame_base = frame_base, frame_top = frame_top};
  X(Regno(10)) = zero_extend(rv32_helper_result);
  xdp_regs[10] = zero_extend(X(Regno(10)));
  // x1, t0–t6, and a1–a7 are caller-saved. x10 carries the helper return.
  rv32_dirty_gprs = 0xf003f8e2;
  rv32_dirty_stack_top = if unsigned(sp) > unsigned(rv32_dirty_stack_top) then sp else rv32_dirty_stack_top;
  PC = trunc(link);
  nextPC = PC
}

function xdp_step(isa : bits(8), word : bits(64), extra : bits(64)) -> unit = {
  xdp_status = 0x00;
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
  xdp_redirected = false;
  rv32_observe_gprs = true;
  let waiting = try_step(0,false);
  rv32_observe_gprs = false;
  if waiting | rv32_dirty_read then xdp_unsupported(word);

  if xdp_status == 0x00 then {
    let link : bits(64) = zero_extend(X(Regno(1)));
    let target : bits(64) = zero_extend(PC);
    let called = rv32_wrote_link & xdp_redirected & (link == xdp_pc + extra);
    // The checked upper instruction must actually retire immediately
    // before the paired JALR. Every other step consumes the token.
    if rv32_zero_helper_upper & not(xdp_redirected) & extra == 0x0000000000000004
       & target == xdp_pc + extra then
      rv32_zero_helper_prepared = true;
    if target == 0x00000000fffffffe then {
      if rv32_return_edge & xdp_redirected
         & (link & 0x00000000fffffffe) == target then
        { xdp_action = zero_extend(X(Regno(10))); xdp_status = 0x01 }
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

function rv32_link(s : xdp_shape, target : bits(32), link : bool) -> xdp_shape = {
  let address : bits(64) = zero_extend(target);
  if link & address != sail_zeros(64) & address == xdp_lookup_target then {s with role = 0x03}
  else {s with flow = 0x02, destination = address}
}

function rv32_indirect(s : xdp_shape, link : bool, returns : bool,
                       zero_site : bool) -> xdp_shape = {
  let helper = link & (zero_site | xdp_lookup_target != sail_zeros(64));
  {s with flow = 0x03, role = if returns then 0x04 else if helper then 0x03 else 0x00}
}

// Decode uses the same initialized extension profile as try_step. Compressed
// branch constructors omit bit zero until ExecuteAs expands them.
function xdp_decode(address : bits(64), word : bits(64), extra : bits(64),
                    zero_site : bool) -> option(xdp_shape) = {
  let pc = address[31..0];
  let fall : bits(64) = zero_extend(pc + extra[31..0]);
  let op = if extra == 0x0000000000000002 then ext_decode_compressed(word[15..0])
           else ext_decode(word[31..0]);
  let s = xdp_shape_of(op,fall,fall,0x00,0x00);
  Some(match op {
    BTYPE(imm,_,_,_) => {s with flow = 0x01, destination = zero_extend(pc + sign_extend(imm))},
    C_BEQZ(imm,_) => {s with flow = 0x01, destination = zero_extend(pc + sign_extend(imm @ 0b0))},
    C_BNEZ(imm,_) => {s with flow = 0x01, destination = zero_extend(pc + sign_extend(imm @ 0b0))},
    JAL(imm,rd) => rv32_link(s,pc + sign_extend(imm),rd == ra),
    C_J(imm) => rv32_link(s,pc + sign_extend(imm @ 0b0),false),
    C_JAL(imm) => rv32_link(s,pc + sign_extend(imm @ 0b0),true),
    JALR(imm,rs,rd) => rv32_indirect(s,rd == ra,rd == zreg & rs == ra & imm == 0x000,zero_site),
    C_JR(rs) => rv32_indirect(s,false,rs == ra,zero_site),
    C_JALR(_) => rv32_indirect(s,true,false,zero_site),
    LOAD(_,_,_,_,_) => {s with role = 0x01},
    C_LW(_,_,_) => {s with role = 0x01},
    C_LWSP(_,_) => {s with role = 0x01},
    STORE(_,_,_,_) => {s with role = 0x02},
    C_SW(_,_,_) => {s with role = 0x02},
    C_SWSP(_,_) => {s with role = 0x02},
    ITYPE(_,_,_,_) => s,
    UTYPE(_,_,_) => s,
    RTYPE(_,_,_,_) => s,
    SHIFTIOP(_,_,_,_) => s,
    MUL(_,_,_,_) => s,
    DIV(_,_,_,_) => s,
    REM(_,_,_,_) => s,
    FENCE(_,_,_,_,_) => s,
    FENCEI(_,_,_) => s,
    C_ADD(_,_) => s,
    C_ADDI(_,_) => s,
    C_ADDI16SP(_) => s,
    C_ADDI4SPN(_,_) => s,
    C_AND(_,_) => s,
    C_ANDI(_,_) => s,
    C_LI(_,_) => s,
    C_LUI(_,_) => s,
    C_MV(_,_) => s,
    C_NOP(_) => s,
    C_OR(_,_) => s,
    C_SLLI(_,_) => s,
    C_SRAI(_,_) => s,
    C_SRLI(_,_) => s,
    C_SUB(_,_) => s,
    C_XOR(_,_) => s,
    _ => {s with flow = 0x05},
  })
}
