default Order dec
$include <prelude.sail>
val sign_extend : forall 'n 'm, 'm >= 'n. (implicit('m), bits('n)) -> bits('m)
function sign_extend(n,v) = sail_sign_extend(v,n)
val zero_extend : forall 'n 'm, 'm >= 'n. (implicit('m), bits('n)) -> bits('m)
function zero_extend(n,v) = sail_zero_extend(v,n)
infixl 7 <<
infixl 7 >>
overload operator << = {sail_shiftleft}
overload operator >> = {sail_shiftright}

struct xdp_observation = {
  kind : bits(8), offset : bits(64), width : bits(8), value : bits(64),
  map_id : bits(64), key : bits(32)
}
register xdp_event : xdp_observation
register xdp_event2 : xdp_observation
register xdp_map_keys : vector(256,bits(32))
register xdp_map_values : vector(256,bits(64))
register xdp_map_present : vector(256,bits(1))
register xdp_map_base : bits(64)
register xdp_map_values_base : bits(64)
register xdp_map_id : bits(64)
register xdp_map_entries : bits(32)
register xdp_last_map_ptr : bits(64) = 0x0000000000000000
register xdp_last_map_key : bits(32) = 0x00000000
register xdp_map_is_array : bool
register xdp_map_value_width : bits(8)
register xdp_lookup_target : bits(64)
register xdp_regs : vector(32, bits(64))
register xdp_rodata_base : bits(64) = 0x0000000000000000
register xdp_rodata_len : bits(64) = 0x0000000000000000
register xdp_rodata : vector(512,bits(8))
register xdp_packet : vector(8258, bits(8))
register xdp_stack : vector(1024, bits(8))
register xdp_ctx_extra : vector(16, bits(8))
register xdp_pc : bits(64)
register xdp_len : bits(64)
register xdp_packet_extent : bits(64) = 0x0000000000001000
register xdp_packet_base : bits(64)
register xdp_ctx_base : bits(64)
register xdp_stack_top : bits(64)
register xdp_call_active : bool = false
register xdp_return_pc : bits(64) = 0x0000000000000000
register xdp_saved_r6 : bits(64) = 0x0000000000000000
register xdp_saved_r7 : bits(64) = 0x0000000000000000
register xdp_saved_r8 : bits(64) = 0x0000000000000000
register xdp_saved_r9 : bits(64) = 0x0000000000000000

// The backing snapshot is immutable. The caller owns only the half-open
// frame range; bytes outside that range are inaccessible through this view.
struct helper_frame = {
  base : bits(64), top : bits(64), backing_base : bits(64),
  bytes : vector(1024, bits(8))
}
struct helper_call_site = {
  id : bits(64), args : vector(5, bits(64)), frame : helper_frame,
  arg_width : bits(8)
}
// Logical scalar arguments are produced by the specific helper. Physical
// pointers and unconsumed slots remain in the diagnostic call-site snapshot.
register xdp_helper_logical_count : bits(8) = 0x00
register xdp_helper_logical_args : vector(5, bits(64))
register xdp_helper_site : helper_call_site
register xdp_jit_frame : bool = false
register xdp_native_frame_top : bits(64) = 0x0000000000000000
register xdp_native_frame_return : bits(64) = 0x0000000000000000
register xdp_native_frame_known : bool = true

function emit(k : bits(8), o : bits(64), n : int, v : bits(64)) -> unit =
  xdp_event = struct {kind = k, offset = o, width = get_slice_int(8,n,0), value = v, map_id = sail_zeros(64), key = sail_zeros(32)}

function get_reg(i : range(0,31)) -> bits(64) = xdp_regs[i]
function set_reg(i : range(0,31), v : bits(64)) -> unit = xdp_regs[i] = v

function bad(w : bits(64)) -> unit = emit(0x05, sail_zeros(64), 0, w)

function access(addr : bits(64), n : range(1,8), writing : bool, input : bits(64), word : bits(64)) -> bits(64) = {
  let stack_base = sub_bits(xdp_stack_top,0x0000000000000400);
  let p = sub_bits(addr,xdp_packet_base);
  let c = sub_bits(addr,xdp_ctx_base);
  let s = sub_bits(addr,stack_base);
  let ro = sub_bits(addr,xdp_rodata_base);
  var result : bits(64) = sail_zeros(64);
  var written : bits(64) = sail_zeros(64);
  if unsigned(p) < unsigned(xdp_packet_extent) then {
    if unsigned(p) + n > unsigned(xdp_len) | unsigned(p) + n > unsigned(xdp_packet_extent) then emit(0x04, p, n, sail_zeros(64))
    else foreach (j from 0 to 7) {
      if j < n then {
        let i = unsigned(p) + j;
        let byteval : bits(8) = truncate(input >> (8*j),8);
        if i >= 0 & i < 8258 then {
          if writing then xdp_packet[i] = byteval
          else result = result | (zero_extend(xdp_packet[i]) << (8*j))
        };
        written = written | (zero_extend(byteval) << (8*j));
      }
    };
    if writing & xdp_event.kind == 0x00 then emit(0x02,p,n,written)
  } else if unsigned(c) < 16 & unsigned(c) + n <= 16 then {
    if writing == false & n == 4 then {
      if c == sail_zeros(64) then return(zero_extend(xdp_packet_base[31..0]));
      if c == 0x0000000000000004 then return(zero_extend(truncate(xdp_packet_base+xdp_len,32)))
    };
    let ctx_end = truncate(xdp_packet_base + xdp_len,32);
    foreach (j from 0 to 7) {
      if j < n then {
        let i = unsigned(c) + j;
        let byteval : bits(8) = truncate(input >> (8*j),8);
        if i >= 0 & i < 16 then {
          if writing then xdp_ctx_extra[i] = byteval
          else if i < 4 then result = result | (zero_extend(truncate(xdp_packet_base >> (8*i),8)) << (8*j))
          else if i < 8 then result = result | (zero_extend(truncate(ctx_end >> (8*(i-4)),8)) << (8*j))
          else result = result | (zero_extend(xdp_ctx_extra[i]) << (8*j))
        };
        written = written | (zero_extend(byteval) << (8*j));
      }
    };
    if writing then {
      if unsigned(c) < 8 then bad(word)
      else emit(0x03,c,n,written)
    }
  } else if unsigned(s) < 1024 & unsigned(s) + n <= 1024 then {
    foreach (j from 0 to 7) {
      if j < n then {
        let i = unsigned(s) + j;
        if i >= 0 & i < 1024 then {
          if writing then xdp_stack[i] = truncate(input >> (8*j),8)
          else result = result | (zero_extend(xdp_stack[i]) << (8*j))
        }
      }
    }
  } else if unsigned(ro) < 512 & unsigned(ro)+n <= unsigned(xdp_rodata_len) then {
    if writing then bad(word)
    else foreach (j from 0 to 7) {
      if j < n then {
        let i = unsigned(ro)+j;
        if i >= 0 & i < 512 then result = result | (zero_extend(xdp_rodata[i]) << (8*j))
      }
    }
  } else if xdp_map_base != sail_zeros(64) then {
    let m = sub_bits(addr,xdp_map_values_base);
    if unsigned(m) < 2048 then {
      let slot = unsigned(m[10..3]);
      let off = unsigned(m[2..0]);
      let recent = xdp_last_map_ptr != sail_zeros(64) & unsigned(sub_bits(addr,xdp_last_map_ptr)) < 8;
      if (recent | (slot < unsigned(xdp_map_entries) & xdp_map_present[slot] == 0b1)) & off+n <= unsigned(xdp_map_value_width) then {
        let old = xdp_map_values[slot];
        var updated = old;
        foreach (j from 0 to 7) {
          if j < n then {
            let pos = 8*(off+j);
            if writing then {
              let byteval = truncate(input >> (8*j),8);
              updated = (updated & not_vec(0x00000000000000ff << pos)) | (zero_extend(byteval) << pos);
              result = result | (zero_extend(byteval) << (8*j))
            } else result = result | (zero_extend(truncate(old >> pos,8)) << (8*j))
          }
        };
        if writing then xdp_map_values[slot] = updated;
        xdp_event = struct {kind = if writing then 0x09 else 0x08,
          offset = get_slice_int(64,off,0), width = get_slice_int(8,n,0),
          value = result, map_id = xdp_map_id, key = if recent then xdp_last_map_key else xdp_map_keys[slot]}
      } else bad(word)
    } else bad(word)
  } else bad(word);
  result
}

function lookup(site : helper_call_site, word : bits(64)) -> bits(64) = {
  let handle = site.args[0];
  let key_addr = site.args[1];
  let frame = site.frame;
  let in_frame = unsigned(key_addr) >= unsigned(frame.base) & unsigned(key_addr)+4 <= unsigned(frame.top);
  let ro_offset = unsigned(sub_bits(key_addr,xdp_rodata_base));
  let sp_offset = unsigned(sub_bits(xdp_stack_top,key_addr));
  let valid_key_ptr = (sp_offset >= 4 & sp_offset <= 1024) |
                      (ro_offset < 512 & ro_offset+4 <= unsigned(xdp_rodata_len)) |
                      (unsigned(sub_bits(key_addr,xdp_packet_base))+4 <= unsigned(xdp_len));
  if xdp_map_base == sail_zeros(64) | handle != xdp_map_base | valid_key_ptr == false then {
    bad(word);
    return(sail_zeros(64))
  };
  var key : bits(32) = sail_zeros(32);
  if in_frame then {
    let offset = unsigned(sub_bits(key_addr,frame.backing_base));
    foreach (i from 0 to 3) {
      let j = offset + i;
      if j >= 0 & j < 1024 then
        key = key | (zero_extend(frame.bytes[j]) << (8*i))
    }
  } else key = access(key_addr,4,false,sail_zeros(64),word)[31..0];
  if xdp_event.kind != 0x00 then return(sail_zeros(64));
  var ptr : bits(64) = sail_zeros(64);
  if xdp_map_is_array then {
    if unsigned(key) < unsigned(xdp_map_entries) then
      ptr = xdp_map_values_base + (zero_extend(key) << 3)
  } else {
    var slot : bits(8) = 0x00;
    var found : bits(1) = 0b0;
    foreach (i from 0 to 255) {
      if i < unsigned(xdp_map_entries) then {
        let delta : bits(32) = xor_vec(xdp_map_keys[i],key);
        let nonzero : bits(32) = delta | sub_bits(0x00000000,delta);
        let hit = xdp_map_present[i] & not_vec(nonzero[31..31]);
        let mask : bits(8) = sub_bits(0x00,zero_extend(hit));
        slot = slot | (get_slice_int(8,i,0) & mask);
        found = found | hit
      }
    };
    if found == 0b1 then ptr = xdp_map_values_base + (zero_extend(slot) << 3)
  };
  xdp_last_map_ptr = ptr;
  xdp_last_map_key = key;
  xdp_event2 = struct {kind = 0x07, offset = sail_zeros(64),
    width = if ptr == sail_zeros(64) then 0x00 else 0x01,
    value = sail_zeros(64), map_id = xdp_map_id, key = key};
  ptr
}

function bpf_jump(op : bits(4), a : bits(64), b : bits(64)) -> bool =
  match op {
    0x1 => a == b,
    0x2 => unsigned(a) > unsigned(b),
    0x3 => unsigned(a) >= unsigned(b),
    0x4 => (a & b) != sail_zeros(64),
    0x5 => a != b,
    0x6 => signed(a) > signed(b),
    0x7 => signed(a) >= signed(b),
    0xa => unsigned(a) < unsigned(b),
    0xb => unsigned(a) <= unsigned(b),
    0xc => signed(a) < signed(b),
    0xd => signed(a) <= signed(b),
    _ => false
  }

// The unsigned operand values fit in the nonnegative half of Isla's i128.
val unsigned_quotient = "tdiv_int" : (int, int) -> int
val unsigned_remainder = "tmod_int" : (int, int) -> int

function alu(op : bits(4), a : bits(64), b : bits(64), narrower : bool, word : bits(64)) -> bits(64) = {
  let shift = if narrower then unsigned(b[4..0]) else unsigned(b[5..0]);
  let result : bits(64) = match op {
    0x0 => a + b,
    0x1 => sub_bits(a,b),
    0x2 => get_slice_int(64, unsigned(a) * unsigned(b), 0),
    0x3 => if b == sail_zeros(64) then sail_zeros(64) else get_slice_int(64,unsigned_quotient(unsigned(a),unsigned(b)),0),
    0x4 => a | b,
    0x5 => a & b,
    0x6 => a << shift,
    0x7 => a >> shift,
    0x8 => sub_bits(sail_zeros(64),a),
    0x9 => if b == sail_zeros(64) then a else get_slice_int(64,unsigned_remainder(unsigned(a),unsigned(b)),0),
    0xa => xor_vec(a,b),
    0xb => b,
    0xc => if narrower then sail_arith_shiftright(sign_extend(a[31..0]),shift) else sail_arith_shiftright(a,shift),
    _ => { bad(word); sail_zeros(64) }
  };
  if narrower then zero_extend(result[31..0]) else result
}

function observe_helper(id : bits(64), count : bits(8),
                        logical_args : vector(5, bits(64))) -> unit = {
  xdp_helper_logical_count = count;
  xdp_helper_logical_args = logical_args;
  emit(0x06,sail_zeros(64),0,id)
}

function helper_invoke(id : bits(64), native : bool, word : bits(64)) -> bits(64) = {
  let backing_base = sub_bits(xdp_stack_top,0x0000000000000400);
  let frame_top = if native then
      if xdp_jit_frame then zero_extend(get_reg(21)[31..0])
      else if xdp_native_frame_return == sail_zeros(64) then xdp_stack_top else xdp_native_frame_top
    else get_reg(10);
  let frame_base = if native & not_bool(xdp_jit_frame) then zero_extend(get_reg(2)[31..0])
    else sub_bits(frame_top,0x0000000000000200);
  let jit_frame_valid = frame_top == sub_bits(xdp_stack_top,0x0000000000000050)
    & frame_base == zero_extend(get_reg(2)[31..0]);
  if (native & not_bool(xdp_native_frame_known))
     | (native & xdp_jit_frame & not_bool(jit_frame_valid))
     | unsigned(frame_base) < unsigned(backing_base)
     | unsigned(frame_base) > unsigned(frame_top)
     | unsigned(frame_top) > unsigned(xdp_stack_top) then {
    bad(word);
    return(sail_zeros(64))
  };
  // Decreasing Sail vector literals list slot 4 first and slot 0 last.
  let args : vector(5, bits(64)) = if native then
      [zero_extend(get_reg(15)[31..0]), zero_extend(get_reg(14)[31..0]),
       zero_extend(get_reg(13)[31..0]), zero_extend(get_reg(12)[31..0]), zero_extend(get_reg(11)[31..0])]
    else [get_reg(5), get_reg(4), get_reg(3), get_reg(2), get_reg(1)];
  let frame : helper_frame = struct {base = frame_base, top = frame_top,
    backing_base = backing_base, bytes = xdp_stack};
  let site : helper_call_site = struct {id = id, args = args, frame = frame,
    arg_width = if native then 0x20 else 0x40};
  xdp_helper_site = site;
  if site.id == 0x0000000000000001 then {
    let result = lookup(site,word);
    if xdp_event.kind == 0x00 then
      observe_helper(site.id,0x00,[sail_zeros(64),sail_zeros(64),sail_zeros(64),sail_zeros(64),sail_zeros(64)]);
    result
  } else {
    bad(word);
    sail_zeros(64)
  }
}

function bpf_step(w : bits(64), extra : bits(64)) -> unit = {
  let op = w[7..4];
  let cls = w[2..0];
  let d = unsigned(w[11..8]);
  let s = unsigned(w[15..12]);
  let offset : bits(64) = sign_extend(w[31..16]);
  let imm : bits(64) = sign_extend(w[63..32]);
  let regsrc = w[3] == bitone;
  let operand_ok = if regsrc then imm == sail_zeros(64) else s == 0;
  let b = if regsrc then get_reg(s) else imm;
  let a = get_reg(d);
  let width : range(1,8) = match w[4..3] { 0b00 => 4, 0b01 => 2, 0b10 => 1, _ => 8 };
  xdp_pc = xdp_pc + 8;
  if d > 10 | s > 10 then bad(w)
  else if w[7..0] == 0x18 then {
    if d != 10 & offset == sail_zeros(64) & (s == 0 | (s == 1 & (extra[63..32] @ w[63..32]) == xdp_map_base & xdp_map_base != sail_zeros(64))) & extra[31..0] == sail_zeros(32) then {
      set_reg(d,extra[63..32] @ w[63..32]);
      xdp_pc = xdp_pc + 8
    } else bad(w)
  } else if w == 0x0000000000000095 then {
    if xdp_call_active then {
      set_reg(6,xdp_saved_r6);
      set_reg(7,xdp_saved_r7);
      set_reg(8,xdp_saved_r8);
      set_reg(9,xdp_saved_r9);
      set_reg(10,xdp_stack_top);
      xdp_pc = xdp_return_pc;
      xdp_call_active = false
    } else emit(0x01,sail_zeros(64),0,zero_extend(get_reg(0)[31..0]))
  } else if w[31..0] == 0x00001085 then {
    if xdp_call_active then bad(w)
    else {
      xdp_return_pc = xdp_pc;
      xdp_saved_r6 = get_reg(6);
      xdp_saved_r7 = get_reg(7);
      xdp_saved_r8 = get_reg(8);
      xdp_saved_r9 = get_reg(9);
      set_reg(10,sub_bits(xdp_stack_top,0x0000000000000200));
      xdp_pc = xdp_pc + (imm << 3);
      xdp_call_active = true
    }
  } else if w[31..0] == 0x00000085 then set_reg(0,helper_invoke(zero_extend(w[63..32]),false,w))
  else if cls == 0b111 | cls == 0b100 then {
    if d == 10 | offset != sail_zeros(64) | not_bool(operand_ok)
       | (op == 0x8 & (regsrc | imm != sail_zeros(64))) then bad(w)
    else if cls == 0b100 then set_reg(d,alu(op,zero_extend(a[31..0]),zero_extend(b[31..0]),true,w))
    else set_reg(d,alu(op,a,b,false,w))
  } else if w[7..5] == 0b011 & cls == 0b001 & d != 10 & imm == sail_zeros(64) then set_reg(d,access(get_reg(s)+offset,width,false,sail_zeros(64),w))
  else if w[7..5] == 0b011 & cls == 0b010 & s == 0 then { let _ = access(a+offset,width,true,imm,w); () }
  else if w[7..5] == 0b011 & cls == 0b011 & imm == sail_zeros(64) then { let _ = access(a+offset,width,true,get_reg(s),w); () }
  else if cls == 0b101 | cls == 0b110 then {
    let disp = if cls == 0b110 & op == 0x0 then imm else offset;
    if op == 0x0 then {
      if d == 0 & s == 0 & ((w[7..0] == 0x05 & imm == sail_zeros(64)) |
                             (w[7..0] == 0x06 & offset == sail_zeros(64))) then xdp_pc = xdp_pc + (disp << 3)
      else bad(w)
    }
    else if not_bool(operand_ok) | op == 0x8 | op == 0x9 | op == 0xe | op == 0xf then bad(w)
    else {
      let aa : bits(64) = if cls != 0b110 then a else if op == 0x6 | op == 0x7 | op == 0xc | op == 0xd then sign_extend(a[31..0]) else zero_extend(a[31..0]);
      let bb : bits(64) = if cls != 0b110 then b else if op == 0x6 | op == 0x7 | op == 0xc | op == 0xd then sign_extend(b[31..0]) else zero_extend(b[31..0]);
      if bpf_jump(op,aa,bb) then xdp_pc = xdp_pc + (offset << 3)
    }
  } else bad(w)
}

function rv_set(d : range(0,31), v : bits(32)) -> unit =
  if d != 0 then set_reg(d,zero_extend(v))

function rv_target(target : bits(32), w : bits(64), call : bool, return_hint : bool) -> unit = {
  let address : bits(64) = zero_extend(target);
  if target == 0xfffffffe then emit(0x01,sail_zeros(64),0,zero_extend(get_reg(10)[31..0]))
  else if xdp_lookup_target != sail_zeros(64) & address == xdp_lookup_target then {
    if not_bool(call) then bad(w)
    else rv_set(10,helper_invoke(zero_extend(get_reg(10)[31..0]),true,w)[31..0]);
    xdp_pc = get_reg(1)
  } else {
    if xdp_lookup_target != sail_zeros(64) then {
      if call then {
        if xdp_native_frame_return != sail_zeros(64) then xdp_native_frame_known = false
        else {
          xdp_native_frame_top = zero_extend(get_reg(2)[31..0]);
          xdp_native_frame_return = get_reg(1)
        }
      } else if return_hint then {
        if address == xdp_native_frame_return then xdp_native_frame_return = sail_zeros(64)
        else xdp_native_frame_known = false
      }
    };
    xdp_pc = address
  }
}

function rv_load(f : bits(3), addr : bits(32), w : bits(64)) -> bits(32) = {
  let ad : bits(64) = zero_extend(addr);
  match f {
    0b000 => sign_extend(access(ad,1,false,sail_zeros(64),w)[7..0]),
    0b001 => sign_extend(access(ad,2,false,sail_zeros(64),w)[15..0]),
    0b010 => access(ad,4,false,sail_zeros(64),w)[31..0],
    0b100 => zero_extend(access(ad,1,false,sail_zeros(64),w)[7..0]),
    0b101 => zero_extend(access(ad,2,false,sail_zeros(64),w)[15..0]),
    _ => { bad(w); sail_zeros(32) }
  }
}

function rv_alu(f : bits(3), arithmetic : bool, a : bits(32), b : bits(32)) -> bits(32) =
  match f {
    0b000 => if arithmetic then sub_bits(a,b) else a+b,
    0b001 => a << unsigned(b[4..0]),
    0b010 => if signed(a) < signed(b) then 0x00000001 else 0x00000000,
    0b011 => if unsigned(a) < unsigned(b) then 0x00000001 else 0x00000000,
    0b100 => xor_vec(a,b),
    0b101 => if arithmetic then sail_arith_shiftright(a,unsigned(b[4..0])) else a >> unsigned(b[4..0]),
    0b110 => a | b,
    _ => a & b
  }

function rv_step(w : bits(64)) -> unit = {
  let insn = w[31..0];
  let pc = xdp_pc[31..0];
  let d = unsigned(insn[11..7]);
  let s = unsigned(insn[19..15]);
  let t = unsigned(insn[24..20]);
  let a = get_reg(s)[31..0];
  let b = get_reg(t)[31..0];
  let f = insn[14..12];
  let f7 = insn[31..25];
  let i : bits(32) = sign_extend(insn[31..20]);
  xdp_pc = zero_extend(pc + 4);
  match insn[6..0] {
    0b0110111 => rv_set(d,insn[31..12] @ sail_zeros(12)),
    0b0010111 => rv_set(d,pc + (insn[31..12] @ sail_zeros(12))),
    0b1101111 => {
      let j : bits(32) = sign_extend(insn[31] @ insn[19..12] @ insn[20] @ insn[30..21] @ 0b0);
      rv_set(d,pc+4);
      rv_target(pc+j,w,d == 1,false)
    },
    0b1100111 => {
      if f != 0b000 then bad(w)
      else {
        let dest = (a+i) & 0xfffffffe;
        rv_set(d,pc+4);
        rv_target(dest,w,d == 1,d == 0 & s == 1)
      }
    },
    0b1100011 => {
      let disp : bits(32) = sign_extend(insn[31] @ insn[7] @ insn[30..25] @ insn[11..8] @ 0b0);
      let take : bool = match f {
        0b000 => a == b,
        0b001 => a != b,
        0b100 => signed(a) < signed(b),
        0b101 => signed(a) >= signed(b),
        0b110 => unsigned(a) < unsigned(b),
        0b111 => unsigned(a) >= unsigned(b),
        _ => { bad(w); false }
      };
      if take then xdp_pc = zero_extend(pc+disp)
    },
    0b0000011 => rv_set(d,rv_load(f,a+i,w)),
    0b0100011 => {
      let disp : bits(32) = sign_extend(insn[31..25] @ insn[11..7]);
      let addr : bits(64) = zero_extend(a+disp);
      match f {
        0b000 => { let _ = access(addr,1,true,zero_extend(b),w); () },
        0b001 => { let _ = access(addr,2,true,zero_extend(b),w); () },
        0b010 => { let _ = access(addr,4,true,zero_extend(b),w); () },
        _ => bad(w)
      }
    },
    0b0010011 => {
      if (f == 0b001 & f7 != 0b0000000) | (f == 0b101 & f7 != 0b0000000 & f7 != 0b0100000) then bad(w)
      else rv_set(d,rv_alu(f,f == 0b101 & f7 == 0b0100000,a,i))
    },
    0b0110011 => {
      if f7 == 0b0000000 | (f7 == 0b0100000 & (f == 0b000 | f == 0b101))
      then rv_set(d,rv_alu(f,f7 == 0b0100000,a,b))
      else if f7 == 0b0000001 & f == 0b000 then rv_set(d,get_slice_int(32,unsigned(a)*unsigned(b),0))
      else if f7 == 0b0000001 & f == 0b101 then
        rv_set(d,if b == 0x00000000 then 0xffffffff else get_slice_int(32,unsigned_quotient(unsigned(a),unsigned(b)),0))
      else if f7 == 0b0000001 & f == 0b111 then
        rv_set(d,if b == 0x00000000 then a else get_slice_int(32,unsigned_remainder(unsigned(a),unsigned(b)),0))
      else bad(w)
    },
    _ => bad(w)
  }
}

function rv_compact(c : bits(16), w : bits(64)) -> unit = {
  let pc = xdp_pc[31..0];
  let rd = unsigned(c[11..7]);
  let rs2 = unsigned(c[6..2]);
  let rd8 = unsigned(0b01 @ c[4..2]);
  let rs8 = unsigned(0b01 @ c[9..7]);
  let op = c[15..13];
  let i : bits(32) = sign_extend(c[12] @ c[6..2]);
  xdp_pc = zero_extend(pc+2);
  match c[1..0] {
    0b00 => {
      let off : bits(32) = zero_extend(c[5] @ c[12..10] @ c[6] @ 0b00);
      let addr : bits(64) = zero_extend(get_reg(rs8)[31..0] + off);
      match op {
        0b000 => {
          let disp : bits(32) = zero_extend(c[10..7] @ c[12..11] @ c[5] @ c[6] @ 0b00);
          if disp == 0x00000000 then bad(w)
          else rv_set(rd8,get_reg(2)[31..0]+disp)
        },
        0b010 => rv_set(rd8,access(addr,4,false,sail_zeros(64),w)[31..0]),
        0b110 => { let _ = access(addr,4,true,zero_extend(get_reg(rd8)[31..0]),w); () },
        _ => bad(w)
      }
    },
    0b01 => match op {
      0b000 => rv_set(rd,get_reg(rd)[31..0]+i),
      0b010 => rv_set(rd,i),
      0b011 => {
        if rd == 2 then {
          let spoff : bits(32) = sign_extend(c[12] @ c[4..3] @ c[5] @ c[2] @ c[6] @ 0b0000);
          if spoff == 0x00000000 then bad(w) else rv_set(rd,get_reg(rd)[31..0]+spoff)
        } else {
          if rd == 0 | i == 0x00000000 then bad(w) else rv_set(rd,i << 12)
        }
      },
      0b100 => {
        let a = get_reg(rs8)[31..0];
        let b = get_reg(rd8)[31..0];
        let shift = unsigned(c[6..2]);
        match c[11..10] {
          0b00 => if c[12] == bitzero then rv_set(rs8,a >> shift) else bad(w),
          0b01 => if c[12] == bitzero then rv_set(rs8,sail_arith_shiftright(a,shift)) else bad(w),
          0b10 => rv_set(rs8,a & i),
          _ => {
            if c[12] != bitzero then bad(w)
            else rv_set(rs8,match c[6..5] { 0b00 => sub_bits(a,b), 0b01 => xor_vec(a,b), 0b10 => a | b, _ => a & b })
          }
        }
      },
      0b110 => {
        let disp : bits(32) = sign_extend(c[12] @ c[6..5] @ c[2] @ c[11..10] @ c[4..3] @ 0b0);
        if get_reg(rs8)[31..0] == 0x00000000 then xdp_pc = zero_extend(pc+disp)
      },
      0b111 => {
        let disp : bits(32) = sign_extend(c[12] @ c[6..5] @ c[2] @ c[11..10] @ c[4..3] @ 0b0);
        if get_reg(rs8)[31..0] != 0x00000000 then xdp_pc = zero_extend(pc+disp)
      },
      _ => {
        let disp : bits(32) = sign_extend(c[12] @ c[8] @ c[10..9] @ c[6] @ c[7] @ c[2] @ c[11] @ c[5..3] @ 0b0);
        if op == 0b001 then rv_set(1,pc+2);
        rv_target(pc+disp,w,op == 0b001,false)
      }
    },
    0b10 => match op {
      0b000 => if c[12] != bitzero then bad(w) else rv_set(rd,get_reg(rd)[31..0] << unsigned(c[6..2])),
      0b010 => {
        let disp : bits(32) = zero_extend(c[3..2] @ c[12] @ c[6..4] @ 0b00);
        if rd == 0 then bad(w)
        else rv_set(rd,access(zero_extend(get_reg(2)[31..0]+disp),4,false,sail_zeros(64),w)[31..0])
      },
      0b100 => {
        if rs2 == 0 then {
          if rd == 0 then bad(w)
          else {
            let target = get_reg(rd)[31..0] & 0xfffffffe;
            if c[12] != bitzero then rv_set(1,pc+2);
            rv_target(target,w,c[12] != bitzero,c[12] == bitzero & rd == 1)
          }
        } else if c[12] == bitzero then rv_set(rd,get_reg(rs2)[31..0])
        else rv_set(rd,get_reg(rd)[31..0]+get_reg(rs2)[31..0])
      },
      0b110 => {
        let disp : bits(32) = zero_extend(c[8..7] @ c[12..9] @ 0b00);
        let _ = access(zero_extend(get_reg(2)[31..0]+disp),4,true,zero_extend(get_reg(rs2)[31..0]),w);
        ()
      },
      _ => bad(w)
    },
    _ => bad(w)
  }
}

function xdp_step(isa : bits(8), word : bits(64), extra : bits(64)) -> unit = {
  emit(0x00,sail_zeros(64),0,sail_zeros(64));
  xdp_event2 = xdp_event;
  if isa == 0x00 then bpf_step(word,extra)
  else if isa == 0x01 then {
    if word[1..0] == 0b11 then rv_step(word) else rv_compact(word[15..0],word)
  }
  else bad(word)
}
