// Shared XDP objects, memory effects, and helper semantics.
// Each ISA adapter supplies a little-endian architectural access and the
// ABI snapshot of its current caller.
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
register xdp_helper_map_read : xdp_observation
register xdp_map_keys : vector(256,bits(32))
register xdp_map_values : vector(256,bits(64))
register xdp_map_present : vector(256,bits(1))
// The static Isla adapter binds these vector slots as 33-bit indexed arrays.
register xdp_hash_base : vector(1,bits(64)) = [0x0000000000000000]
register xdp_hash_filled : vector(1,bits(64)) = [0x0000000000000000]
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
register xdp_stack_initialized : vector(1024, bits(1))
register xdp_check_stack_initialization : bool = false
register xdp_uninitialized_read : bool = false
register xdp_ctx_extra : vector(16, bits(8))
register xdp_pc : bits(64)
register xdp_len : bits(64)
register xdp_packet_extent : bits(64) = 0x0000000000001000
register xdp_packet_base : bits(64)
register xdp_ctx_base : bits(64)
register xdp_stack_top : bits(64)

// The backing snapshot is immutable. The caller owns only the half-open
// frame range; bytes outside that range are inaccessible through this view.
struct helper_frame = {
  base : bits(64), top : bits(64), backing_base : bits(64),
  bytes : vector(1024, bits(8)), initialized : vector(1024, bits(1))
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
register xdp_helper_key : bits(32) = 0x00000000

function xdp_emit(k : bits(8), o : bits(64), n : int, v : bits(64)) -> unit =
  xdp_event = struct {kind = k, offset = o, width = get_slice_int(8,n,0), value = v, map_id = sail_zeros(64), key = sail_zeros(32)}

function get_reg(i : range(0,31)) -> bits(64) = xdp_regs[i]
function set_reg(i : range(0,31), v : bits(64)) -> unit = xdp_regs[i] = v

function xdp_unsupported(w : bits(64)) -> unit = xdp_emit(0x05, sail_zeros(64), 0, w)

// Zero selects the physical-address interface used by the other ISA adapter.
// Nonzero tags select the object carried by the eBPF operand.
register xdp_ebpf_object : bits(8) = 0x00
register xdp_object_offset : bits(64) = 0x0000000000000000
register xdp_ebpf_map_pointer : bits(64) = 0x0000000000000000
register xdp_ebpf_map_key : bits(32) = 0x00000000

function xdp_stack_can_read(flags : vector(1024,bits(1)), offset : int, n : range(1,8)) -> bool = {
  var initialized : bool = true;
  foreach (j from 0 to 7) {
    if j < n then {
      let i = offset + j;
      if i >= 0 & i < 1024 then {
        initialized = initialized & (flags[i] == 0b1)
      }
      else initialized = false
    }
  };
  initialized
}

function xdp_access_object(addr : bits(64), n : range(1,8), writing : bool,
                           input : bits(64), word : bits(64), obj : bits(8)) -> bits(64) = {
  let stack_base = sub_bits(xdp_stack_top,0x0000000000000400);
  let p = sub_bits(addr,xdp_packet_base);
  let c = sub_bits(addr,xdp_ctx_base);
  let s = sub_bits(addr,stack_base);
  let ro = sub_bits(addr,xdp_rodata_base);
  let in_stack_frame : bool = if obj == 0x00 & xdp_check_stack_initialization then {
    let top = xdp_regs[10];
    let base = sub_bits(top,0x0000000000000200);
    unsigned(addr) >= unsigned(base) & unsigned(addr) + n <= unsigned(top)
  } else obj == 0x00 | unsigned(s) >= 512;
  var result : bits(64) = sail_zeros(64);
  var written : bits(64) = sail_zeros(64);
  if (obj == 0x01 | obj == 0x00) & unsigned(p) < unsigned(xdp_packet_extent) then {
    if obj != 0x00 then xdp_object_offset = p;
    if unsigned(p) + n > unsigned(xdp_len) | unsigned(p) + n > unsigned(xdp_packet_extent) then xdp_emit(0x04, p, n, sail_zeros(64))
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
    if writing & xdp_event.kind == 0x00 then xdp_emit(0x02,p,n,written)
  } else if (obj == 0x02 | obj == 0x00) & unsigned(c) < 16 & unsigned(c) + n <= 16 then {
    if obj != 0x00 then xdp_object_offset = c;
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
      if unsigned(c) < 8 then xdp_unsupported(word)
      else xdp_emit(0x03,c,n,written)
    }
  } else if (obj == 0x03 | obj == 0x00) & unsigned(s) < 1024 & unsigned(s) + n <= 1024
            & in_stack_frame then {
    if obj != 0x00 then xdp_object_offset = sub_bits(addr,xdp_stack_top);
    if xdp_check_stack_initialization & writing == false & xdp_stack_can_read(xdp_stack_initialized,unsigned(s),n) == false then {
      xdp_uninitialized_read = true;
      xdp_emit(0x0a,sub_bits(addr,xdp_stack_top),n,sail_zeros(64));
      return(sail_zeros(64))
    };
    foreach (j from 0 to 7) {
      if j < n then {
        let i = unsigned(s) + j;
        if i >= 0 & i < 1024 then {
          if writing then {
            xdp_stack[i] = truncate(input >> (8*j),8);
            if xdp_check_stack_initialization then xdp_stack_initialized[i] = 0b1
          }
          else result = result | (zero_extend(xdp_stack[i]) << (8*j))
        }
      }
    }
  } else if (obj == 0x04 | obj == 0x00) & unsigned(ro) < 512 & unsigned(ro)+n <= unsigned(xdp_rodata_len) then {
    if obj != 0x00 then xdp_object_offset = ro;
    if writing then xdp_unsupported(word)
    else foreach (j from 0 to 7) {
      if j < n then {
        let i = unsigned(ro)+j;
        if i >= 0 & i < 512 then result = result | (zero_extend(xdp_rodata[i]) << (8*j))
      }
    }
  } else if (obj == 0x05 | obj == 0x00) & xdp_map_base != sail_zeros(64) then {
    let m = sub_bits(addr,xdp_map_values_base);
    if unsigned(m) < 2048 then {
      let slot = unsigned(m[10..3]);
      let off = unsigned(m[2..0]);
      if obj != 0x00 then xdp_object_offset = get_slice_int(64,off,0);
      let recent = xdp_last_map_ptr != sail_zeros(64) & unsigned(sub_bits(addr,xdp_last_map_ptr)) < 8;
      let bound : bool = if obj == 0x00 then
        recent | (slot < unsigned(xdp_map_entries) & xdp_map_present[slot] == 0b1)
        else xdp_ebpf_map_pointer != sail_zeros(64) &
             unsigned(sub_bits(addr,xdp_ebpf_map_pointer)) + n <= unsigned(xdp_map_value_width);
      if bound & off+n <= unsigned(xdp_map_value_width) then {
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
          value = result, map_id = xdp_map_id,
          key = if obj != 0x00 then xdp_ebpf_map_key else if recent then xdp_last_map_key else xdp_map_keys[slot]}
      } else xdp_unsupported(word)
    } else xdp_unsupported(word)
  } else xdp_unsupported(word);
  result
}

function xdp_access(addr : bits(64), n : range(1,8), writing : bool, input : bits(64), word : bits(64)) -> bits(64) =
  xdp_access_object(addr,n,writing,input,word,0x00)

function xdp_lookup_hash(key : bits(32), _base : vector(1,bits(64)), _filled : vector(1,bits(64))) -> bits(64) = {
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
  if found == 0b1 then xdp_map_values_base + (zero_extend(slot) << 3)
  else sail_zeros(64)
}

// The physical ABI can identify the latest successful lookup. Membership
// and business keys are immutable, but the entry's bytes may have changed.
function xdp_live_map_key(addr : bits(64)) -> bool = {
  let ptr = xdp_last_map_ptr;
  let m = sub_bits(ptr,xdp_map_values_base);
  if ptr == sail_zeros(64) | unsigned(m) >= 2048 | m[2..0] != 0b000 |
     unsigned(sub_bits(addr,ptr)) + 4 > unsigned(xdp_map_value_width) then return(false);
  let slot = unsigned(m[10..3]);
  slot < unsigned(xdp_map_entries) & xdp_map_present[slot] == 0b1 &
    xdp_map_keys[slot] == xdp_last_map_key
}

function xdp_lookup(site : helper_call_site, word : bits(64)) -> bits(64) = {
  let handle = site.args[0];
  let key_addr = site.args[1];
  let frame = site.frame;
  let in_frame = unsigned(key_addr) >= unsigned(frame.base) & unsigned(key_addr)+4 <= unsigned(frame.top);
  let ro_offset = unsigned(sub_bits(key_addr,xdp_rodata_base));
  let obj = xdp_ebpf_object;
  if xdp_map_base == sail_zeros(64) | handle != xdp_map_base then {
    xdp_unsupported(word);
    return(sail_zeros(64))
  };
  var key : bits(32) = sail_zeros(32);
  if in_frame & (obj == 0x00 | obj == 0x03) then {
    if obj != 0x00 then xdp_object_offset = sub_bits(key_addr,frame.top);
    let offset = unsigned(sub_bits(key_addr,frame.backing_base));
    if xdp_check_stack_initialization & xdp_stack_can_read(frame.initialized,offset,4) == false then {
      xdp_uninitialized_read = true;
      xdp_emit(0x0a,sub_bits(key_addr,frame.top),4,sail_zeros(64));
      return(sail_zeros(64))
    };
    foreach (i from 0 to 3) {
      let j = offset + i;
      if j >= 0 & j < 1024 then
        key = key | (zero_extend(frame.bytes[j]) << (8*i))
    }
  } else if ((obj == 0x00 | obj == 0x04) & ro_offset < 512 & ro_offset+4 <= unsigned(xdp_rodata_len)) |
            ((obj == 0x00 | obj == 0x01) & unsigned(sub_bits(key_addr,xdp_packet_base))+4 <= unsigned(xdp_len)) then {
    key = xdp_access_object(key_addr,4,false,sail_zeros(64),word,obj)[31..0]
  } else {
    if obj != 0x00 | not(xdp_live_map_key(key_addr)) then {
      xdp_unsupported(word);
      return(sail_zeros(64))
    };
    key = xdp_access(key_addr,4,false,sail_zeros(64),word)[31..0];
    if xdp_event.kind != 0x08 then {
      xdp_unsupported(word);
      return(sail_zeros(64))
    };
    // Preserve the source entry's keyed read before the call and result
    // take the two ordinary slots and the next lookup replaces the pointer.
    xdp_helper_map_read = xdp_event;
    xdp_emit(0x00,sail_zeros(64),0,sail_zeros(64))
  };
  if xdp_event.kind != 0x00 then return(sail_zeros(64));
  xdp_helper_key = key;
  let ptr : bits(64) = if xdp_map_is_array then {
    if unsigned(key) < unsigned(xdp_map_entries) then
      xdp_map_values_base + (zero_extend(key) << 3)
    else sail_zeros(64)
  } else xdp_lookup_hash(key,xdp_hash_base,xdp_hash_filled);
  xdp_last_map_ptr = ptr;
  xdp_last_map_key = key;
  xdp_event2 = struct {kind = 0x07, offset = sail_zeros(64),
    width = if ptr == sail_zeros(64) then 0x00 else 0x01,
    value = sail_zeros(64), map_id = xdp_map_id, key = key};
  ptr
}

function observe_helper(id : bits(64), count : bits(8),
                        logical_args : vector(5, bits(64))) -> unit = {
  xdp_helper_logical_count = count;
  xdp_helper_logical_args = logical_args;
  xdp_emit(0x06,sail_zeros(64),0,id)
}

function invoke_helper(
  id : bits(64), args : vector(5, bits(64)), frame_base : bits(64),
  frame_top : bits(64), arg_width : bits(8), word : bits(64)
) -> bits(64) = {
  let backing_base = sub_bits(xdp_stack_top,0x0000000000000400);
  if unsigned(frame_base) < unsigned(backing_base)
     | unsigned(frame_base) > unsigned(frame_top)
     | unsigned(frame_top) > unsigned(xdp_stack_top) then {
    xdp_unsupported(word);
    return(sail_zeros(64))
  };
  let frame : helper_frame = struct {base = frame_base, top = frame_top,
    backing_base = backing_base, bytes = xdp_stack, initialized = xdp_stack_initialized};
  let site : helper_call_site = struct {id = id, args = args, frame = frame,
    arg_width = arg_width};
  xdp_helper_site = site;
  if site.id == 0x0000000000000001 then {
    let result = xdp_lookup(site,word);
    if xdp_event.kind == 0x00 & xdp_uninitialized_read == false then
      observe_helper(site.id,0x00,[sail_zeros(64),sail_zeros(64),sail_zeros(64),sail_zeros(64),sail_zeros(64)]);
    result
  } else {
    xdp_unsupported(word);
    sail_zeros(64)
  }
}

function begin_xdp_step() -> unit = {
  xdp_uninitialized_read = false;
  xdp_emit(0x00,sail_zeros(64),0,sail_zeros(64));
  xdp_event2 = xdp_event;
  xdp_helper_map_read = xdp_event
}
