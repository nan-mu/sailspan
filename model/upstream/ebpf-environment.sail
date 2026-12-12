// Single-function XDP platform. The vectors seed the Isla memory backend
// at entry. Only the stack validity bits are updated here.
register xdp_regs : vector(32, bits(64))
register xdp_pc : bits(64)
register xdp_packet_base : bits(64)
register xdp_packet_extent : bits(64) = 0x0000000000001000
register xdp_len : bits(64)
register xdp_packet : vector(8258, bits(8))
register xdp_ctx_base : bits(64)
register xdp_ctx_extra : vector(16, bits(8))
register xdp_rodata_base : bits(64) = 0x0000000000000000
register xdp_rodata_len : bits(64) = 0x0000000000000000
register xdp_rodata : vector(512, bits(8))
register xdp_stack_top : bits(64)
register xdp_stack : vector(1024, bits(8))
register xdp_stack_initialized : vector(1024, bits(1))
register xdp_check_stack_initialization : bool = true

register xdp_map_base : bits(64)
register xdp_map_values_base : bits(64)
register xdp_map_id : bits(64)
register xdp_map_entries : bits(32)
register xdp_map_is_array : bool
register xdp_map_value_width : bits(8)
register xdp_map_keys : vector(256,bits(32))
register xdp_map_values : vector(256,bits(64))
register xdp_map_present : vector(256,bits(1))
register xdp_hash_base : vector(1,bits(64)) = [0x0000000000000000]
register xdp_hash_filled : vector(1,bits(64)) = [0x0000000000000000]
register xdp_lookup_target : bits(64)
register xdp_last_map_key : bits(32) = 0x00000000
register xdp_last_map_hit : bool = false
register xdp_last_map_ptr : bits(64) = 0x0000000000000000

// The operand binding comes from the current path, including the specific
// lookup result carried by a map pointer. Tag zero has no authority.
register xdp_ebpf_object : bits(8) = 0x00
register xdp_ebpf_map_pointer : bits(64) = 0x0000000000000000
// The lookup business key stays on the reference in the Isla projection.
register xdp_object_offset : bits(64) = 0x0000000000000000
register xdp_fault_width : bits(8) = 0x00
register xdp_call_id : bits(64) = 0x0000000000000000
register xdp_status : bits(8) = 0x00

// Check the upstream sum before its conversion to the machine address.
function xdp_check_address(address : int) -> unit = {
  if ebpf_dirty_read then throw(Xdp_stop(0x11));
  if address < 0 | address > unsigned(0xffffffffffffffff) then throw(Xdp_stop(0x27))
}

function xdp_stack_can_read(offset : int, n : range(1,8)) -> bool = {
  var initialized : bool = true;
  foreach (j from 0 to 7) {
    if j < n then {
      let i = offset + j;
      if i >= 512 & i < 1024 then
        initialized = initialized & (xdp_stack_initialized[i] == 0b1)
      else initialized = false
    }
  };
  initialized
}

function xdp_stack_index(addr : bits(64)) -> int =
  unsigned(sub_bits(addr, sub_bits(xdp_stack_top, 0x0000000000000400)))

function xdp_check_request(addr : bits(64), n : int, writing : bool, supported : bool) -> unit = {
  if ebpf_dirty_read then throw(Xdp_stop(0x11));
  if not_bool(supported) | n < 1 | n > 8 then throw(Xdp_stop(0x20));
  let obj = xdp_ebpf_object;
  if obj == 0x01 then {
    let p = sub_bits(addr,xdp_packet_base);
    xdp_object_offset = p;
    if unsigned(p) >= unsigned(xdp_packet_extent) then throw(Xdp_stop(0x22));
    if unsigned(p) + n > unsigned(xdp_len) | unsigned(p) + n > unsigned(xdp_packet_extent) then {
      xdp_fault_width = get_slice_int(8,n,0);
      throw(Xdp_stop(0x04))
    }
  } else if obj == 0x02 then {
    let c = sub_bits(addr,xdp_ctx_base);
    xdp_object_offset = c;
    if unsigned(c) + n > 16 | (writing & unsigned(c) < 8) then throw(Xdp_stop(0x23))
  } else if obj == 0x03 then {
    let s = xdp_stack_index(addr);
    xdp_object_offset = sub_bits(addr,xdp_stack_top);
    if xdp_regs[10] != xdp_stack_top | s < 512 | s + n > 1024 then throw(Xdp_stop(0x24));
    if not_bool(writing) & xdp_check_stack_initialization & not_bool(xdp_stack_can_read(s,n)) then {
      xdp_fault_width = get_slice_int(8,n,0);
      throw(Xdp_stop(0x0a))
    }
  } else if obj == 0x04 then {
    let ro = sub_bits(addr,xdp_rodata_base);
    xdp_object_offset = ro;
    if writing | unsigned(ro) + n > unsigned(xdp_rodata_len) then throw(Xdp_stop(0x25))
  } else if obj == 0x05 then {
    let ptr = xdp_ebpf_map_pointer;
    let slot = sub_bits(ptr,xdp_map_values_base);
    let off = sub_bits(addr,ptr);
    xdp_object_offset = off;
    if xdp_map_base == sail_zeros(64) | ptr == sail_zeros(64) | slot[2..0] != 0b000
      | unsigned(slot[63..3]) >= unsigned(xdp_map_entries)
      | unsigned(off) + n > unsigned(xdp_map_value_width) then throw(Xdp_stop(0x26))
  } else throw(Xdp_stop(0x21))
}

function xdp_commit_stack(addr : bits(64), n : int) -> unit =
  if xdp_ebpf_object == 0x03 then {
    let offset = xdp_stack_index(addr);
    foreach (j from 0 to 7) {
      if j < n then {
        let i = offset + j;
        if i >= 512 & i < 1024 then xdp_stack_initialized[i] = 0b1
      }
    }
  }

// The Isla adapter may replace this call with the entry's 33-bit key index.
// Distinct present keys make the selected slot unique.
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
  if found == 0b1 then xdp_map_values_base + sail_shiftleft(zero_extend(slot),3)
  else sail_zeros(64)
}

function xdp_lookup(key : bits(32)) -> bits(64) = {
  xdp_last_map_key = key;
  let ptr : bits(64) = if xdp_map_is_array then {
    if unsigned(key) < unsigned(xdp_map_entries) then
      xdp_map_values_base + sail_shiftleft(zero_extend(key),3)
    else sail_zeros(64)
  } else xdp_lookup_hash(key,xdp_hash_base,xdp_hash_filled);
  if ptr == sail_zeros(64) then xdp_last_map_hit = false else xdp_last_map_hit = true;
  xdp_last_map_ptr = if xdp_last_map_hit then ptr else sail_zeros(64);
  xdp_last_map_ptr
}
