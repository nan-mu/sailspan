// XDP backend for the upstream eBPF memory interface. The ISA supplies the
// effective address, length, and store value, and extends loads itself.
enum read_kind = { Read_plain, Read_acquire, Read_atomic_rmw }
enum write_kind = { Write_plain, Write_release, Write_atomic_rmw }

register xdp_ebpf_word : bits(64) = 0x0000000000000000
register xdp_ebpf_access_data : bits(64) = 0x0000000000000000

val ebpf_read_mem_bytes : forall 'n, 'n > 0.
  (read_kind, bits(64), int('n)) -> bits(8 * 'n)
function ebpf_read_mem_bytes(rk, addr, width) =
  if rk == Read_plain & not_bool(probe_load_active) & width <= 8 then {
    let data = xdp_access_object(addr,width,false,sail_zeros(64),xdp_ebpf_word,xdp_ebpf_object);
    if xdp_ebpf_object != 0x00 then xdp_ebpf_access_data = data;
    truncate(data,8 * width)
  }
  else {
    xdp_unsupported(xdp_ebpf_word);
    sail_zeros(8 * width)
  }

val ebpf_write_mem_bytes : forall 'n, 'n > 0.
  (write_kind, bits(64), int('n), bits(8 * 'n)) -> bool
function ebpf_write_mem_bytes(wk, addr, width, value) =
  if wk == Write_plain & width <= 8 then {
    let _ = xdp_access_object(addr,width,true,zero_extend(value),xdp_ebpf_word,xdp_ebpf_object);
    if xdp_ebpf_object != 0x00 then xdp_ebpf_access_data = zero_extend(value);
    xdp_event.kind != 0x04 & xdp_event.kind != 0x05
  } else {
    xdp_unsupported(xdp_ebpf_word);
    false
  }
