// Requests come from the upstream physical memory layer after translation.
// Until split transactions are supported, every data fragment must cover
// the original request exactly. Instruction fetch uses its own immutable
// code window and never calls the XDP data observer.
register rv32_code_address : bits(64) = 0x0000000000000000
register rv32_code_word : bits(64) = 0x0000000000000000
register rv32_code_size : range(0,4) = 0
register rv32_request_address : bits(64) = 0x0000000000000000
register rv32_request_width : int = 0
register rv32_request_seen : bool = false

function rv32_begin_request(address : physaddrbits, width : int) -> unit = {
  rv32_request_address = zero_extend(address);
  rv32_request_width = width;
  rv32_request_seen = false
}

function rv32_end_request() -> unit = {
  if not_bool(rv32_request_seen) & xdp_event.kind == 0x00 then
    xdp_unsupported(rv32_code_word)
}

val rv32_read_ram : forall 'n, 0 < 'n <= max_mem_access .
  (bool, bool, physaddrbits, int('n)) -> bits(8 * 'n)
function rv32_read_ram(fetch, plain, addr, width) = {
  let address : bits(64) = zero_extend(addr);
  if fetch then {
    let offset = unsigned(sub_bits(address,rv32_code_address));
    if offset + width <= rv32_code_size then {
      rv32_request_seen = true;
      return(truncate(rv32_code_word >> (8 * offset),8 * width))
    }
  } else if plain & width <= 8 & width == rv32_request_width
                & address == rv32_request_address & not_bool(rv32_request_seen) then {
    rv32_request_seen = true;
    return(truncate(xdp_access(address,width,false,sail_zeros(64),rv32_code_word),8 * width))
  };
  xdp_unsupported(rv32_code_word);
  sail_zeros(8 * width)
}

val rv32_write_ram : forall 'n, 0 < 'n <= max_mem_access .
  (bool, physaddrbits, int('n), bits(8 * 'n)) -> bool
function rv32_write_ram(plain, addr, width, value) = {
  let address : bits(64) = zero_extend(addr);
  if plain & width <= 8 & width == rv32_request_width
           & address == rv32_request_address & not_bool(rv32_request_seen) then {
    rv32_request_seen = true;
    let _ = xdp_access(address,width,true,zero_extend(value),rv32_code_word);
    xdp_event.kind != 0x04 & xdp_event.kind != 0x05
  } else {
    xdp_unsupported(rv32_code_word);
    false
  }
}
