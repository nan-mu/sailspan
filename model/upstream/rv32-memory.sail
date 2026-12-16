// Join fragments only after the upstream memory layer has checked and
// completed the whole operation. The bitmap has one bit per requested byte.
enum rv32_request_kind = { RV32_Fetch, RV32_Load, RV32_Store, RV32_Unsupported }

register rv32_code_address : bits(64) = 0x0000000000000000
register rv32_code_word : bits(64) = 0x0000000000000000
register rv32_code_size : range(0,4) = 0
register rv32_data_seen : bool = false
register rv32_dirty_stack_top : bits(64) = 0x0000000000000000
register rv32_request_kind_reg : rv32_request_kind = RV32_Unsupported
register rv32_request_address : bits(64) = 0x0000000000000000
register rv32_request_width : range(0,8) = 0
register rv32_request_mask : bits(8) = 0x00
register rv32_request_data : bits(64) = 0x0000000000000000

function rv32_abort_request() -> unit = {
  rv32_request_kind_reg = RV32_Unsupported;
  xdp_unsupported(rv32_code_word)
}

function rv32_begin_request(address : physaddrbits, width : int, kind : rv32_request_kind) -> unit = {
  if width < 1 | width > 8 | kind == RV32_Unsupported |
       (kind != RV32_Fetch & rv32_data_seen) then {
    rv32_abort_request();
    return(())
  };
  if kind != RV32_Fetch then rv32_data_seen = true;
  rv32_request_kind_reg = kind;
  rv32_request_address = zero_extend(address);
  rv32_request_width = width;
  rv32_request_mask = 0x00;
  rv32_request_data = sail_zeros(64)
}

function rv32_byte_mask(width : int) -> bits(8) = sub_bits(0x01 << width,0x01)

function rv32_record_fragment(address : bits(64), width : int) -> option(int) = {
  // Only the checked physical RAM path calls this helper. For a whole
  // one-byte request N * split_width = 1, hence i = 0 and the address is
  // exactly the request base. A byte of a wider request is not this case.
  let one = width == 1 & rv32_request_width == 1
            & (rv32_request_kind_reg == RV32_Load | rv32_request_kind_reg == RV32_Store);
  let offset = if one then 0 else unsigned(sub_bits(address,rv32_request_address));
  if offset + width > rv32_request_width then {
    rv32_abort_request();
    return(None())
  };
  let mask : bits(8) = rv32_byte_mask(width) << offset;
  if (rv32_request_mask & mask) != 0x00 then {
    rv32_abort_request();
    return(None())
  };
  rv32_request_mask = rv32_request_mask | mask;
  Some(offset)
}

function rv32_end_request(expected : bits(64)) -> unit = {
  if rv32_request_kind_reg == RV32_Unsupported
     | rv32_request_mask != rv32_byte_mask(rv32_request_width)
     // For one completed RAM byte the caller returns the same byte it
     // recorded. The flat read result is zero-extended and a store
     // accumulates the original 8 bits into a freshly zeroed buffer.
     | (if rv32_request_width == 1
           & (rv32_request_kind_reg == RV32_Load | rv32_request_kind_reg == RV32_Store)
        then false else rv32_request_data != expected) then {
    rv32_abort_request();
    return(())
  };
  if rv32_request_kind_reg == RV32_Store then {
    let width = rv32_request_width;
    if width < 1 then rv32_abort_request()
    else {
      rv32_write_commit = rv32_flat_write((),64,rv32_request_address,width,truncate(rv32_request_data,8 * width));
      ()
    }
  }
}

val rv32_read_ram : forall 'n, 0 < 'n <= max_mem_access .
  (bool, bool, physaddrbits, int('n)) -> bits(8 * 'n)
function rv32_read_ram(fetch, plain, addr, width) = {
  let address : bits(64) = zero_extend(addr);
  if width > 8 | (fetch & rv32_request_kind_reg != RV32_Fetch)
     | (not(fetch) & (not(plain) | rv32_request_kind_reg != RV32_Load)) then {
    rv32_abort_request();
    return(sail_zeros(8 * width))
  };
  let first = rv32_request_mask == 0x00;
  match rv32_record_fragment(address,width) {
    None() => sail_zeros(8 * width),
    Some(offset) => {
      if fetch then {
        let code_offset = unsigned(sub_bits(address,rv32_code_address));
        if code_offset + width > rv32_code_size then {
          rv32_abort_request();
          return(sail_zeros(8 * width))
        };
        let fragment = truncate(rv32_code_word >> (8 * code_offset),8 * width);
        rv32_request_data = rv32_request_data | (zero_extend(fragment) << (8 * offset));
        fragment
      } else {
        if first then {
          let original_width = rv32_request_width;
          if original_width < 1 then {
            rv32_abort_request();
            return(sail_zeros(8 * width))
          };
          rv32_request_data = zero_extend(rv32_flat_read((),64,rv32_request_address,original_width))
        };
        truncate(rv32_request_data >> (8 * offset),8 * width)
      }
    },
  }
}

val rv32_write_ram : forall 'n, 0 < 'n <= max_mem_access .
  (bool, physaddrbits, int('n), bits(8 * 'n)) -> bool
function rv32_write_ram(plain, addr, width, value) = {
  if not(plain) | width > 8 | rv32_request_kind_reg != RV32_Store then {
    rv32_abort_request();
    return(false)
  };
  match rv32_record_fragment(zero_extend(addr),width) {
    None() => false,
    Some(offset) => {
      rv32_request_data = rv32_request_data | (zero_extend(value) << (8 * offset));
      true
    },
  }
}

// A dirty GPR has arbitrary contents. Only a full-width copy into another
// scratch slot can defer the obligation until the value is consumed.
register rv32_observe_gprs : bool = false
register rv32_dirty_read : bool = false
register rv32_dirty_gprs : bits(32) = 0x00000000
register rv32_wrote_link : bool = false
register rv32_return_edge : bool = false
register xdp_redirected : bool = false

function rv32_read_gpr(index : int) -> unit = {
  if rv32_observe_gprs & (rv32_dirty_gprs & (0x00000001 << index)) != 0x00000000 then
    rv32_dirty_read = true
}

function rv32_write_gpr(index : range(0,31), value : bits(64)) -> unit = {
  if rv32_observe_gprs then {
    xdp_regs[index] = value;
    rv32_dirty_gprs = rv32_dirty_gprs & not_vec(0x00000001 << index);
    if index == 1 then rv32_wrote_link = true
  }
}

// Called after upstream ADDI rd,rs1,0 has read its only operand and written
// rd. The normal write callback cleared rd, including when rd == rs1.
// Restore invalidity for t0-t6 or a3-a7 only. This excludes link, return,
// frame and lookup inputs, and every destination that survives dispatch.
function rv32_finish_copy(index : range(0,31)) -> unit = {
  let scratch = (index >= 5 & index <= 7) | (index >= 13 & index <= 17) | index >= 28;
  if rv32_observe_gprs & rv32_code_size == 4 & rv32_dirty_read & scratch then {
    rv32_dirty_gprs = rv32_dirty_gprs | (0x00000001 << index);
    rv32_dirty_read = false
  }
}
