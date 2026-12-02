// Packet domain used by this example: either empty or exactly one octet.
struct xdp_input = { has_first : bool, first_octet : bits(8) }
register xdp_packet : xdp_input = struct { has_first = false, first_octet = 0x00 }

union xdp_observation = {
  XdpStart : unit,
  XdpCtxData : bits(32),
  XdpCtxDataEnd : bits(32),
  XdpReadPacketByte : (bits(32), bits(8)),
  XdpBoundsError : bits(64),
  XdpUnsupportedAccess : bits(64),
  XdpReturnDrop : unit,
  XdpReturnPass : unit,
  XdpOtherAction : bits(64),
}
register xdp_event : xdp_observation = XdpStart()

let xdp_ctx_addr : bits(64) = 0x0000_0000_0010_0000
let xdp_data : bits(32) = 0x0042_0000

function xdp_read(sz : mem_size, addr : bits(64)) -> option(bits(64)) = {
  if sz == MemWord & addr == xdp_ctx_addr then {
    xdp_event = XdpCtxData(xdp_data);
    Some(zero_extend(xdp_data))
  } else if sz == MemWord & addr == xdp_ctx_addr + 0x0000_0000_0000_0004 then {
    let limit = if xdp_packet.has_first then xdp_data + 0x0000_0001 else xdp_data;
    xdp_event = XdpCtxDataEnd(limit);
    Some(zero_extend(limit))
  } else if sz == MemByte & addr == zero_extend(xdp_data) then {
    if xdp_packet.has_first then {
      let value = xdp_packet.first_octet;
      xdp_event = XdpReadPacketByte(0x0000_0000, value);
      Some(zero_extend(value))
    } else {
      xdp_event = XdpBoundsError(addr);
      None()
    }
  } else {
    xdp_event = XdpUnsupportedAccess(addr);
    None()
  }
}

function xdp_finish() -> ExecutionResult = {
  let result = finish_program_or_internal_call();
  match result {
    Program_Exit() => {
      xdp_event = if r0 == 0x0000_0000_0000_0001 then XdpReturnDrop()
                  else if r0 == 0x0000_0000_0000_0002 then XdpReturnPass()
                  else XdpOtherAction(r0);
      result
    },
    _ => result,
  }
}
