// Retain the checker transfer function. Parameterize just the incoming packet
// register's known prefix; every value of the unsigned 8-bit field is legal.
function symbolic_read_check(word : ebpf_insn, extent : bits(8)) -> check_outcome = {
  let packet = ptr_reg(CPacket, 0, 0, unsigned(extent));
  let incoming = check_put(check_init(), RegIdx(1), packet);
  if check_encoding(word)
  then check_transfer(encdec(word), incoming)
  else CHalt(CheckUnsupported)
}
