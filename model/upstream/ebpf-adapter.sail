// The executor carries a byte address and a register vector between Nodes.
// The upstream decoder and all execution rules use the architectural
// register file and its slot PC.

function load_ebpf_state() -> unit = {
  PC = unsigned(xdp_pc[63..3]);
  foreach (index from 0 to 10) {
    X(RegIdx(index)) = xdp_regs[index]
  }
}

function save_ebpf_state() -> unit = {
  xdp_pc = to_64bits(8 * PC);
  foreach (index from 0 to 10) {
    xdp_regs[index] = X(RegIdx(index))
  }
}

function execute_ebpf_word(word : ebpf_insn, extra : ebpf_insn) -> ExecutionResult = {
  let canonical = canonicalize_insn_word(word);
  if canonical[7 .. 0] == 0x18 then
    // The Node loader supplies the two words from the same instruction.
    // Use a local list for decoding while leaving the actual slot PC intact.
    match decode_ldimm64([|word, extra|], 0, canonical) {
      Some(instruction) => match instruction {
        BPF_LD_IMM64(LdImm64Constant, _, _, _) => execute(instruction),
        BPF_LD_IMM64(LdImm64MapFd, _, lo, hi) if (hi @ lo) == xdp_map_base
             & xdp_map_base != sail_zeros(64) => execute(instruction),
        _ => Illegal_Instruction("unbound ldimm64 environment operand"),
      },
      None() => Illegal_Instruction("invalid ldimm64 encoding"),
    }
  else execute(encdec(canonical))
}

function invoke_ebpf_helper(kind : call_type, id : bits(64)) -> unit = {
  xdp_call_id = id;
  if kind != CallByStaticID | xdp_call_id != 0x0000000000000001 then throw(Xdp_stop(0x14));
  if (ebpf_dirty_gprs & 0x0006) != 0x0000 then throw(Xdp_stop(0x15));
  if xdp_map_base == sail_zeros(64) | r1 != xdp_map_base then throw(Xdp_stop(0x16));
  // The XPost lookup signature consumes a four-byte little-endian key.
  // A short packet fails argument validation before the helper dereference.
  if xdp_ebpf_object == 0x01 & unsigned(sub_bits(r2,xdp_packet_base)) + 4 > unsigned(xdp_len)
    then throw(Xdp_stop(0x17));
  let key = ebpf_read_mem_bytes(Read_plain, r2, 4);
  r0 = xdp_lookup(key);
  ebpf_dirty_gprs = (ebpf_dirty_gprs & 0x03c0) | 0x003e
}

function handle_ebpf_result(result : ExecutionResult) -> unit =
  match result {
    Retire_Success() => (),
    Program_Exit() =>
      if (ebpf_dirty_gprs & 0x0001) != 0x0000 then throw(Xdp_stop(0x13))
      else {
        xdp_action = zero_extend(r0[31..0]);
        xdp_status = 0x01
      },
    Call_Request(kind, id) => invoke_ebpf_helper(kind,zero_extend(id)),
    _ => throw(Xdp_stop(0x05)),
  }

// Materialize the upstream call stack even for a single-function entry.
function xdp_initialize(isa : bits(8)) -> bool = {
  if isa != 0x00 | xdp_pc[2..0] != 0b000 then return(false);
  init_program_runtime(HostLittleEndian,unsigned(xdp_pc[63..3]),0,xdp_ctx_base,xdp_stack_top);
  xdp_check_stack_initialization = true;
  ebpf_dirty_gprs = 0x03fd;
  true
}

function xdp_step(isa : bits(8), word : bits(64), extra : bits(64)) -> unit = {
  xdp_status = 0x00;
  xdp_redirected = false;
  try {
    if isa != 0x00 then throw(Xdp_stop(0x10));
    load_ebpf_state();
    ebpf_dirty_read = false;
    ebpf_observe_gprs = true;
    let result = execute_ebpf_word(word,extra);
    ebpf_observe_gprs = false;
    if ebpf_dirty_read then throw(Xdp_stop(0x11));
    handle_ebpf_result(result);
    save_ebpf_state()
  } catch {
    Xdp_stop(status) => {
      ebpf_observe_gprs = false;
      xdp_status = status
    }
  }
}

function ebpf_access(s : xdp_shape, RegIdx(base) : regidx, off : off16,
                     size : mem_size, role : bits(8)) -> xdp_shape = {
  let n : bits(8) = match size {
    MemByte => 0x01, MemHalf => 0x02, MemWord => 0x04, MemDouble => 0x08,
  };
  {s with role = role, base_reg = get_slice_int(8,base,0),
          displacement = off, width = n}
}

function xdp_decode(pc : bits(64), word : bits(64), extra : bits(64),
                    _zero_site : bool) -> option(xdp_shape) = {
  let canonical = canonicalize_insn_word(word);
  let wide = canonical[7..0] == 0x18;
  let decoded = if wide then decode_ldimm64([|word,extra|],0,canonical)
                else Some(encdec(canonical));
  let fall = if wide then pc + 0x0000000000000010 else pc + 0x0000000000000008;
  match decoded {
    None() => None(),
    Some(op) => {
      let s = xdp_shape_of(op,fall,fall,0x00,0x00);
      Some(match op {
        BPF_JA(JMP64,off,_) => {s with flow = 0x02, destination = fall + sign_extend(off @ 0b000)},
        BPF_JA(JMP32,_,imm) => {s with flow = 0x02, destination = fall + sign_extend(imm @ 0b000)},
        BPF_JMP_CMP(_,_,_,_,off,_,_) => {s with flow = 0x01, destination = fall + sign_extend(off @ 0b000)},
        // request_tail_call selects code through the table and index in
        // r2 and r3, even though a failing lookup can fall through.
        BPF_TAIL_CALL() => {s with flow = 0x03},
        BPF_EXIT() => {s with flow = 0x04, role = 0x04},
        BPF_CALL(CallInternal,_) => {s with flow = 0x05},
        BPF_CALL(CallByStaticID,0x00000001) => ebpf_access(s,RegIdx(2),0x0000,MemWord,0x03),
        BPF_CALL(_,_) => {s with role = 0x03},
        BPF_LDX_MEM(size,_,src,off) => ebpf_access(s,src,off,size,0x01),
        BPF_LDX_MEMSX(size,_,src,off) => ebpf_access(s,src,off,size,0x01),
        BPF_ST_MEM(size,dst,off,_) => ebpf_access(s,dst,off,size,0x02),
        BPF_STX_MEM(size,dst,_,off) => ebpf_access(s,dst,off,size,0x02),
        _ => s,
      })
    },
  }
}
