// The executor carries a byte address and a register vector between Nodes.
// The upstream decoder and all execution rules use the architectural
// register file and its slot PC.
register ebpf_saved_gprs : bits(16) = 0x0000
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

function handle_ebpf_result(result : ExecutionResult, word : bits(64)) -> unit =
  match result {
    Retire_Success() => (),
    Program_Exit() =>
      if (ebpf_dirty_gprs & 0x0001) != 0x0000 then xdp_unsupported(word)
      else xdp_emit(0x01,sail_zeros(64),0,zero_extend(r0[31..0])),
    Call_Request(CallByStaticID, id) => {
      // The supported lookup consumes R1 and R2. Keep the complete physical
      // snapshot while refusing to derive results from unproved ABI inputs.
      if (ebpf_dirty_gprs & 0x0006) != 0x0000 then xdp_unsupported(word)
      else {
        let args = [r5,r4,r3,r2,r1];
        r0 = invoke_helper(zero_extend(id),args,sub_bits(r10,bpf_stack_frame_size_bits),r10,0x40,word);
        ebpf_dirty_gprs = (ebpf_dirty_gprs & 0x03c0) | 0x003e
      }
    },
    Internal_Call_Request(imm) => {
      let callee_stack_top = sub_bits(r10,bpf_stack_frame_size_bits);
      if r10 == xdp_stack_top then {
        ebpf_saved_gprs = ebpf_dirty_gprs & 0x03c0;
        let _ = begin_internal_call(imm,callee_stack_top);
        ebpf_dirty_gprs = (ebpf_dirty_gprs & 0x003e) | 0x03c1
      } else xdp_unsupported(word)
    },
    Stack_Free_Request(_) =>
      if (ebpf_dirty_gprs & 0x0001) != 0x0000 then xdp_unsupported(word)
      else {
        ebpf_dirty_gprs = ebpf_saved_gprs | 0x003e;
        ebpf_saved_gprs = 0x0000
      },
    _ => xdp_unsupported(word),
  }

// Isla needs the actual runtime setup to materialize the initial empty list
// for the upstream call stack.
function xdp_initialize_ebpf(isa : bits(8)) -> bool = {
  if isa != 0x00 | xdp_pc[2..0] != 0b000 then return(false);
  init_program_runtime(HostLittleEndian,unsigned(xdp_pc[63..3]),0,xdp_ctx_base,xdp_stack_top);
  xdp_check_stack_initialization = true;
  ebpf_dirty_gprs = 0x03fd;
  true
}

function xdp_step(isa : bits(8), word : bits(64), extra : bits(64)) -> unit = {
  begin_xdp_step();
  if isa == 0x00 then {
    load_ebpf_state();
    xdp_ebpf_word = word;
    ebpf_dirty_read = false;
    ebpf_observe_gprs = true;
    let result = execute_ebpf_word(word,extra);
    ebpf_observe_gprs = false;
    if ebpf_dirty_read then {
      begin_xdp_step();
      xdp_unsupported(word)
    // The backend records terminating XDP faults. They take priority over
    // the generic architectural failure returned by a refused store.
    } else if xdp_event.kind != 0x04 & xdp_event.kind != 0x05 & xdp_uninitialized_read == false then
      handle_ebpf_result(result,word);
    if xdp_uninitialized_read == false then save_ebpf_state()
  } else xdp_unsupported(word)
}
