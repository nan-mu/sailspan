// Forward-only XDP checker fragment. The input is little-endian instruction
// slots. No packet contents or architectural register values are supplied.
enum check_role = { CUninit, CCtx, CPacket, CEnd, CScalar }
enum check_reason = { CheckAccept, CheckPacketBounds, CheckOperand,
                      CheckUnsupported, CheckJump, CheckBudget, CheckReturn }
struct abs_reg = {
  ak : check_role, aid : int, aoff : int, arange : int,
  amin : int, amax : int, tvalue : int, tmask : int
}
struct abs_regs = { a0 : abs_reg, a1 : abs_reg, a2 : abs_reg, a3 : abs_reg }
enum event_kind = { Visiting, AdvanceTo, Fallthrough, TakenFork, ReadAllowed, ExitChecked, Rejected }
struct check_audit_event = {
  evt_pc : int, evt_kind : event_kind, evt_next : int, evt_reason : check_reason,
  evt_r1 : abs_reg, evt_r2 : abs_reg, evt_r3 : abs_reg
}
register check_event : check_audit_event
register check_fuel : int = 0

function ptr_reg(k : check_role, origin : int, offset : int, coverage : int) -> abs_reg =
  struct { ak=k, aid=origin, aoff=offset, arange=coverage, amin=0, amax=0, tvalue=0, tmask=0 }
function scalar_reg(lo : int, hi : int, value : int, mask : int) -> abs_reg =
  struct { ak=CScalar, aid=0, aoff=0, arange=0, amin=lo, amax=hi, tvalue=value, tmask=mask }

function check_init() -> abs_regs = {
  let u = ptr_reg(CUninit, 0, 0, 0);
  struct { a0=u, a1=ptr_reg(CCtx,0,0,0), a2=u, a3=u }
}
function check_get(s : abs_regs, i : regidx) -> abs_reg =
  match i { RegIdx(0) => s.a0, RegIdx(1) => s.a1, RegIdx(2) => s.a2, RegIdx(3) => s.a3,
            _ => ptr_reg(CUninit,0,0,0) }
function check_put(s : abs_regs, i : regidx, v : abs_reg) -> abs_regs = {
  var out = s;
  match i { RegIdx(0) => out.a0 = v, RegIdx(1) => out.a1 = v,
            RegIdx(2) => out.a2 = v, RegIdx(3) => out.a3 = v, _ => () };
  out
}

function check_record(pc : int, k : event_kind, succ : int, reason : check_reason, s : abs_regs) -> unit =
  check_event = struct { evt_pc=pc, evt_kind=k, evt_next=succ, evt_reason=reason,
                         evt_r1=s.a1, evt_r2=s.a2, evt_r3=s.a3 }

function grow_alias(r : abs_reg, checked : abs_reg) -> abs_reg = {
  var out = r;
  if r.ak == CPacket & r.aid == checked.aid & r.arange < checked.aoff then out.arange = checked.aoff;
  out
}
function establish_packet_range(s : abs_regs, checked : abs_reg) -> abs_regs =
  struct { a0=grow_alias(s.a0,checked), a1=grow_alias(s.a1,checked),
           a2=grow_alias(s.a2,checked), a3=grow_alias(s.a3,checked) }

union check_outcome = {
  CHalt : check_reason,
  CNext : (event_kind, abs_regs),
  CFork : (int, abs_regs, abs_regs)
}

// CNext carries the fall-through state. CFork carries the relative branch
// offset, then the fall-through and jumped-to states, respectively.
function check_transfer(insn : instruction, s : abs_regs) -> check_outcome =
  match insn {
    BPF_MOV64(SRC_K, dst, _, imm) => {
      let n = signed(imm);
      if n < 0 then CHalt(CheckUnsupported)
      else CNext(AdvanceTo,check_put(s,dst,scalar_reg(n,n,n,0)))
    },
    BPF_MOV64(SRC_X, dst, src, _) => {
      let r = check_get(s,src);
      if r.ak == CUninit then CHalt(CheckOperand)
      else CNext(AdvanceTo,check_put(s,dst,r))
    },
    BPF_ADD64(SRC_K, dst, _, imm) => {
      let p = check_get(s,dst);
      let n = signed(imm);
      if p.ak == CPacket & n >= 0 & p.aoff+n <= 65535
      then CNext(AdvanceTo,check_put(s,dst,ptr_reg(CPacket,p.aid,p.aoff+n,p.arange)))
      else CHalt(CheckOperand)
    },
    BPF_LDX_MEM(MemWord, dst, src, off) => {
      if check_get(s,src).ak != CCtx then CHalt(CheckOperand)
      else if off == 0x0000 then CNext(AdvanceTo,check_put(s,dst,ptr_reg(CPacket,0,0,0)))
      else if off == 0x0004 then CNext(AdvanceTo,check_put(s,dst,ptr_reg(CEnd,0,0,0)))
      else CHalt(CheckOperand)
    },
    BPF_LDX_MEM(MemByte, dst, src, off) => {
      let p = check_get(s,src);
      let address_offset = p.aoff + signed(off);
      if p.ak != CPacket then CHalt(CheckOperand)
      else if address_offset < 0 | address_offset + 1 > p.arange then CHalt(CheckPacketBounds)
      else CNext(ReadAllowed,check_put(s,dst,scalar_reg(0,255,0,255)))
    },
    BPF_JMP_CMP(JGT, SRC_X, dst, src, off, _, JMP64) => {
      let p = check_get(s,dst);
      let e = check_get(s,src);
      if p.ak != CPacket | e.ak != CEnd | p.aid != e.aid then CHalt(CheckOperand)
      else CFork(signed(off), establish_packet_range(s,p),
                 check_put(s,dst,ptr_reg(CPacket,p.aid,p.aoff,-2)))
    },
    BPF_JMP_CMP(JEQ, SRC_K, dst, _, off, imm, JMP64) => {
      if check_get(s,dst).ak != CScalar | imm != 0x0000_0000 then CHalt(CheckUnsupported)
      else CFork(signed(off), s, check_put(s,dst,scalar_reg(0,0,0,0)))
    },
    BPF_EXIT() => if s.a0.ak == CScalar then CHalt(CheckAccept) else CHalt(CheckReturn),
    _ => CHalt(CheckUnsupported)
  }

// The full upstream mapping may be partial on malformed bit patterns. Restrict
// its input to canonical encodings understood by this four-register fragment.
function check_encoding(w : ebpf_insn) -> bool = {
  let dst = unsigned(w[11 .. 8]);
  let src = unsigned(w[15 .. 12]);
  let off = w[31 .. 16];
  let imm = w[63 .. 32];
  if dst > 3 | src > 3 then false else match w[7 .. 0] {
    0xb7 => src == 0 & off == 0x0000, // MOV64 K
    0xbf => off == 0x0000 & imm == 0x0000_0000, // MOV64 X
    0x07 => src == 0 & off == 0x0000, // ADD64 K
    0x61 => imm == 0x0000_0000, // LDXW
    0x71 => imm == 0x0000_0000, // LDXB
    0x2d => imm == 0x0000_0000, // JGT64 X
    0x15 => src == 0, // JEQ64 K
    0x95 => w == 0x0000_0000_0000_0095,
    _ => false
  }
}

function check_fail(pc : int, reason : check_reason, s : abs_regs) -> check_reason = {
  check_record(pc,Rejected,-1,reason,s);
  reason
}
function check_path(code : list(ebpf_insn), pc : int, s : abs_regs) -> check_reason = {
  if check_fuel <= 0 then return(check_fail(pc,CheckBudget,s));
  check_fuel = check_fuel - 1;
  check_record(pc,Visiting,pc,CheckAccept,s);
  match fetch_code_word(code,pc) {
    None() => check_fail(pc,CheckJump,s),
    Some(w) => if check_encoding(w) == false then check_fail(pc,CheckUnsupported,s) else
      match check_transfer(encdec(w),s) {
        CHalt(CheckAccept) => { check_record(pc,ExitChecked,-1,CheckAccept,s); CheckAccept },
        CHalt(reason) => check_fail(pc,reason,s),
        CNext(k, after) => {
          check_record(pc,k,pc+1,CheckAccept,after);
          check_path(code,pc+1,after)
        },
        CFork(offset, fall, jumped) => {
          if offset < 0 then return(check_fail(pc,CheckJump,s));
          let target = pc+1+offset;
          check_record(pc,Fallthrough,pc+1,CheckAccept,fall);
          check_record(pc,TakenFork,target,CheckAccept,jumped);
          let first = check_path(code,pc+1,fall);
          if first == CheckAccept then check_path(code,target,jumped) else first
        }
      }
  }
}
function check_program(code : list(ebpf_insn)) -> check_reason = {
  check_fuel = 512;
  check_path(code,0,check_init())
}
