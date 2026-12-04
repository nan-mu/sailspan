default Order dec
$include <prelude.sail>

// The initial XDP context, frame-zero stack and packet each have a single
// provenance. This fragment has no helper or variable-offset transfer.
enum abs_kind = { Uninitialized, Scalar, ContextPtr, StackPtr, PacketPtr, PacketEndPtr }
function kind_code(k : abs_kind) -> bits(8) = match k {
  Uninitialized => 0x00, Scalar => 0x01, ContextPtr => 0x02,
  StackPtr => 0x03, PacketPtr => 0x04, PacketEndPtr => 0x05
}
function same_kind(a : abs_kind, b : abs_kind) -> bool = kind_code(a) == kind_code(b)

struct abs_reg = { kind : abs_kind, offset : int, range : int, min : bits(64), max : bits(64) }
struct abs_state = {
  regs : vector(11, abs_reg),
  stack_init : vector(512, bool),
  packet_range : int
}
struct abs_step = {
  state : abs_state, second_state : abs_state,
  status : bits(8),
  first : int, second : int, has_second : bool, widened : bool,
  first_range : int, second_range : int
}
register checker_pc : bits(64)

function pointer(k : abs_kind, o : int) -> abs_reg =
  struct {kind = k, offset = o, range = 0, min = sail_zeros(64), max = sail_zeros(64)}

function scalar(lo : bits(64), hi : bits(64)) -> abs_reg =
  struct {kind = Scalar, offset = 0, range = 0, min = lo, max = hi}

function checker_initial() -> abs_state = {
  var regs : vector(11, abs_reg) = vector_init(pointer(Uninitialized, 0));
  regs[1] = pointer(ContextPtr, 0);
  regs[10] = pointer(StackPtr, 0);
  struct {regs = regs, stack_init = vector_init(false), packet_range = 0}
}

function abs_next(st : abs_state, status : bits(8), next : int) -> abs_step =
  struct {state = st, second_state = st, status = status,
          first = next, second = 0, has_second = false, widened = false,
          first_range = st.packet_range, second_range = st.packet_range}

function branches(first_state : abs_state, second_state : abs_state, next : int,
                  target : int, widened : bool) -> abs_step =
  struct {state = first_state, second_state = second_state, status = 0x00,
          first = next, second = target, has_second = true, widened = widened,
          first_range = first_state.packet_range, second_range = second_state.packet_range}

function refine_packet(initial : abs_state, bound : int) -> abs_state = {
  var st = initial;
  if bound > st.packet_range then st.packet_range = bound;
  foreach (i from 0 to 10) {
    let reg = st.regs[i];
    if same_kind(reg.kind, PacketPtr) & bound > reg.range then
      st.regs[i] = struct {kind = reg.kind, offset = reg.offset, range = bound, min = reg.min, max = reg.max}
  };
  st
}

function packet_branches(initial : abs_state, next : int, target : int,
                         r : range(0,10), bound : int, strict : bool,
                         good_taken : bool) -> abs_step = {
  let range = if strict & bound > 0 then bound + 1 else bound;
  let good = refine_packet(initial, range);
  var bad = initial;
  let reg = bad.regs[r];
  bad.regs[r] = struct {kind = reg.kind, offset = reg.offset, range = -1, min = reg.min, max = reg.max};
  if good_taken then branches(bad, good, next, target, false)
  else branches(good, bad, next, target, false)
}

function mem_max(width : int) -> bits(64) = match width {
  1 => 0x00000000000000ff, 2 => 0x000000000000ffff,
  4 => 0x00000000ffffffff, _ => 0xffffffffffffffff
}

function checker_step(word : bits(64), extra : bits(64), slot : int, input : abs_state) -> abs_step = {
  var st = input;
  let op = word[7..0];
  let dst = unsigned(word[11..8]);
  let src = unsigned(word[15..12]);
  let off = signed(word[31..16]);
  let imm = signed(word[63..32]);
  let cls = op[2..0];
  let subop = op[7..4];
  let source_reg = op[3..3] == 0b1;
  let next = slot + 1;
  let target = next + off;
  let insn_size = op[4..3];
  let width : int = match insn_size { 0b00 => 4, 0b01 => 2, 0b10 => 1, _ => 8 };
  if dst > 10 | src > 10 then abs_next(st, 0x10, next)
  else {
    let d = st.regs[dst];
    let s = st.regs[src];
    let operand = if source_reg then s else scalar(get_slice_int(64, imm, 0), get_slice_int(64, imm, 0));
    if op == 0x95 & dst == 0 & src == 0 & off == 0 & imm == 0 then {
      let result = st.regs[0];
      if same_kind(result.kind, Scalar) then abs_next(st, 0x01, next)
      else abs_next(st, 0x11, next)
    } else if op == 0x18 & src == 0 & off == 0 then {
      if dst == 10 then abs_next(st, 0x10, next)
      else {
        let value = extra[63..32] @ word[63..32];
        st.regs[dst] = scalar(value, value);
        abs_next(st, 0x00, slot + 2)
      }
    } else if (cls == 0b111 | cls == 0b100) & off == 0
                & (if source_reg then imm == 0 else src == 0) then {
      if dst == 10 then abs_next(st, 0x10, next)
      else if same_kind(operand.kind, Uninitialized) | (subop != 0xb & same_kind(d.kind, Uninitialized))
      then abs_next(st, 0x12, next)
      else if subop == 0xb then {
        if cls == 0b111 then { st.regs[dst] = operand; abs_next(st, 0x00, next) }
        else if not_bool(same_kind(operand.kind, Scalar)) then abs_next(st, 0x02, next)
        else {
          st.regs[dst] = if operand.min == operand.max then {
            let v = get_slice_int(64, unsigned(operand.min[31..0]), 0);
            scalar(v, v)
          } else scalar(sail_zeros(64), mem_max(4));
          abs_next(st, 0x00, next)
        }
      } else if (same_kind(d.kind, StackPtr) | same_kind(d.kind, PacketPtr)) & cls == 0b111 & not_bool(source_reg)
                 & (subop == 0x0 | subop == 0x1) then {
        let new_offset = if subop == 0x0 then d.offset + imm else d.offset - imm;
        if new_offset >= -32767 & new_offset <= 32767 & d.range >= 0 then {
          st.regs[dst] = struct {kind = d.kind, offset = new_offset, range = d.range, min = d.min, max = d.max};
          abs_next(st, 0x00, next)
        } else abs_next(st, 0x02, next)
      } else if same_kind(d.kind, Scalar) & same_kind(operand.kind, Scalar) &
                (subop == 0x0 | subop == 0x1 | subop == 0x4 | subop == 0x5 | subop == 0xa) then {
        st.regs[dst] = if d.min == d.max & operand.min == operand.max then {
          let result : bits(64) = match subop {
            0x0 => d.min + operand.min, 0x1 => sub_bits(d.min,operand.min),
            0x4 => d.min | operand.min, 0x5 => d.min & operand.min, _ => xor_vec(d.min, operand.min)
          };
          let result = if cls == 0b100 then get_slice_int(64, unsigned(result[31..0]), 0) else result;
          scalar(result, result)
        } else scalar(sail_zeros(64), mem_max(if cls == 0b100 then 4 else 8));
        abs_next(st, 0x00, next)
      } else abs_next(st, 0x02, next)
    } else if op[7..5] == 0b011 & (cls == 0b001 | cls == 0b010 | cls == 0b011)
                  & (if cls == 0b010 then src == 0 else imm == 0) then {
      let load = cls == 0b001;
      let base = if load then s else d;
      let index = base.offset + off;
      if (load & dst == 10) then abs_next(st, 0x10, next)
      else if same_kind(base.kind, Uninitialized) | (cls == 0b011 & same_kind(s.kind, Uninitialized)) then abs_next(st, 0x12, next)
      else if cls == 0b011 & not_bool(same_kind(s.kind, Scalar)) then abs_next(st, 0x02, next)
      else if same_kind(base.kind, ContextPtr) then {
        if base.offset != 0 | not_bool(load) | width != 4 then abs_next(st, 0x02, next)
        else if index == 0 | index == 4 then {
          st.regs[dst] = pointer(if index == 0 then PacketPtr else PacketEndPtr, 0);
          abs_next(st, 0x00, next)
        } else if index == 12 | index == 16 then {
          st.regs[dst] = scalar(sail_zeros(64), mem_max(4));
          abs_next(st, 0x00, next)
        } else abs_next(st, 0x02, next)
      } else if same_kind(base.kind, PacketPtr) then {
        if index < 0 | index + width > base.range then abs_next(st, 0x13, next)
        else if width > 1 then abs_next(st, 0x02, next)
        else {
          if load then st.regs[dst] = scalar(sail_zeros(64), mem_max(width));
          abs_next(st, 0x00, next)
        }
      } else if same_kind(base.kind, StackPtr) then {
        if index < -512 | index + width > 0 then abs_next(st, 0x14, next)
        else if fmod_int(index, width) != 0 then abs_next(st, 0x02, next)
        else {
          var initialized : bool = true;
          foreach (j from 0 to 7) {
            if j < width then {
              let pos = index + j + 512;
              if pos >= 0 & pos < 512 then {
                if load then initialized = initialized & st.stack_init[pos]
                else st.stack_init[pos] = true
              }
            }
          };
          if load & not_bool(initialized) then abs_next(st, 0x15, next)
          else {
            if load then st.regs[dst] = scalar(sail_zeros(64), mem_max(width));
            abs_next(st, 0x00, next)
          }
        }
      } else abs_next(st, 0x02, next)
    } else if op == 0x05 & dst == 0 & src == 0 & imm == 0 then abs_next(st, 0x00, target)
    else if cls == 0b101 & (subop == 0x1 | subop == 0x2 | subop == 0x3 | subop == 0x5 | subop == 0xa | subop == 0xb)
                & (if source_reg then imm == 0 else src == 0) then {
      if same_kind(d.kind, Uninitialized) | same_kind(operand.kind, Uninitialized) then abs_next(st, 0x12, next)
      else if same_kind(d.kind, Scalar) & same_kind(operand.kind, Scalar) then {
        if d.min == d.max & operand.min == operand.max then {
          let a = unsigned(d.min);
          let b = unsigned(operand.min);
          let taken : bool = match subop {
            0x1 => a == b, 0x2 => a > b, 0x3 => a >= b,
            0x5 => a != b, 0xa => a < b, _ => a <= b
          };
          abs_next(st, 0x00, if taken then target else next)
        } else branches(st, st, next, target, true)
      } else if (subop == 0x2 | subop == 0x3 | subop == 0xa | subop == 0xb) & source_reg then {
        if same_kind(d.kind, PacketPtr) & same_kind(operand.kind, PacketEndPtr) & d.offset >= 0 & d.range >= 0 then
          match subop {
            0x2 => packet_branches(st, next, target, dst, d.offset, false, false),
            0x3 => packet_branches(st, next, target, dst, d.offset, true, false),
            0xa => packet_branches(st, next, target, dst, d.offset, true, true),
            _   => packet_branches(st, next, target, dst, d.offset, false, true)
          }
        else if same_kind(d.kind, PacketEndPtr) & same_kind(operand.kind, PacketPtr) & operand.offset >= 0 & d.range >= 0 then
          match subop {
            0x2 => packet_branches(st, next, target, src, operand.offset, true, true),
            0x3 => packet_branches(st, next, target, src, operand.offset, false, true),
            0xa => packet_branches(st, next, target, src, operand.offset, false, false),
            _   => packet_branches(st, next, target, src, operand.offset, true, false)
          }
        else abs_next(st, 0x02, next)
      } else abs_next(st, 0x02, next)
    } else abs_next(st, 0x02, next)
  }
}
