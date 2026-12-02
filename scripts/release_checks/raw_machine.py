"""Independent concrete execution for the release witness instruction subset."""

import operator
import re
import struct
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

U32 = (1 << 32) - 1
U64 = (1 << 64) - 1
RETURN = U32 & ~1
STACK_BYTES = 1024
RV_REGISTERS = dict(zip(
    "zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 "
    "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split(), range(32),
))
RV_REGISTERS.update({f"x{i}": i for i in range(32)}, fp=8)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def signed(value, bits):
    sign = 1 << (bits - 1)
    return (value & (sign - 1)) - (value & sign)


def integer(text):
    if re.fullmatch(r"[+-]?[0-9]+", text):
        return int(text, 10)
    if re.fullmatch(r"[+-]?0[xX][0-9a-fA-F]+", text):
        return int(text, 16)
    raise ValueError(f"unknown immediate {text!r}")


@dataclass(frozen=True)
class Event:
    pc: int
    kind: str
    fields: dict


class Memory:
    def __init__(self, binding, packet, ctx_extra, rodata=None, map_contract=None, slots=()):
        self.packet = bytearray(packet)
        self.stack_top = binding["stack_top"]
        self.ctx = binding["ctx_base"]
        self.packet_base = binding["packet_base"]
        require(len(ctx_extra) == 8, "expected eight context bytes")
        self.regions = []
        self.events = []
        self.add("packet", self.packet_base, self.packet)
        self.add("ctx", self.ctx, bytearray(
            struct.pack("<II", self.packet_base, self.packet_base + len(packet)) + ctx_extra
        ))
        self.add("stack", self.stack_top - STACK_BYTES, bytearray(STACK_BYTES))
        if rodata:
            self.add("rodata", *rodata)
        self.map = map_contract
        self.map_binding = binding.get("map")
        self.keys = {}
        require(bool(self.map) == bool(self.map_binding), "missing map contract or binding")
        if self.map:
            require(len(slots) == self.map["entries"], "incomplete map state")
            for index, (present, key, value) in enumerate(slots):
                if present:
                    require(key not in self.keys, "duplicate occupied map key")
                    address = self.map_binding["values_base"] + 8 * index
                    self.keys[key] = address
                    self.add("map", address, bytearray(value), key)

    def add(self, kind, base, data, key=None):
        end = base + len(data)
        require(0 <= base <= end <= U32 + 1, f"invalid {kind} address")
        if data:
            for _, other, existing, _ in self.regions:
                require(end <= other or base >= other + len(existing), f"overlapping {kind} region")
            self.regions.append((kind, base, data, key))

    def emit(self, pc, kind, **fields):
        self.events.append(Event(pc, kind, fields))

    def access(self, pc, addr, width, value=None, key_read=False):
        require(width in (1, 2, 4, 8), f"unsupported memory width {width}")
        for kind, base, data, key in self.regions:
            offset = addr - base
            if 0 <= offset <= len(data) - width:
                break
        else:
            raise ValueError(f"unbound or out-of-bounds access at PC {pc:#x}: {addr:#x}/{width}")
        if key_read:
            require(kind in ("stack", "packet", "rodata"), f"unsupported helper key object {kind}")
        writing = value is not None
        if writing:
            require(kind != "rodata", "write to read-only data")
            require(kind != "ctx" or offset >= 8, "write to context packet pointers")
            value &= (1 << (8 * width)) - 1
            data[offset:offset + width] = value.to_bytes(width, "little")
        else:
            value = int.from_bytes(data[offset:offset + width], "little")
        if kind == "map":
            self.emit(pc, "map_write" if writing else "map_read",
                      map_id=self.map["id"], key=key, offset=offset, width=width, value=value)
        elif writing and kind in ("packet", "ctx"):
            event = "context_write" if kind == "ctx" else "packet_write"
            self.emit(pc, event, offset=offset, width=width, value=value)
        return value

    def lookup(self, pc, helper, handle, key_pointer):
        require(helper == 1 and self.map_binding is not None, f"unsupported helper {helper}")
        require(handle == self.map_binding["handle"], f"unbound map handle {handle:#x}")
        key = self.access(pc, key_pointer, 4, key_read=True)
        self.emit(pc, "helper_call", helper_id=helper, map_id=self.map["id"], key=key)
        address = self.keys.get(key, 0)
        self.emit(pc, "map_lookup", hit=int(address != 0), map_id=self.map["id"], key=key)
        return address


def disassemble(raw, decimal=False):
    """Ask LLVM to decode exactly the executable release region, including RVC."""
    statements = [".text"]
    offset = 0
    while offset < len(raw):
        width = 4 if raw[offset] & 3 == 3 else 2
        word = raw[offset:offset + width]
        require(len(word) == width, f"truncated RV32 word at {offset:#x}")
        statements.append(f".insn {width}, {int.from_bytes(word, 'little'):#x}")
        offset += width
    with tempfile.TemporaryDirectory() as directory:
        obj = Path(directory) / "code.o"
        subprocess.run(["llvm-mc", "-triple=riscv32", "-mattr=+c,+m", "-filetype=obj", "-o", obj],
                       input="\n".join(statements) + "\n", text=True, check=True)
        radix = "--no-print-imm-hex" if decimal else "--print-imm-hex"
        asm = subprocess.check_output(["llvm-objdump", "-d", "-M", "no-aliases", radix, obj],
                                      text=True)
    return decode_listing(raw, asm)


def decode_listing(raw, asm):
    instructions = {}
    offset = 0
    for line in asm.splitlines():
        if not re.match(r"^\s*[0-9a-fA-F]+:", line):
            continue
        match = re.fullmatch(
            r"\s*([0-9a-fA-F]+):\s+([0-9a-fA-F]{4}|[0-9a-fA-F]{8})\s+"
            r"([\w.]+)(?:\s+(.*?))?\s*", line,
        )
        require(match is not None, f"unsupported RV32 disassembly: {line}")
        pc, word, opcode, operands = match.groups()
        width = len(word) // 2
        require(int(pc, 16) == offset, f"gap or duplicate RV32 instruction at {pc}")
        require(raw[offset:offset + width] == int(word, 16).to_bytes(width, "little"),
                f"RV32 disassembly bytes differ at {pc}")
        args = re.sub(r"\s+<[^<>]+>$", "", operands or "")
        instructions[offset] = width, opcode, tuple(x.strip() for x in args.split(",")) if args else ()
        offset += width
    require(offset == len(raw), "RV32 disassembly did not cover the executable region")
    return instructions


def register(name):
    if name not in RV_REGISTERS:
        raise ValueError(f"unknown RV32 register {name!r}")
    return RV_REGISTERS[name]


RV_ALU = {
    "add": operator.add, "sub": operator.sub, "and": operator.and_, "or": operator.or_,
    "xor": operator.xor, "mul": operator.mul, "sltu": operator.lt,
    "slt": lambda a, b: signed(a, 32) < signed(b, 32),
    "sll": lambda a, b: a << (b & 31), "srl": lambda a, b: a >> (b & 31),
    "sra": lambda a, b: signed(a, 32) >> (b & 31),
    "divu": lambda a, b: a // b if b else U32, "remu": lambda a, b: a % b if b else a,
}
RV_IMM = {f"{op}i": op for op in ("add", "and", "or", "xor", "slt", "sll", "srl", "sra")}
RV_IMM["sltiu"] = "sltu"
RV_C_ALU = {"c.add", "c.sub", "c.and", "c.or", "c.xor"}
RV_C_IMM = {"c.addi", "c.addi16sp", "c.andi", "c.slli", "c.srli", "c.srai"}
RV_IMM.update({"addi16sp": "add", "c.addi4spn": "add"})
RV_LOAD = {"lb": (1, True), "lh": (2, True), "lw": (4, True),
           "lbu": (1, False), "lhu": (2, False), "c.lw": (4, True), "c.lwsp": (4, True)}
RV_STORE = {"sb": 1, "sh": 2, "sw": 4, "c.sw": 4, "c.swsp": 4}
RV_BRANCH = {
    "beq": operator.eq, "bne": operator.ne, "bltu": operator.lt, "bgeu": operator.ge,
    "blt": lambda a, b: signed(a, 32) < signed(b, 32),
    "bge": lambda a, b: signed(a, 32) >= signed(b, 32),
    "c.beqz": operator.eq, "c.bnez": operator.ne,
}


def run_rv(instructions, mem, base, entry, lookup_target=None, prefix=None):
    regs = [0] * 32
    regs[1], regs[2], regs[10] = U32, mem.stack_top, mem.ctx

    def read(reg):
        return regs[register(reg)]

    def write(reg, value):
        index = register(reg)
        if index:
            regs[index] = value & U32

    def address(operand):
        match = re.fullmatch(r"([^()]+)\((\w+)\)", operand)
        require(match is not None, f"invalid RV32 address {operand!r}")
        offset, reg = match.groups()
        return (read(reg) + integer(offset)) & U32

    pc = entry
    for _ in range(100_000):
        require(pc in instructions, f"unbound RV32 instruction at {pc:#x}")
        width, op, args = instructions[pc]
        following = pc + width
        try:
            if op in ("lui", "c.lui", "auipc", "c.li", "c.mv"):
                dst, src = args
                value = read(src) if op == "c.mv" else integer(src)
                if op in ("lui", "c.lui", "auipc"):
                    value <<= 12
                write(dst, base + pc + value if op == "auipc" else value)
            elif op in RV_ALU or op in RV_IMM or op in RV_C_ALU or op in RV_C_IMM:
                if op in RV_C_ALU or op in RV_C_IMM:
                    dst, right = args
                    lhs = read(dst)
                    operation = RV_IMM[op[2:]] if op in RV_C_IMM else op[2:]
                    rhs = integer(right) & U32 if op in RV_C_IMM else read(right)
                else:
                    dst, left, right = args
                    lhs = read(left)
                    operation = RV_IMM[op] if op in RV_IMM else op
                    rhs = integer(right) & U32 if op in RV_IMM else read(right)
                write(dst, RV_ALU[operation](lhs, rhs))
            elif op in RV_LOAD:
                dst, src = args
                size, extend = RV_LOAD[op]
                at = address(src)
                require(at % size == 0, "misaligned RV32 load")
                value = mem.access(pc, at, size)
                write(dst, signed(value, size * 8) if extend else value)
            elif op in RV_STORE:
                src, dst = args
                size = RV_STORE[op]
                at = address(dst)
                require(at % size == 0, "misaligned RV32 store")
                mem.access(pc, at, size, read(src))
            elif op in RV_BRANCH:
                if op.startswith("c."):
                    left, target = args
                    rhs = 0
                else:
                    left, right, target = args
                    rhs = read(right)
                destination = integer(target)
                if RV_BRANCH[op](read(left), rhs):
                    following = destination
            elif op in ("c.j", "c.jal", "jal", "c.jr", "c.jalr", "jalr"):
                if op in ("c.j", "c.jal"):
                    target, = args
                    dst = "ra" if op == "c.jal" else "zero"
                    target = base + integer(target)
                elif op == "jal":
                    dst, target = args
                    target = base + integer(target)
                elif op in ("c.jr", "c.jalr"):
                    src, = args
                    dst = "ra" if op == "c.jalr" else "zero"
                    target = read(src) & ~1
                else:
                    dst, src = args
                    target = address(src) & ~1
                write(dst, base + following)
                if target == RETURN:
                    mem.emit(pc, "finish", action=read("a0"))
                    return mem.events
                if target == lookup_target:
                    require(read("ra") == base + following and register(dst) == 1,
                            "unexpected helper return address")
                    write("a0", mem.lookup(pc, read("a0"), read("a1"), read("a2")))
                else:
                    following = target - base
            else:
                raise ValueError(f"unsupported RV32 instruction {op}")
        except ValueError as error:
            raise ValueError(f"RV32 at image offset {pc:#x}: {error}") from error
        if prefix is not None and len(mem.events) >= prefix:
            return mem.events
        pc = following
    raise ValueError("RV32 step limit reached")


BPF_ALU = {
    0: operator.add, 1: operator.sub, 2: operator.mul, 3: lambda a, b: a // b if b else 0,
    4: operator.or_, 5: operator.and_, 6: operator.lshift, 7: operator.rshift,
    9: lambda a, b: a % b if b else a, 10: operator.xor, 11: lambda a, b: b,
    12: operator.rshift,
}
BPF_BRANCH = {
    1: operator.eq, 2: operator.gt, 3: operator.ge, 4: lambda a, b: a & b,
    5: operator.ne, 6: operator.gt, 7: operator.ge, 10: operator.lt, 11: operator.le,
    12: operator.lt, 13: operator.le,
}
BPF_SIZE = {0: 4, 8: 2, 16: 1, 24: 8}


def run_bpf(raw, file_base, relocations, mem, prefix=None):
    require(len(raw) % 8 == 0, "incomplete eBPF instruction slot")
    regs = [0] * 11
    regs[1], regs[10] = mem.ctx, mem.stack_top
    pc = 0
    continuation = set()
    offset = 0
    while offset < len(raw):
        if raw[offset] == 0x18:
            require(offset + 16 <= len(raw), "truncated eBPF LDDW")
            continuation.add(offset + 8)
            offset += 16
        else:
            offset += 8
    for _ in range(100_000):
        require(0 <= pc <= len(raw) - 8 and pc % 8 == 0 and pc not in continuation,
                f"unbound eBPF instruction at {pc:#x}")
        opcode, operands, off, imm = struct.unpack_from("<BBhi", raw, pc)
        dst, src = operands & 15, operands >> 4
        cls, op = opcode & 7, opcode >> 4
        location = file_base + pc
        require(dst < len(regs) and src < len(regs), f"unknown eBPF register at {location:#x}")
        following = pc + 8
        if opcode == 0x18:
            upper_zero, high = struct.unpack_from("<Ii", raw, pc + 8)
            require(not (src or off or upper_zero or dst == 10), f"unsupported LDDW at {location:#x}")
            regs[dst] = ((high << 32) | (imm & U32)) & U64
            if pc in relocations:
                require(regs[dst] == 0, "unsupported eBPF relocation addend")
                regs[dst] = relocations[pc]
            following += 8
        elif cls in (1, 2, 3) and opcode & 0xe0 == 0x60:
            width = BPF_SIZE[opcode & 0x18]
            if cls == 1:
                require(imm == 0 and dst != 10, f"invalid eBPF load at {location:#x}")
                regs[dst] = mem.access(location, (regs[src] + off) & U64, width)
            else:
                require((cls == 2 and src == 0) or (cls == 3 and imm == 0),
                        f"invalid eBPF store at {location:#x}")
                mem.access(location, (regs[dst] + off) & U64, width, regs[src] if cls == 3 else imm)
        elif cls in (4, 7) and op in BPF_ALU:
            require(off == 0 and dst != 10 and (imm == 0 if opcode & 8 else src == 0),
                    f"unsupported eBPF ALU operands at {location:#x}")
            bits = 32 if cls == 4 else 64
            mask = (1 << bits) - 1
            lhs = regs[dst] & mask
            rhs = (regs[src] if opcode & 8 else imm) & mask
            if op in (6, 7, 12):
                rhs &= bits - 1
            if op == 12:
                lhs = signed(lhs, bits)
            regs[dst] = BPF_ALU[op](lhs, rhs) & mask
        elif opcode == 0x85:
            require(operands == off == 0, f"unsupported eBPF call at {location:#x}")
            regs[0] = mem.lookup(location, imm, regs[1], regs[2])
        elif opcode == 0x95:
            require(operands == off == imm == 0, f"invalid eBPF exit at {location:#x}")
            mem.emit(location, "finish", action=regs[0] & U32)
            return mem.events
        elif opcode == 0x05:
            require(operands == imm == 0, f"unsupported eBPF jump at {location:#x}")
            following += off * 8
        elif cls in (5, 6) and op in BPF_BRANCH:
            require(imm == 0 if opcode & 8 else src == 0,
                    f"unsupported eBPF jump operands at {location:#x}")
            bits = 32 if cls == 6 else 64
            mask = (1 << bits) - 1
            lhs, rhs = regs[dst] & mask, (regs[src] if opcode & 8 else imm) & mask
            if op in (6, 7, 12, 13):
                lhs, rhs = signed(lhs, bits), signed(rhs, bits)
            if BPF_BRANCH[op](lhs, rhs):
                following += off * 8
        else:
            raise ValueError(f"unsupported eBPF opcode {opcode:#x} at {location:#x}")
        if prefix is not None and len(mem.events) >= prefix:
            return mem.events
        pc = following
    raise ValueError("eBPF step limit reached")
