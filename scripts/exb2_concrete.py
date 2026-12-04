"""Run the eight EXB2 release kernels on valid full-sized packets.

Usage: python scripts/exb2_concrete.py EXTRACTED_ARCHIVES LIBBPF_MCU_CHECKOUT
Requires rustc and Python unicorn==2.1.4. Emits JSON to stdout.
"""
import argparse
from itertools import zip_longest
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

ORACLE_REV = "ce6693a5aa8c8dea259e28e5aa4521a162f7f671"
PACKET = 0x8000
CTX = 0x4000
STACK = 0x20000
SIZE = 8258
# task id, n, input bytes and scratch bytes, taken from the EXB2 ABI.
CASES = {
    "noop": (0, 0, 0, 0), "prime": (1, 5, 0, 0),
    "log2": (2, 3, 12, 0), "copy": (3, 4, 4, 4),
    "fletcher32": (4, 4, 4, 0), "bsort": (5, 3, 12, 12),
    "strcmp": (6, 3, 8, 0), "matmul": (7, 2, 32, 16),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def request(case):
    task, n, inputs, scratch = case
    buf = bytearray(SIZE)
    struct.pack_into("<IHH7I", buf, 0, 0x32425845, 2, 64, task, n, 2,
                     0, 13, inputs, scratch)
    for i in range(inputs):
        buf[64 + i] = (i * 3 + 1) % 17
    if task == 7:
        struct.pack_into("<8I", buf, 64, *range(1, 9))
    if task == 6:
        buf[64:72] = b"abc\x00abd\x00"
    return bytes(buf)


def build_interpreter(repo, tmp):
    # Add an observer to the pinned interpreter's byte store. Its instruction
    # implementation and memory update remain upstream code.
    for module in ("bpf", "bpf_vm"):
        source = subprocess.check_output(
            ["git", "-C", repo, "show", f"{ORACLE_REV}:jit/src/{module}.rs"], text=True)
        if module == "bpf_vm":
            store = "slot.copy_from_slice(&value.to_le_bytes()[..n]);"
            if source.count(store) != 1:
                raise RuntimeError("unexpected interpreter store implementation")
            source = source.replace(store, store + '''
    if (0x8000..0x8000+8258).contains(&at) {
        println!("{} {} {}", at - 0x8000, n, value & (u64::MAX >> (64-n*8)));
    }''')
        (tmp / f"{module}.rs").write_text(source)
    (tmp / "main.rs").write_text("""
mod bpf;
mod bpf_vm;
mod host_abi {
    pub fn dispatch(_: &mut [u8], _: [u32; 6]) -> u32 { panic!("unexpected helper") }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mut mem = vec![0; 0x20000];
    let pkt = std::fs::read(&args[2]).unwrap();
    mem[0x8000..0x8000+pkt.len()].copy_from_slice(&pkt);
    mem[0x4000..0x4004].copy_from_slice(&0x8000u32.to_le_bytes());
    mem[0x4004..0x4008].copy_from_slice(&(0x8000+pkt.len() as u32).to_le_bytes());
    let code = bpf::decode_insns(&std::fs::read(&args[1]).unwrap()).unwrap();
    let action = bpf_vm::execute(&code, &Default::default(), &Default::default(),
                                 &mut mem, 0x4000).unwrap();
    println!("{}", action);
    std::fs::write(&args[3], &mem[0x8000..0x8000+pkt.len()]).unwrap();
}
""")
    subprocess.run(["rustc", "--edition=2024", "-O", "-A", "dead_code", tmp / "main.rs",
                    "-o", tmp / "interpreter"], check=True)


def run_rv(image, layout, packet):
    import unicorn as uc
    from unicorn import riscv_const as rv

    if layout["maps"] or layout["fixups"] or layout["base"] != 0:
        raise ValueError("expected an independently runnable mapless EXB2 image at base zero")
    cpu = uc.Uc(uc.UC_ARCH_RISCV, uc.UC_MODE_RISCV32)
    cpu.mem_map(0, (len(image) + 4095) // 4096 * 4096)
    cpu.mem_write(0, image)
    cpu.mem_map(CTX, 4096)
    cpu.mem_map(PACKET, 12288)
    cpu.mem_map(STACK - 4096, 4096)
    cpu.mem_write(CTX, struct.pack("<II", PACKET, PACKET + len(packet)))
    cpu.mem_write(PACKET, packet)
    cpu.reg_write(rv.UC_RISCV_REG_A0, CTX)
    cpu.reg_write(rv.UC_RISCV_REG_SP, STACK)
    stop = 0x30000
    cpu.mem_map(stop, 4096)
    cpu.reg_write(rv.UC_RISCV_REG_RA, stop)
    writes = []

    def observe(_, access, address, size, value, data):
        if not PACKET <= address < address + size <= PACKET + len(packet):
            raise ValueError("out of bounds packet write")
        writes.append([address - PACKET, size, value & ((1 << (8 * size)) - 1)])

    cpu.hook_add(uc.UC_HOOK_MEM_WRITE, observe, begin=PACKET, end=PACKET+12288-1)
    cpu.emu_start(layout["entry_offset"], stop, count=1000000)
    if cpu.reg_read(rv.UC_RISCV_REG_PC) != stop:
        raise RuntimeError("program did not return within the step limit")
    return cpu.reg_read(rv.UC_RISCV_REG_A0), bytes(cpu.mem_read(PACKET, len(packet))), writes


def observation(image, action, output, writes):
    status, rounds = struct.unpack_from("<II", output, 36)
    if (action, status, rounds) != (2, 0, 2):
        raise ValueError(f"kernel did not complete successfully: {action}, {status}, {rounds}")
    return dict(image_sha256=digest(image), action=action, status=status, completed=rounds,
                final_packet_sha256=digest(output), packet_writes=writes)


def run(archives, repo, tmp):
    build_interpreter(repo, tmp)
    results = {}
    for name, case in CASES.items():
        images = archives / name / "images"
        packet = request(case)
        (tmp / "input.bin").write_bytes(packet)
        raw = images / "ebpf.bin"
        lines = subprocess.check_output([tmp / "interpreter", raw, tmp / "input.bin",
                                         tmp / "output.bin"], text=True).splitlines()
        writes = [list(map(int, line.split())) for line in lines[:-1]]
        modes = {"ebpf": observation(raw.read_bytes(), int(lines[-1]),
                                     (tmp / "output.bin").read_bytes(), writes)}
        for mode in ("llvm-aot", "jit"):
            image = (images / (mode + ".bin")).read_bytes()
            layout = json.loads((images / (mode + ".json")).read_text())
            modes[mode] = observation(image, *run_rv(image, layout, packet))
        baseline = modes["ebpf"]
        comparisons = {}
        for mode in ("llvm-aot", "jit"):
            native = modes[mode]
            events = zip_longest(baseline["packet_writes"], native["packet_writes"])
            comparisons[mode] = {
                "first_different_packet_write": next((i for i, (a, b) in enumerate(events)
                                                      if a != b), None),
                "same_action": baseline["action"] == native["action"],
                "same_final_packet": baseline["final_packet_sha256"] == native["final_packet_sha256"],
            }
        results[name] = dict(input_sha256=digest(packet), modes=modes, comparisons=comparisons)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    parser.add_argument("repo", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(args.archives, args.repo, Path(directory)), indent=2))
