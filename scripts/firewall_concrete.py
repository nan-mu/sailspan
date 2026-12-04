"""Run firewall controls on all three v0.1.3 images. Arguments match exb2_concrete.py."""
import argparse
import json
import struct
import subprocess
import tempfile
from pathlib import Path

import unicorn as uc
from unicorn import riscv_const as rv
from exb2_concrete import CTX, ORACLE_REV, PACKET, STACK, digest

STORE = 0x10000
HELPER = 0x30000
STOP = 0x31000
BASE_KEY = 0x10203000
ENTRIES = 256
STRIDE = 12  # upstream host_abi::hash_stride for a four-byte key and value

# Both execution engines dispatch through the pinned upstream hash map code.
DRIVER = """
mod bpf;
mod bpf_vm;
mod upstream;
mod host_abi {
    pub fn dispatch(mem: &mut [u8], args: [u32; 6]) -> u32 {
        let key_at = args[2] as usize;
        let key = u32::from_le_bytes(mem[key_at..key_at+4].try_into().unwrap());
        let value = crate::upstream::dispatch(mem, args);
        println!("lookup {} {} {} {}", args[0], args[1], key, value);
        value
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mut mem = std::fs::read(&args[2]).unwrap();
    if args[1] == "lookup" {
        let regs: Vec<u32> = args[3..].iter().map(|n| n.parse().unwrap()).collect();
        host_abi::dispatch(&mut mem, regs.try_into().unwrap());
    } else {
        let code = bpf::decode_insns(&std::fs::read(&args[3]).unwrap()).unwrap();
        let mut symbols = std::collections::HashMap::new();
        for (pc, insn) in code.iter().enumerate() {
            if insn.code == 0x18 && insn.src == 1 {
                assert_eq!(insn.imm, 0); // release map index zero is blacklist
                symbols.insert(pc as u64 * 8, "blacklist".to_owned());
            }
        }
        let maps = [("blacklist".to_owned(), args[4].parse().unwrap())].into();
        let action = bpf_vm::execute(&code, &symbols, &maps, &mut mem, 0x4000).unwrap();
        println!("action {action}");
        std::fs::write(&args[2], mem).unwrap();
    }
}
"""


def build(repo, tmp):
    for module in ("bpf", "bpf_vm", "host_abi"):
        src = subprocess.check_output(["git", "-C", repo, "show",
                                      f"{ORACLE_REV}:jit/src/{module}.rs"])
        name = "upstream" if module == "host_abi" else module
        (tmp / (name + ".rs")).write_bytes(src)
    (tmp / "main.rs").write_text(DRIVER)
    subprocess.run(["rustc", "--edition=2024", "-O", "-A", "dead_code", tmp / "main.rs",
                    "-o", tmp / "driver"], check=True)


def packet_for(key):
    packet = bytearray(34)
    packet[12:14] = b"\x08\x00"  # Ethernet IPv4
    packet[14] = 0x45
    struct.pack_into("<I", packet, 26, key)
    return bytes(packet)


def initial_memory(packet, handle):
    mem = bytearray(STACK)
    struct.pack_into("<II", mem, CTX, PACKET, PACKET + len(packet))
    mem[PACKET:PACKET+len(packet)] = packet
    # Pinned upstream host ABI stores a descriptor at the logical map address.
    struct.pack_into("<4s5I", mem, handle, b"MAP1", 2, 4, 4, ENTRIES, STORE)
    for slot in range(ENTRIES):
        struct.pack_into("<III", mem, STORE + STRIDE * slot, 1, BASE_KEY + slot, slot)
    return mem


def lookup_rows(output):
    return [list(map(int, line.split()[1:])) for line in output.splitlines()
            if line.startswith("lookup ")]


def run_rv(driver, memfile, image, layout):
    # Bind the portable image at its published base zero. Canonical map
    # immediates already refer to blacklist. Only the external call moves.
    image = bytearray(image)
    call, = [f for f in layout["fixups"] if f["target"] == "helper_dispatcher"]
    off = call["offset"]
    relative = call["kind"] == "call-pcrel"
    if not relative and call["kind"] != "call-abs":
        raise ValueError("unsupported call fixup")
    upper, lower = struct.unpack_from("<II", image, off)
    if (upper & 4095, lower & 0xfffff) != ((0x97, 0x80e7) if relative else (0x337, 0x300e7)):
        raise ValueError("unexpected call encoding")
    imm = HELPER - off if relative else HELPER
    struct.pack_into("<II", image, off, (upper & 4095) | ((imm + 2048) & ~4095),
                     (lower & 0xfffff) | ((imm & 4095) << 20))
    mem = bytearray(memfile.read_bytes())
    # The external host descriptor replaces the zero-filled map placeholder.
    handle = layout["maps"][0]["offset"]
    mem[:handle] = image[:handle]
    cpu = uc.Uc(uc.UC_ARCH_RISCV, uc.UC_MODE_RISCV32)
    cpu.mem_map(0, STACK)
    cpu.mem_write(0, bytes(mem))
    cpu.mem_map(HELPER, 8192)
    cpu.mem_write(HELPER, struct.pack("<I", 0x00008067))  # ret from external helper
    cpu.reg_write(rv.UC_RISCV_REG_A0, CTX)
    cpu.reg_write(rv.UC_RISCV_REG_SP, STACK)
    cpu.reg_write(rv.UC_RISCV_REG_RA, STOP)
    calls = []

    def dispatch(_, address, size, data):
        args = [cpu.reg_read(r) for r in range(rv.UC_RISCV_REG_A0, rv.UC_RISCV_REG_A5 + 1)]
        memfile.write_bytes(cpu.mem_read(0, STACK))
        response = subprocess.check_output([driver, "lookup", memfile, *map(str, args)], text=True)
        row, = lookup_rows(response)
        calls.append(row)
        cpu.reg_write(rv.UC_RISCV_REG_A0, row[3])


    cpu.hook_add(uc.UC_HOOK_CODE, dispatch, begin=HELPER, end=HELPER)
    cpu.emu_start(layout["entry_offset"], STOP, count=10000)
    if cpu.reg_read(rv.UC_RISCV_REG_PC) != STOP:
        raise RuntimeError("firewall did not return")
    return cpu.reg_read(rv.UC_RISCV_REG_A0), cpu.mem_read(0, STACK), calls


def run(archives, repo, tmp):
    build(repo, tmp)
    results = {}
    for mode in ("ebpf", "jit", "llvm-aot"):
        path = archives / "firewall" / "images" / (mode + ".bin")
        meta = path.with_suffix(".json")
        layout = json.loads(meta.read_text())
        spec, = layout["maps"]
        if (spec["name"], spec["map_type"], spec["len"], spec["key_layout"],
                spec["value_layout"], layout["base"]) != ("blacklist", 1, 256, [32], [32], 0):
            raise ValueError("unexpected firewall map ABI")
        handle = spec["offset"]
        observed = {}
        for case, key, hit in [("full-map-miss", BASE_KEY + ENTRIES, False),
                               ("last-slot-hit", BASE_KEY + ENTRIES - 1, True)]:
            packet = packet_for(key)
            mem = initial_memory(packet, handle)
            memfile = tmp / "mem"
            memfile.write_bytes(mem)
            if mode == "ebpf":
                output = subprocess.check_output([tmp / "driver", "execute", memfile, path,
                                                  str(handle)], text=True)
                calls = lookup_rows(output)
                action = int(output.splitlines()[-1].split()[1])
                after = memfile.read_bytes()
            else:
                action, after, calls = run_rv(tmp / "driver", memfile, path.read_bytes(), layout)
            value_ptr = STORE + STRIDE * (ENTRIES - 1) + 8
            # firewall.c increments the matching value and drops on a hit.
            if hit:
                struct.pack_into("<I", mem, value_ptr, ENTRIES)
            extent = slice(STORE, STORE + STRIDE * ENTRIES)
            if (action != (1 if hit else 2) or calls != [[1, handle, key, value_ptr if hit else 0]]
                    or after[extent] != mem[extent] or after[PACKET:PACKET+len(packet)] != packet):
                raise ValueError(f"{mode}/{case} mismatch: action={action}, calls={calls}")
            observed[case] = dict(action=action, helper_calls=len(calls), lookup_key=key,
                                  hit=hit, last_slot_value=struct.unpack_from("<I", after, value_ptr)[0],
                                  packet_sha256=digest(packet), final_map_sha256=digest(after[extent]))
        results[mode] = dict(image_sha256=digest(path.read_bytes()), layout_sha256=digest(meta.read_bytes()),
                             map_handle=handle, cases=observed)
    return dict(upstream_revision=ORACLE_REV, unicorn_version=uc.__version__, entries=ENTRIES,
                modes=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    parser.add_argument("repo", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(args.archives, args.repo, Path(directory)), indent=2))
