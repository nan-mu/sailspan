"""Run inside gdb-multiarch, collecting the independent trace before comparison."""

import gdb
import hashlib
import json
import os
import struct

execute = gdb.execute
inferior = gdb.selected_inferior()
name = os.environ["PAIR"]
doc = json.load(open(name + ".json"))
path = doc["paths"][int(os.environ["CASE"])]
inputs = path["inputs"]
image = open(name + ".bin", "rb").read()
ebpf = doc["mode"] == "ebpf"
base = 0x80100000 if ebpf else 0
packet, ctx, top = (doc[k] for k in ("packet_base", "ctx_base", "stack_top"))
length = inputs["packet_length"]
data = bytes(inputs[f"packet_{i}"] for i in range(length))
md = struct.pack("<II", packet, packet + length) + bytes(
    inputs[f"ctx_{i}"] for i in range(8, 16)
)


def reg(n):
    return int(gdb.parse_and_eval("$" + n)) & 0xFFFFFFFF


def read(addr, size):
    return bytes(inferior.read_memory(addr, size)) if size else b""


def stop(symbol):
    return gdb.Breakpoint("*" + symbol, type=gdb.BP_HARDWARE_BREAKPOINT)


table = doc.get("map")
calls = set()


def bind():
    layout = open(name + ".layout.json", "rb").read()
    assert hashlib.sha256(layout).hexdigest() == doc["layout"]
    layout = json.loads(layout)
    if not table:
        assert not layout["maps"]
        return
    binding = doc["binding"]["map"]
    assert table["entries"] == 256 and table["value_bytes"] == 4
    assert binding["values_base"] == 0x6000
    handle = binding["handle"]
    kind = 1 if table["kind"] == "hash" else 2
    header = [handle, kind, packet, length, top, 0, 0, 0]
    values = bytearray()
    for i in range(256):
        header.extend(
            [inputs.get(f"map_present_{i}", 1), inputs.get(f"map_key_{i}", i)]
        )
        values.extend(struct.pack("<Q", inputs[f"map_value_{i}"]))
    for addr, blob in [
        (0x80210000, struct.pack("<520I", *header)),
        (0x6000, bytes(values)),
    ]:
        inferior.write_memory(addr, blob)
        assert read(addr, len(blob)) == blob
    if ebpf:
        # xpost apply_map_addresses: cold image indices become bound handles.
        for pc in range(0, len(image), 8):
            if image[pc] == 0x18 and image[pc + 1] >> 4 == 1:
                assert image[pc + 2 : pc + 16] == bytes(14)
                linked = struct.pack("<BBhIQ", 0x18, image[pc + 1] & 15, 0, handle, 0)
                inferior.write_memory(base + pc, linked)
                assert read(base + pc, 16) == linked
    else:
        assert (
            layout["maps"][0]["offset"] == handle
            and doc["binding"]["lookup_target"] == 0
        )
        calls.update(
            f["offset"] + 4
            for f in layout["fixups"]
            if f["kind"] in ("call-abs", "call-pcrel")
        )
        assert len(calls) == 1


def helper_info(args):
    idx, handle, ptr = args
    assert idx == 1 and handle == doc["binding"]["map"]["handle"]
    return dict(
        id=idx, handle=handle, ptr=ptr, key=int.from_bytes(read(ptr, 4), "little")
    )


def state():
    s = dict(packet=read(packet, length).hex(), ctx=read(ctx, 16).hex())
    if table:
        s["address"] = int.from_bytes(read(0x80210014, 4), "little")
        if s["address"]:
            s["value"] = read(s["address"], 4).hex()
    return s


def run():
    execute("set pagination off")
    execute("target remote 127.0.0.1:1234")
    ready = stop("ready")
    execute("continue")
    assert reg("pc") == int(gdb.parse_and_eval("(unsigned int)&ready"))
    ready.delete()
    assert base + len(image) <= (0x80200000 if ebpf else packet)
    for addr, blob in [(base, image), (packet, data), (ctx, md)]:
        if blob:
            inferior.write_memory(addr, blob)
        assert read(addr, len(blob)) == blob
    sha = hashlib.sha256(read(base, len(image))).hexdigest()
    assert sha == doc["image"]
    bind()
    linked_sha = hashlib.sha256(read(base, len(image))).hexdigest()
    trace = []
    initial = state()
    if ebpf:
        for i, v in enumerate([len(image), length, packet, ctx, top]):
            execute(f"set $a{i} = {v}")
        observe, finished = stop("observe"), stop("finished")
        while len(trace) < 2048:
            execute("continue", to_string=True)
            if finished.hit_count:
                break
            assert reg("pc") == int(gdb.parse_and_eval("(unsigned int)&observe"))
            regs = struct.unpack("<11Q", read(reg("a1"), 88))
            trace.append(dict(pc=reg("a0"), guest_pc=reg("pc"), before=regs, **state()))
            if image[reg("a0")] == 0x85:
                trace[-1]["helper"] = helper_info(
                    [
                        int.from_bytes(image[reg("a0") + 4 : reg("a0") + 8], "little"),
                        regs[1],
                        regs[2],
                    ]
                )
        assert finished.hit_count
        action = reg("a0") | reg("a1") << 32
    else:
        for i in range(1, 32):
            execute(f"set $x{i} = { {1: 0xFFFFFFFF, 2: top, 10: ctx}.get(i, 0) }")
        execute("set $pc = 0")
        for _ in range(2048):
            pc = reg("pc")
            if pc == 0xFFFFFFFE:
                break
            assert pc < len(image)
            before = [reg(f"x{i}") for i in range(32)]
            snapshot = state()
            execute("stepi", to_string=True)
            if pc in calls:
                assert reg("pc") == 0 and reg("ra") == pc + 4
                snapshot["helper"] = helper_info(before[10:13])
                ret = stop(hex(pc + 4))
                execute("set $pc = (unsigned int)&lookup")
                execute("continue", to_string=True)
                assert reg("pc") == pc + 4
                ret.delete()
            trace.append(
                dict(
                    pc=pc,
                    before=before,
                    after=[reg(f"x{i}") for i in range(32)],
                    **snapshot,
                    post=state(),
                )
            )
        assert reg("pc") == 0xFFFFFFFE
        action = reg("a0")
    result = dict(
        image=sha,
        linked=linked_sha,
        guest=hashlib.sha256(open("guest.elf", "rb").read()).hexdigest(),
        initial=initial,
        trace=trace,
        final=state(),
        action=action,
        return_pc=reg("pc"),
    )
    with open(os.environ["RESULT"], "w") as out:
        json.dump(result, out, indent=2)
    execute("detach")


run()
