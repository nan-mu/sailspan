"""Compare GDB states and decoded transfers with one Stage 1 case."""

from pathlib import Path
import hashlib
import json
import struct
import sys


def signed(x, bits):
    return x - (1 << bits) if x >> (bits - 1) else x


def transfer(code, pc, regs, ebpf):
    if ebpf:
        op, pair, off, imm = struct.unpack_from("<BBhi", code, pc)
        if op & 0xE0 != 0x60 or op & 7 not in (1, 2, 3):
            return
        dst, src = pair & 15, pair >> 4
        store = op & 7 != 1
        base = dst if store else src
        return (
            store,
            regs[base] + off,
            (4, 2, 1, 8)[(op >> 3) & 3],
            src if store else dst,
            imm if op & 7 == 2 else None,
        )
    word = int.from_bytes(code[pc : pc + 4], "little")
    if word & 3 != 3:
        op = (word >> 13) & 7
        if word & 3 or op not in (2, 6):
            return
        off = ((word >> 10) & 7) * 8 + ((word >> 6) & 1) * 4 + ((word >> 5) & 1) * 64
        return (
            op == 6,
            regs[8 + ((word >> 7) & 7)] + off,
            4,
            8 + ((word >> 2) & 7),
            None,
        )
    if word & 127 not in (3, 35):
        return
    store = bool(word & 32)
    off = ((word >> 25) << 5 | ((word >> 7) & 31)) if store else word >> 20
    addr = (regs[(word >> 15) & 31] + signed(off, 12)) & 0xFFFFFFFF
    return (
        store,
        addr,
        1 << ((word >> 12) & 3),
        (word >> (20 if store else 7)) & 31,
        None,
    )


def check(prefix, number):
    doc = json.loads(prefix.with_suffix(".json").read_text())
    expected = doc["paths"][number]
    base = f"{prefix}-{number}"
    actual = json.loads(Path(base + ".actual.json").read_text())
    code = prefix.with_suffix(".bin").read_bytes()
    trace = actual["trace"]
    ebpf = doc["mode"] == "ebpf"
    events = []
    for i, row in enumerate(trace):
        pc = row["pc"]
        post = row.get("post") or (
            trace[i + 1] if i + 1 < len(trace) else actual["final"]
        )
        if "helper" in row:
            h = row["helper"]
            map_id = doc["map"]["id"]
            key = h["key"]
            returned = post["before"][0] if ebpf else row["after"][10]
            assert post["address"] == returned
            events.append(
                dict(
                    site=dict(pc=pc, ordinal=0, kind="helper_call"),
                    fields=dict(helper_id=h["id"]),
                    step=i,
                    timing="before",
                )
            )
            offset = h["ptr"] - doc["packet_base"]
            if 0 <= offset < len(row["packet"]) // 2:
                events.append(
                    dict(
                        site=dict(pc=pc, ordinal=1, kind="packet_read"),
                        fields=dict(offset=offset, width=4, value=key),
                        step=i,
                        timing="before",
                    )
                )
            events.append(
                dict(
                    site=dict(pc=pc, ordinal=2, kind="map_lookup"),
                    fields=dict(map_id=map_id, key=key, hit=int(returned != 0)),
                    step=i,
                    timing="after",
                )
            )
            if returned:
                slot = (returned - doc["binding"]["map"]["values_base"]) // 8
                assert (
                    0 <= slot < 256
                    and expected["inputs"].get(f"map_key_{slot}", slot) == key
                )
                assert expected["inputs"].get(f"map_present_{slot}", 1) == 1
                assert expected["inputs"][f"map_value_{slot}"] == int.from_bytes(
                    bytes.fromhex(post["value"]), "little"
                )
                lookup_key = key
        op = transfer(code, pc, row["before"], ebpf)
        if op:
            store, addr, width, r, imm = op
            if row.get("address") and 0 <= addr - row["address"] < 4:
                offset = addr - row["address"]
                data = bytes.fromhex((post if store else row)["value"])[
                    offset : offset + width
                ]
                value = int.from_bytes(data, "little")
                regs = (
                    row["before"]
                    if store
                    else (post["before"] if ebpf else row["after"])
                )
                assert len(data) == width and value == regs[r] & (
                    (1 << (width * 8)) - 1
                )
                events.append(
                    dict(
                        site=dict(
                            pc=pc, ordinal=0, kind="map_write" if store else "map_read"
                        ),
                        fields=dict(
                            offset=offset,
                            width=width,
                            value=value,
                            key=lookup_key,
                            map_id=map_id,
                        ),
                        step=i,
                        timing="after" if store else "before",
                        address=addr,
                    )
                )
            for role, key in [("context", "ctx"), ("packet", "packet")]:
                offset = addr - doc[key + "_base"]
                if not 0 <= offset < len(row[key]) // 2:
                    continue
                data = bytes.fromhex((post if store else row)[key])[
                    offset : offset + width
                ]
                value = int.from_bytes(data, "little")
                regs = (
                    row["before"]
                    if store
                    else (post["before"] if ebpf else row["after"])
                )
                operand = regs[r] if imm is None else imm
                assert len(data) == width and value == operand & (
                    (1 << (8 * width)) - 1
                )
                events.append(
                    dict(
                        site=dict(
                            pc=pc,
                            ordinal=0,
                            kind=role + ("_write" if store else "_read"),
                        ),
                        fields=dict(offset=offset, width=width, value=value),
                        step=i,
                        timing="after" if store else "before",
                        address=addr,
                    )
                )
    events.append(
        dict(
            site=dict(pc=trace[-1]["pc"], ordinal=0, kind="finish"),
            fields=dict(action=actual["action"]),
            step=len(trace) - 1,
            timing="after",
        )
    )
    pcs = [item[0] for seg in expected["segments"] for item in seg]
    inputs = expected["inputs"]
    packet = bytearray(inputs[f"packet_{i}"] for i in range(inputs["packet_length"]))
    ctx = bytearray(
        struct.pack("<II", doc["packet_base"], doc["packet_base"] + len(packet))
    )
    ctx.extend(inputs[f"ctx_{i}"] for i in range(8, 16))
    start = dict(packet=packet.hex(), ctx=ctx.hex())
    regs = [0] * (11 if ebpf else 32)
    if ebpf:
        regs[1], regs[10] = doc["ctx_base"], doc["stack_top"]
    else:
        regs[1], regs[2], regs[10] = 0xFFFFFFFF, doc["stack_top"], doc["ctx_base"]
    for e in expected["events"]:
        if e["site"]["kind"] in ("packet_write", "context_write"):
            dest = packet if e["site"]["kind"] == "packet_write" else ctx
            f = e["fields"]
            off, width = f["offset"], f["width"]
            dest[off : off + width] = f["value"].to_bytes(width, "little")
    final = dict(packet=packet.hex(), ctx=ctx.hex())
    checks = dict(
        image=actual["image"] == doc["image"] == hashlib.sha256(code).hexdigest(),
        registers=trace[0]["before"] == regs,
        initial=all(actual["initial"][k] == v for k, v in start.items()),
        final=all(actual["final"][k] == v for k, v in final.items()),
        returned=actual["return_pc"] == 0xFFFFFFFE
        if not ebpf
        else actual["action"] == trace[-1]["before"][0],
        path=pcs == [row["pc"] for row in trace],
        events=expected["events"]
        == [dict(site=e["site"], fields=e["fields"]) for e in events],
    )
    report = dict(
        checks=checks,
        initial_registers=regs,
        initial=start,
        final=final,
        expected=expected["events"],
        actual=events,
        expected_pc=pcs,
        actual_pc=[row["pc"] for row in trace],
        image=doc["image"],
        seed=doc["seed"],
    )
    Path(base + ".check.json").write_text(json.dumps(report, indent=2))
    print(prefix, number, checks, len(events))
    if not all(checks.values()):
        raise SystemExit(1)


if __name__ == "__main__":
    check(Path(sys.argv[1]), int(sys.argv[2]))
