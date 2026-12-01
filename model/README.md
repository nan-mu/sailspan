# XDP machine model

Run `./model/rebuild-xdp.sh` to regenerate `xdp.ir`. The script uses a local
`isla-sail` if available. Otherwise it uses the pinned Wolfi Sail 0.20.3 and
isla-sail 0.20.3 packages. The same Sail source generates the eBPF and RV32
whole-program entry. The older `ebpf.ir` remains the upstream model used by
local instruction analysis.

`xdp.sail` is a Sailspan implementation of the modeled eBPF and RV32IMC
encodings. It uses the standard Sail prelude. Its XDP context handling
develops the project’s earlier `references/prototype/xdp.sail` experiment.
The runtime state here is separate from the abstract loading state. The
[checker documentation](checker.md) records its Linux comparison and scope.

## Entry and observations

The frontend calls `xdp_step(isa, word, extra)` with one machine instruction.
ISA 0 takes two 64-bit storage slots for eBPF LDDW and one slot for other eBPF
instructions. ISA 1 takes a zero-extended 16-bit compressed instruction or a
zero-extended 32-bit instruction, according to the low two bits of the first
halfword. PC and branch displacements refer to byte addresses in the bound image.

The model exposes the packet, context, stack, map and read-only image data
as separate state objects. Context offsets 0 and 4 read the little-endian
32-bit packet base and base plus actual length. Context offsets 8 through 15
are independent entry bytes and can be written. A write that overlaps either
pointer field yields an unsupported-operation event. Packet and map entry reads
and writes preserve little-endian byte order. The bounded memory semantics assemble bytes even
for an unaligned data address. Device-specific alignment traps remain outside
this model. Address bindings must be
nonoverlapping and within the target address width.

| Kind | Observation | Members |
| --- | --- | --- |
| 0 | No observation | |
| 1 | Finish | 32-bit XDP action zero-extended to value |
| 2 | Packet write | Byte offset, width, value |
| 3 | Context write | Byte offset, width, value |
| 4 | Packet bounds runtime error | Byte offset, width |
| 5 | Unsupported operation | Instruction in value |
| 6 | Helper invocation | Helper ID in value, map ID, logical key |
| 7 | Map lookup result | Map ID, logical key, hit in width |
| 8 | Map entry read | Map ID, logical key, byte offset, width, value |
| 9 | Map entry write | Map ID, logical key, byte offset, width, value |

A lookup emits kind 6 in `xdp_event` and kind 7 in `xdp_event2`, in that order.
The eBPF instruction calls helper 1. The RV32 call targets a bound dispatcher
address with the helper ID, map handle, and key pointer in a0 through a2.
The map's key is a little-endian 32-bit value read from the stack or bound
read-only data. Lookup returns zero on a miss or an address into the selected
entry on a hit. The contract binds one logical map, with up to 256 densely
indexed array entries or four hash entries. Aliases to an entry share the
same value storage.

The step model supports little-endian integer loads and stores, integer
arithmetic and conditional control flow, top-level return, RV32 call and
return via link registers, and a single nested eBPF call with saved r6–r9 and
a separate 512-byte stack frame. The packet has a storage capacity of 4096
bytes. Actual packet length comes from the contract. The model provides 1024
bytes of stack and up to 512 bytes of read-only image data. It models the
bound RV32 return sentinel `0xfffffffe` after JALR clears the low bit.

The model emits per-instruction observations with architectural width and
order. It treats unsupported operations as unresolved proof obligations.
Coverage excludes other helpers, wider contexts, unbound external storage,
and all instructions without an implemented transition, including atomic
operations, division, and RV32 privileged instructions. The model assumes the
invocation owns the packet and map throughout the execution.

## ISA references

- [RFC 9669 BPF instruction encodings and semantics](https://www.rfc-editor.org/rfc/rfc9669.html)
- [RV32I version 2.1](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
- [RISC-V compressed extension version 2.0](https://docs.riscv.org/reference/isa/v20260120/unpriv/c-st-ext.html)
