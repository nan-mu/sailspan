# Historical PR4 XDP machine model

See the [upstream eBPF and RV32IMC XDP models](upstream/README.md) for the
chip-independent release comparison. The rest of this document describes
the historical `xdp.ir` baseline.

Run `./model/rebuild-xdp.sh` to regenerate `xdp.ir`. The script uses the pinned Wolfi Sail 0.20.3 and
isla-sail 0.20.3 packages in a network-isolated compilation container. The same Sail source generates the eBPF and RV32
whole-program entry. The older `ebpf.ir` remains the upstream model used by
local instruction analysis.

The rebuild uses Python 3 to stabilize unused formal parameters on the compiler-generated observation and helper record constructors. The normalizer preserves the function bodies and leaves parameters used in a body untouched. The termination checker binds its cut abstraction to the reviewed IR.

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
| 4 | Packet bounds runtime error | Attempted byte offset and width, for diagnostics |
| 5 | Unsupported operation | Instruction in value |
| 6 | Helper invocation | Helper ID in value and the logical arguments emitted by the helper |
| 7 | Map lookup result | Map ID, logical key, hit in width |
| 8 | Map entry read | Map ID, logical key, byte offset, width, value |
| 9 | Map entry write | Map ID, logical key, byte offset, width, value |

The comparison uses the type of a terminal error and all observations leading
up to it. A lookup emits kind 6 in `xdp_event` and kind 7 in `xdp_event2`,
in that order. Both event registers belong to the model interface.
The common helper call site captures the ID, five physical argument slots,
and a snapshot of the current caller frame. eBPF uses R1–R5 and the 512 bytes
below the current R10, including the leaf frame after a local call. The
bound RV32 ILP32 dispatcher receives the ID in a0 and the five live slots in
a1–a5. For a portable JIT image, the model checks the 592-byte frame and uses
its 512-byte logical data-stack window below s5. For AOT and raw ILP32 code,
the frame extends from current SP to its entry SP. The model tracks one
nested native call for this purpose and leaves deeper or unknown frames
unresolved. The backing stack follows the invocation's zero-initialization
rule. Reports can include the physical call sites under `helper_call_sites`.

Helper 1 interprets its first two slots as the bound map handle and the
key pointer. The public observation includes the logical map ID and key
from the Sail lookup event. The snapshot's physical pointer values and
unused argument slots are available for diagnosis. The map's key is a
little-endian 32-bit value read from the stack, bound
read-only data, or four in-bounds packet bytes. The upstream RV32 model
also accepts a physical key address when the most recent lookup hit and
all four bytes lie inside that entry's value. Sail reads the current bytes
and saves the source entry's keyed read in `xdp_helper_map_read`. The trace
places this `map_read` between the invocation and result. Both carry the
newly read key, including on a miss.

Lookup returns zero on a miss or an address into the selected entry on a
hit. The contract binds one logical map, with up to 256 densely
indexed array or hash entries. Present hash keys are unique. The lookup scans
all active slots and records the matching slot and key. An access through the
latest result can reuse that key because membership and keys remain fixed
throughout an invocation; values remain mutable in the shared slot storage. Aliases to an entry share the
same value storage.

The step model supports little-endian integer loads and stores, integer
arithmetic and conditional control flow, top-level return, RV32 call and
return via link registers, and a single nested eBPF call with saved r6–r9 and
a separate 512-byte stack frame. The packet backing vector holds 8258 bytes.
Bindings reserve the greater of 4096 bytes and the contract's maximum packet
length. The executor validates the reserved extent against the other bound
objects and sets the Sail extent to the same value. Actual packet length is
a shared logical input. The model provides 1024
bytes of stack and up to 512 bytes of read-only image data. It models the
bound RV32 return sentinel `0xfffffffe` after JALR clears the low bit.
Unsigned eBPF MOD and RV32 REMU preserve the dividend on a zero divisor.
Unsigned eBPF DIV returns zero and RV32 DIVU returns all ones on a zero divisor.
The eBPF ALU form also clears the upper 32 bits.
[BPF ISA](https://docs.kernel.org/bpf/standardization/instruction-set.html)
[RISC-V M extension](https://docs.riscv.org/reference/isa/v20240411/unpriv/m-st-ext.html)

The model emits per-instruction observations with architectural width and
order. It treats unsupported operations as unresolved proof obligations.
Coverage excludes other helpers, wider contexts, unbound external storage,
and all instructions without an implemented transition, including atomic
operations, signed division, and RV32 privileged instructions. The model assumes the
invocation owns the packet and map throughout the execution.

## ISA references

- [RFC 9669 BPF instruction encodings and semantics](https://www.rfc-editor.org/rfc/rfc9669.html)
- [RV32I version 2.1](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
- [RISC-V compressed extension version 2.0](https://docs.riscv.org/reference/isa/v20260120/unpriv/c-st-ext.html)

## Local relations and control flow

Whole-program execution uses the ELF partition's eBPF nodes and control-flow
boundaries. A node evaluator extends an incoming Isla frame and SMT checkpoint
through its straight-line body. Its local result gives a state at the outgoing
edge, a terminal observation, or a remaining proof obligation, together with
the observations emitted in that node. Boundary evaluation uses the same
Sail step ABI and returns the actual model-selected continuation and state. A
boundary therefore receives the node's register, memory and object updates.
RV32 conservatively uses a singleton transfer at each legal fetch address.

The evaluators specialize each local relation against its incoming state so
that object bindings, call frames and earlier branch constraints remain
available to Sail. Each successor SMT checkpoint extends its predecessor
prefix. Sibling checkpoints keep their private symbols scoped to separate
relations, and the verifier renames those symbols when combining their
queries. Composition follows the returned model PC, preserves the ordered
observations, and reports a reachable unknown PC or exhausted budget as an
obligation. The report counts node and boundary evaluations, their returned
relations, and the machine steps evaluated.

## JIT instruction-boundary checks

A `sailspan verify PAIR.json` manifest can provide `jit_boundaries` as a path
relative to the manifest. That file contains one RV32 image byte offset per
logical eBPF instruction in loaded PC order, followed by the epilogue offset.
This enables local translation validation for the mapless libbpf-mcu JIT
ABI with the built-in XDP model. The verifier follows the published native
instructions from each supplied boundary and checks its modeled registers and ordered
memory effects against one eBPF step in Sail/Isla. The offsets locate fragments
and may be generated by an untrusted tool.

The separate `jit_steps.validation` field records each checked rule and its
memory premises. The proof is independent of how many times a related
boundary is visited. A full-domain comparison additionally needs the entry
binding, memory premises and termination established on reachable states.
