# eBPF XDP load-time checker

Run `./model/rebuild-checker.sh` from a clean checkout to regenerate
`model/checker.ir`. The script uses the pinned Wolfi image and Sail and
isla-sail 0.20.3-r1. `cargo test --locked --test checker` runs the regenerated
entry points through Isla on ELF instruction sequences.

The checker model describes a single-frame little-endian XDP subset. At
entry, r1 has context provenance and r10 has stack provenance. A supported
32-bit load of `xdp_md.data` or `data_end` produces a typed packet pointer.
A pointer copy preserves its kind, fixed offset and proven byte range.
A constant-pointer ALU update changes the fixed offset. The checker tracks
an unsigned interval for a scalar and initialization of each stack byte.
It gives the fallthrough and taken branches independent abstract states.
Packet state records the range of each live pointer, so a new context load
does not inherit a previous pointer's range. Entry bindings and concrete
packet lengths are runtime inputs and play no role in these transfers.

The reference is Linux v6.12. The fixture table independently derives the
length implications for all eight operand-order and unsigned-comparison
combinations and tests access at the last permitted byte. The strict
comparison at fixed offset zero has a separate fixture for the Linux
exception that declines to grant a range. The reported byte range bounds
each modeled access in the same manner as the reference's fixed-offset
check. The checker tests also cover a fresh pointer after a check, stack
initialization and an unsupported call.
[Verifier initialization](https://github.com/torvalds/linux/blob/v6.12/kernel/bpf/verifier.c#L2291-L2324)
[Packet edge transfer](https://github.com/torvalds/linux/blob/v6.12/kernel/bpf/verifier.c#L14272-L14373)
[Packet range refinement](https://github.com/torvalds/linux/blob/v6.12/kernel/bpf/verifier.c#L13678-L13751)
[Packet access](https://github.com/torvalds/linux/blob/v6.12/kernel/bpf/verifier.c#L5339-L5375)
[XDP context access](https://github.com/torvalds/linux/blob/v6.12/net/core/filter.c#L8483-L8535)

The fragment covers ordinary in-kernel XDP context reads, byte packet
memory, aligned stack memory under a policy requiring initialized bytes,
register moves, selected integer ALU operations and selected jumps. It
leaves helper calls, map references, internal calls, dynamic pointer
adjustment, packet metadata, device-dependent packet alignment, offload
and DEVMAP rules, and loop invariants unresolved. Kernel CFG and ELF/BTF
validation, privilege-dependent policy and state pruning are outside
these transfers. The acceptance and rejection statuses describe this
checker fragment. Runtime observations and equivalence use a separate
model and verdict.
