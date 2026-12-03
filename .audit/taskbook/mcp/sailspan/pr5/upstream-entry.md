# Upstream execution milestone

The PR5 intake pins `mcp/sailspan:pr5` at
`bfe58d39565e133404ac787da95cd67d1feebea5`. The implementation starts from
PR4 head `dbeeb4e1c6f0750b817a47f85747e603e21a5464`.

Both fixed ISA source trees compile with the same shared XDP Sail source.
The independent upstream research reproduced an integer representation
mismatch during RV32 initialization and another at the generic RAM extern.
The probe fixes the former in the generated configuration literals and
replaces the RAM interface with the Sail object backend. The upstream
`read_kind` for ordinary fetch happens to be `Read_plain` in this revision.
The adapter identifies fetch through the separate `InstructionFetch`
constructor and retains the upstream fetch checks. [Rebuild and patches](../../../../../model/upstream/README.md)

The normal verifier established equivalence between eBPF returning 37 and
the RV32 fixture executing a compressed load immediate, a 32-bit
multiply at byte offset 2, a taken branch, a compressed addition, and a
compressed return. A paired store at packet offset zero preserved the
same ordered observation and return value under distinct physical
bindings. On an empty packet, both sides reported the same bounds
failure. A changed byte value gave difference index 0, with both sides
still returning action 2. Placing code in the probe profile's
non-executable region produced an open obligation.

The published inputs were independently regenerated from 13 compressed
archives with 143 indexed files. This recovered 39 original-domain
manifests and 24 short controls. With the new model on both sides, four
network ELF/interpreter pairs (just_drop, case_mark, case_swap, just_tx)
and the eight empty-packet EXB2 ELF/interpreter controls passed. Under
diagnostic native bindings, the just_drop AOT pair and noop AOT short
control passed. The corresponding JIT probes timed out with a 150-second
limit. These native probes cover the diagnostic bindings. Release matrix acceptance remains open. Uninitialized upstream timer, interrupt
and retirement counter state creates independent paths in the probe.
The fork trace identified mtime, mtimecmp, mip, mie and minstretcfg.

Reproduce the synthetic cases with `cargo test --locked --test upstream_xdp`.
Release inputs use the `prepare_matrix` path in
[`scripts/release_matrix.py`](../../../../../scripts/release_matrix.py).

## Follow-up controls

The independent reviews of `54a183a` found that reaching the return
sentinel by ordinary fallthrough could yield a successful path. A
one-instruction boundary fixture reproduced the false `equivalent`
verdict. After the fix, fallthrough and a conditional jump to the
sentinel both leave open obligations. A compressed return through
the saved ABI link still verifies. The marker comes from the successful
upstream JALR rule, including its compressed delegation.

The independent standards review also identified the inherited helper
fallback to full stack backing and duplicated cut-register lists. The
new helper checks the current frame, the initializer executes a callable
and architecture-specific entry, and the proof checker uses one list for
the registers it generalizes. The paired nested eBPF fixtures distinguish
a key in the active callee frame from one in the caller's frame.

The native helper fixture enters the bound dispatcher through an actual
JALR. It captures fifth argument 42 and the active 16-byte frame. The
nested variant overwrites the key after the call to exercise historical
snapshots. Reading a caller-saved register before an actual instruction
restores it leaves an obligation.

The scratch ADD64 mutation changed the actual upstream addition to
return its original destination. After rebuilding Jib and refreshing
the scratch verifier's model pin, the counter fixture failed strict rank
decrease at linked PC `0x80` on both sides with a satisfiable query.
