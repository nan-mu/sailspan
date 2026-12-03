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
limit. These native probes cover the diagnostic bindings. Release matrix acceptance remains open. Earlier probes forked on the
uninitialized upstream timer, interrupt and retirement counter state.
The diagnostic initializer now supplies those registers.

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

## Historical firmware investigation

The v0.1.3 release contains 13 workload archives. The matrix runner
reconstructs all 63 manifests from those archives. The PR4 flag reproduced
all 63 historical manifests byte-for-byte. The default selects the model by
ISA and preserves the original contract and bindings. For noop it selects
the upstream ranked candidate. The acceptance checker compares both model
identities with the trusted local files and rejects a substituted model or
an incomplete identity. The default runner stops when `rv32-xdp.ir` is
absent. [v0.1.3 release](https://github.com/nan-mu/libbpf-mcu/releases/tag/v0.1.3)

The compiler release commit `917cceb77ec0016820a0b0092916873111004022` pins
`xpost@9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56` for its host tooling
dependencies. The xpost checkout has local ESP32-C3 firmware ELF files for
`exec_bench`, `just_xdp`, `case_xdp` and `firewall`. The exec_bench
ELF has an RV32IMC entry, 16-byte stack alignment, RAM and flash sections,
and a dispatcher trampoline at `0x40380000`. Its SHA-256 is
`2c56c1c24649ed5cb19842280cda95516fedbefe1362b01b4059c6d725999d99`.
The local binaries predate the pinned compiler release. The release has no
firmware ELF or record binding those binaries to the tested boot state,
PMP settings, and chip revision. They provide ABI and layout candidates for
further analysis.

An offline build of the pinned xpost tree also produced a candidate
`examples/exec_bench` ELF using `cargo +nightly build --release --locked`.
The installed compiler was `1.102.0-nightly` at `8eb778d04094d3af4b26580cab327e0413eb1e02`.
The ELF SHA-256 is
`27ca42cf3e9e9f2f63b46a28ebeb93a0863b3a2f0709fd8ff51bd62b0a84dd9c`.
It confirms the dispatcher address and the 16-byte stack alignment and
has a different hot-load layout from the earlier local binaries. These
are development-build results. The deployment's chip and boot state
remain unbound.

## Upstream caller-saved state

The incremental independent spec review reproduced the missing eBPF
helper clobber check. At the prior model, paired raw machine programs
reading R3 after a map lookup produced `equivalent`. The new model tracks
actual upstream register reads and writes. The same CLI fixture now
returns `undecided`. Inserting a new definition of R3 before the read
restores `equivalent`. The helper retains the call-time five-slot snapshot.

The RV32 probe now threads the architectural register file between
instructions. Its existing upstream write callback keeps the public
register mirror current and the helper result updates the mirror at
the host boundary. The ten-step release noop JIT probe ended at the
same PC with the same obligations before and after this change. The
checked-out model build remains a diagnostic profile.

## Chip-independent release configuration

The maintainer clarified that the RV32 target is the abstract RV32IMC
machine. A board boot image is outside this configuration. The release
preparation uses slot base zero and dispatcher symbol value zero. The
portable relocation identifies both instructions, so a transfer to slot
offset zero retains its ordinary instruction semantics. The independent
review reproduced a false equivalence when code skipped the upper
instruction and reached the lower JALR with a numeric target already
equal to zero. The adapter now requires retirement of the upper
instruction into the matching lower instruction. A lower instruction
without that provenance leaves an obligation.

Packet bounds and map descriptors are explicit in each contract. The
synthetic pair configurations include 0 bytes, 1–64 bytes, the full
8,258-byte capacity, a four-entry array and an eight-entry hash map.
The release input contracts still come from the pinned workload assets.
[Build and profile](../../../../../model/upstream/README.md)

The new configuration suite checks real base-zero machine bytes. A
store of 55 versus a store of 56 gives identical bounds failures on
empty packets and a reproducible first write difference on lengths
1–64. Both models accept the same store under the full 8,258-byte
configuration. Both lookup layout types agree on the ordered events
under the array contract. The hash contract also agrees with the
eBPF ELF. A jump to the first slot executes native code even when
that image also contains a bound helper relocation. The separately
checked synthetic witness passes replay and certificate checking.
[Configuration evidence](neutral-configs.json)

## Verification progress at e0f1e42

The committed source archive rebuilt the eBPF, RV32IMC and load-time
checker IRs byte-for-byte. The normal regression suite passed 103 Rust
tests. The release acceptance suite passed 23 Python tests, including
replacement of a model during copy. Formatting and Clippy passed.

The [release matrix progress](upstream-matrix-progress.json) records the
exact program, model and report bindings for this run. The 13 original
ELF/interpreter pairs, three original native comparisons, eight
interpreter short controls and eight AOT short controls were equivalent
with their queries rechecked in independent Z3 processes. The eBPF
bindings and all original contracts were preserved in the regenerated
63 manifests.

The eight full EXB2 JIT rows now establish source termination under
their original contracts. Each has 140 independently re-solved shared
access checks. Native local refinement and whole-program composition
remain open. The bounded noop short probe reached native byte PC 128
with a 32-step budget after 100 seconds. Coverage and equivalence for
that short control remain open.

All 63 manifests were attempted at this code revision. The remaining
15 original rows and eight short controls reached the 180-second run
limit. The separate noop AOT repeat with every binding from the original
concrete benchmark witness reached 420 seconds. The matrix decision
remains open for those rows and the eight JIT refinement rows.
