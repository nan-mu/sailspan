# Upstream eBPF XDP model

`../rebuild-ebpf-xdp.sh` archives the `model` tree at sail-ebpf commit
`767a79b954aeec91464303220a65f92008cbdb8f`. It compiles the archived
project using Sail and isla-sail 0.20.3-r1. An optional path to a Git
checkout supplies the same tree offline. The runtime uses isla-lib
`e9b5d945394277656593a0d429466d7fa0a2b4b3`.

The [project patch](ebpf-project.patch) adds the shared XDP environment
and eBPF adapter as project modules. The build replaces the upstream
[memory interface](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_interface.sail)
with the XDP memory backend. The backend receives the address, access
kind, width, and value from the upstream instructions. Plain reads
and writes use the shared XDP objects. Atomic and probe accesses are
unresolved. The upstream instruction decoder, register operations,
control transfers, and execution rules compile from the archived files.
The patch observes reads and writes at the existing register accessors.
An instruction that consumes an unproved caller-saved value after a
helper call leaves an obligation. Lookup requires the first two
argument registers and records all five physical slots.

The Node executor supplies the two slots of an LDDW together, and
`decode_ldimm64` applies upstream decoding to those words. The actual
slot PC stays in the upstream register during execution. The adapter
converts between that PC and the byte addresses used by Nodes. Static
helper requests carry the five upstream GPRs and the current R10 frame
to shared Sail. The helper reads a stack key from the current captured
frame. Pointers into an unmodeled caller frame leave an obligation.
Internal calls use the upstream continuation. The
current XDP backing allows the initial frame and one callee frame.

Two clean build probes produced byte-identical Jib after alpha-renaming
compiler-generated formal parameters in their own function scopes.
The normalizer reserves a fresh name prefix and leaves quoted literals,
source locations, and all operations intact.

```sh
./model/rebuild-ebpf-xdp.sh
cargo test --locked --test upstream_xdp
```

The public `verify` tests cover an internal stack round trip,
conditional packet writes and their order, logical packet identity
at different bindings, LDDW and the first map helper call, and
rejection of a mismatched ISA. This is the eBPF entry milestone. The
PR4 model and reports remain the baseline while RV32 and the new
whole-program induction obligations are being prepared.

# Upstream RV32IMC XDP model

`../rebuild-rv32-xdp.sh` verifies the source archive for
`riscv/sail-riscv@61a273bd1b25a4ffd70fa6ada5918ded0b101127`. It runs the same
Wolfi compiler packages as the eBPF build against the patched file project.
The output calls the original `try_step`, including fetch, compressed and
base decode, instruction execution, address translation, PMP and PMA, trap
dispatch, and PC retirement. The RAM backend identifies fetch by the
upstream `InstructionFetch` access type. Fetch uses bytes from the loaded
instruction window. Ordinary data accesses use the shared Sail environment.

The [platform patch](rv32-platform.patch) supplies the RAM backend and
records unsupported traps. It binds experimental extensions off, keeps
the upstream empty performance callback, and uses an empty reservation
platform because this model has no LR/SC extension. The
[profile generator](rv32-xdp-profile.py) defines an abstract RV32IMC
XDP machine with RAM covering the RV32 address space and device MMIO
disabled. The configured PMA supplies the unaligned access policy.
Sail still applies its normal translation, PMP, PMA and trap rules.
The earlier [probe profile](rv32-probe.json) also supports the
standalone protection and memory controls.

The PMA normalizer corrects an exporter mismatch at the generated
`pma_regions` initializer. With the pinned compiler, its MAG exponents
are literal integers widened to Jib `%i` before assignment to `%i64`
fields. The normalizer requires the field declarations and a literal in
range 0–12 used only once in its corresponding initializer. It preserves
each numeric value and all PMA definitions and checks.

The RAM backend records byte coverage for each upstream physical data
request. Every successful fragment must lie within the request and cover
fresh bytes. It commits a single Sail write upon upstream completion
when the assembled bytes equal the supplied architectural value. Reads
use one XDP snapshot and pass the requested bytes to the upstream
fragments. Missing bytes, partial completion, unsupported RAM
operations, and traps leave open obligations. The diagnostic platform
starts with no pending timer deadline or enabled interrupts and resets
the retirement counter and filter. The executor seeds the upstream
register file during initialization and carries it across each instruction.
A bound dispatcher may receive a real upstream link edge carrying the
five ILP32 arguments and current caller frame. The adapter tracks reads of
caller-saved registers until the actual instructions overwrite them.
Lookup is modeled in shared Sail. The host return sentinel requires an
upstream JALR through the ABI return register. The chip-independent
release manifests place the native slot and the helper symbol at
offset zero in separate address spaces. A validated dispatcher
relocation identifies the call instruction. Sail then requires that
instruction to retire with a link edge to zero. An ordinary jump to
slot offset zero follows the native code at that offset.

```sh
./model/rebuild-rv32-xdp.sh
./model/rebuild-rv32-xdp-probe.sh
cargo test --locked --test upstream_xdp
```

Packet length bounds, fixed bytes, and map shapes and initial-value constraints
live in the pair manifest. The upstream XDP configuration controls exercise
an empty packet, a variable length range, a full-sized EXB2 packet, an array
map and a hash map. [Example manifests](../../tests/fixtures/upstream_xdp/configs)
