# EXB2 JIT instruction-boundary refinement

Intake `b7d0b542` asks for full-domain release verdicts. The local checks in
this record establish conditional forward simulation for published instructions.
The current model validates all 3,331 local rules and all eight prologues.
The layout checks accept the original packet capacities through 8,258
bytes. All eight full-domain JIT verdicts remain `undecided`.

## What the checker establishes

At a related boundary, eBPF r0–r5 and r10 are represented by pairs of RV32
registers. The halves of r6–r9 are held in eight private, aligned spill slots.
The relation also fixes the RV32 stack and frame pointers and the callee-save
slots. Other RV32 registers enter each rule with arbitrary 32-bit values.
A rule checks both Sail successors with the same symbolic eBPF registers,
including the destination of each taken or untaken branch. At EXIT it checks
the action, stack pointer, return-address sentinel and original values of
s0–s7 from the specified Sail entry. The native invocation starts with the
remaining registers zero except its bound context and stack pointers. The
caller-state check is limited to these listed registers and this initial
state. Each native fragment must reach the
related boundary within its own bounded execution. No bound on the number of
visits to an eBPF boundary enters a local query. Thus a successful rule can be
applied again at a back edge, whenever its memory premises hold.

The partial evaluator hooks the shared Sail `access` callee and checks the
addresses, widths, directions, access order and written values that the real
machine instructions pass to it. Actual private word loads and stores are
composed on the JIT save and spill slots. For an object load, the return value
is universally quantified. If the JIT splits the load, its calls must read
consecutive parts in little-endian order and reconstruct the same value.
This applies to defined reads in the mapless, invocation-owned memory model
where packet, context and data-stack reads have no observation. For a single
object store the checker checks the same address, width and truncated value.
A wide store is checked within the unobserved 512-byte data stack, where the
same ordered byte updates establish the same post-state. Its validity as an
observable packet or context write would require matching the observation
width as well. Matched defined memory calls yield the same shared object
effects when reinstating the Sail callee. Its bounds and fault paths remain
premises of the factored check.

The local entry and exit rules use Sailspan's mapless invocation defaults.
The released native prologue puts the eBPF frame pointer 80 bytes below the
native incoming SP, so the local numeric register relation places the
eBPF data stack at that address. The original manifests put both incoming
stack tops at `0x4000`. The original logical stack correspondence still
needs a relocation proof, or a paired binding with a separately justified
relocation. The displayed entry check establishes the prologue and register
relation for the aligned layout.

## Reproduction

The candidate offsets were exported from the `rv_at` table of
`jit/src/compile.rs` at libbpf-mcu commit
`ce6693a5aa8c8dea259e28e5aa4521a162f7f671`, using each released eBPF stream
to locate the native fragments. The offset arrays contain one native byte
offset per logical eBPF instruction, followed by the native epilogue offset.
They only locate proof obligations. The checker loads each original eBPF ELF
and its published JIT image with the release layout and then executes the
actual instructions in Sail/Isla.

Build with `cargo build --locked`. Prepare the release artifacts and their pair
manifests with the [release matrix runner](../../../../../../tests/fixtures/xdp/v0.1.3/README.md).
The following reproduces all eight checks without changing their packet
contracts. Set `results` to the runner's output directory.

```sh
offsets="$PWD/.audit/taskbook/mcp/sailspan/pr4/exb2-jit-refinement/offsets"
for workload in noop bsort copy fletcher32 log2 matmul prime strcmp; do
    jq --arg path "$offsets/$workload.json" '.jit_boundaries = $path' \
        "$results/$workload-jit.pair.json" > "$results/$workload-jit-steps.pair.json"
    target/debug/sailspan verify "$results/$workload-jit-steps.pair.json" \
        > "$results/$workload-jit-steps.report.json"
done
```

The CLI reports `jit_steps.validation` with each eBPF PC and ELF offset, opcode,
native image range, conditional premise and result. A slot with a local error
needs further proof. The separate `result.verdict` retains the original
whole-program decision. [Recorded checks](results.json)

To reproduce the noop source termination and coverage comparison, add this
field to its JIT pair before running `verify`:

```json
"loop_invariant": {
  "header_pc": 1368,
  "counter_register": 6,
  "limit_register": 5,
  "max_iterations": 65536,
  "packet_length": 8258,
  "packet_register": 2
}
```

The archived gzip files contain the full local validation, artifact hashes,
and, for noop, the source proof and the coverage comparison. The other
seven original archived runs used a zero-iteration loop hint to skip whole-program
exploration after local validation. The local queries use the original
bindings and contract capacity and do not depend on the loop hint.

## Proof coverage and remaining obligations

Prime's ALU32 DIV at PC `0x8b8` and MOD at PC `0x8e0` both pass in the
current Sail model, including the native DIVU and REMU sequences and the
zero-divisor cases.

The noop eBPF source proof bounds execution by 1,245,365 machine steps
over the original domain. Both induction queries returned `unsat` in
separate Z3 processes. Every eBPF PC in that termination certificate has
a successful JIT rule, and the entry and full-capacity layout checks pass.
The verifier lists the 112 reachable conditional memory PCs in
`jit_composition`.

For full-domain equivalence, discharge each reachable access premise,
prove the correspondence between the original logical stack and the JIT
frame, and compose the local rules through all reachable paths to the
terminal observations. The noop certificate supplies source termination.
The other seven programs still need whole-domain reachability and
termination proofs.

## Integrated rerun

The merged verifier reproduced the 251 noop rules with its actual loop
invariant. The layout check passed and 112 distinct reachable memory PCs
retained their premises. For the other seven workloads the CLI reproduced
all recorded rule and entry checks with an ordinary one-step exploration
budget and no loop hint. The fragment checker uses the actual program
bytes, layout and original packet capacity independently of that budget.
To repeat this supplemental pass, add the appropriate `jit_boundaries`
as above and set `max_steps` to 1. These seven runs returned `undecided`
for the whole-program question.
