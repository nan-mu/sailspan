# Stage 1 path replay

## Offline verification

The [measured run](report.md) covers 39 fixed images and three test
fixtures. Its [index](results/leaf-report.json) records the hashes of the
individual case inventories. The older `leaves2` and `leaves3` directories
are partial archives. Keep those intact and use a new directory for each run.

Run these commands at the repository root. The independent Rust package
uses its own lockfile and an offline Cargo cache. No guest, solver, debugger
or container starts during verification.

```sh
cargo test --locked --offline --manifest-path tools/qemu/Cargo.toml
sh tools/qemu/qemu.sh leaf-report "$BUNDLE/live"
cmp "$BUNDLE/live/report.json" tools/qemu/results/leaf-report.json
sh tools/qemu/qemu.sh audit-tx "$BUNDLE/reference-tx" "$BUNDLE/same-input"
SAILSPAN_MI_SMOKE="$BUNDLE/same-input" cargo test --locked --offline --manifest-path tools/qemu/Cargo.toml replay_smoke -- --ignored
```

Set `BUNDLE` to the absolute path of the extracted evidence directory.
The last command independently checks the three same-input GDB/MI logs.
For the earlier archives, point `BUNDLE` at the parent of the original
directories. Set `ROOT` to the corresponding host input directory.

```sh
export ROOT=/absolute/path/to/host-inputs
export SAILSPAN_QEMU_OUT="$BUNDLE/qemu"
sh tools/qemu/qemu.sh audit-tx-legacy "$SAILSPAN_QEMU_OUT" "$BUNDLE/just-tx-replay/fresh"
sh tools/qemu/qemu.sh audit-leaves-legacy "$BUNDLE/leaves3" branch-rv32 loop-rv32 t01-ebpf
sh tools/qemu/qemu.sh audit-leaves-legacy "$BUNDLE/leaves2" just_drop-ebpf
```

`audit-leaves DIR PAIR...` checks only the named completed indexes.
It reconstructs events from the raw trace and checks the archived report,
hashes, branch decisions, canonical prefixes and witnesses. `audit-tx`
checks all three images and layouts against the pinned Stage 1 manifest,
replays each MI transcript with its own inputs, then reconstructs both
archived summaries. Only the explicit
`-legacy` commands accept historical plain-text logs. Formal reports require
v2 indexes and full MI records, including for the three test fixtures.
Both commands are read-only. With the original input directory in `ROOT`,
the following command recomputes coverage of the archived sweep. It compares
an existing coverage summary in place and creates one only if absent.

```sh
sh tools/qemu/qemu.sh coverage "$ROOT" "$SAILSPAN_QEMU_OUT/stage1-results39.csv"
```

The archived guest hashes identify the builds used for those measurements.
The current guest adds checked RV32 helper argument conversions and key
range arithmetic. For a byte-identical historical rebuild, use the source
in the corresponding evidence bundle. For current validation, use this
checkout's Rust verifier with the extracted evidence directories.

## Live runner reference

Run at the repository root. Use the host input directory and the Stage 1 CSV
from the same sweep. The CSV supplies pair names and exact packet lengths. The
archived outer-return grants in `examples/qemu_paths/authorized.rs` apply only
to those image, layout and model hashes.

The guest requires Rust's riscv32imc-unknown-none-elf target and cached xpost
dependencies. The host driver needs the same LLVM and Z3 installation as the
repository tests. The container installs QEMU and GDB and publishes no ports.
The host Rust process drives GDB/MI through Docker stdin and stdout.
The shell entry points forward arguments to the same Rust package.
Commands that use an implicit evidence directory require a nonempty
`SAILSPAN_QEMU_OUT`. Commands with explicit paths, such as `check` and
`leaf-report`, can run without it. Choose a fresh directory for each sweep.
The sweep reuses existing pair JSON and actual traces by filename. It checks
the saved seed and packet length but does not invalidate cached traces when
the guest changes. Keep fresh runs separate from the original archive.

```sh
export ROOT=/absolute/path/to/host-inputs
export SAILSPAN_QEMU_OUT=/absolute/path/to/new-sweep
export XPOST=/absolute/path/to/xpost
export CSV="$BUNDLE/live/stage1-results39.csv"
export LIBRARY_PATH=/opt/homebrew/opt/z3/lib
sh tools/qemu/setup.sh
sh tools/qemu/build.sh "$XPOST"
cargo build --release --locked --offline --example qemu_paths
sh tools/qemu/qemu.sh sweep "$ROOT" "$CSV" 42 just_drop-ebpf just_drop-jit just_drop-llvm-aot
sh tools/qemu/qemu.sh sweep "$ROOT" "$CSV" 42 case_mark-ebpf case_mark-jit case_mark-llvm-aot
sh tools/qemu/qemu.sh sweep "$ROOT" "$CSV" 42
sh tools/qemu/qemu.sh coverage "$ROOT" "$CSV"
docker rm -f "$(cat "$SAILSPAN_QEMU_OUT/container")"
```

The optional `sh tools/qemu/qemu.sh infer-batch "$ROOT" "$CSV" 42` precomputes
the remaining short-packet cases with three workers. Wait for it to finish
before sweeping the same names. A zero-length EXB2 run covers the short-packet
guard only. The sampler chooses the first satisfiable case of each finish
leaf, imports full SSA prefixes and checks seeded assignments against the
legal input domain. A sweep fails if those histories leave a site uncovered.
To execute an unrecorded sampled path, use its zero-based index while the
container is running. The runner refuses existing traces, logs or checks.
An independent check compares an existing report or creates a missing one.

```sh
sh tools/qemu/run.sh "$ROOT" case_mark-ebpf 23
sh tools/qemu/qemu.sh check "$SAILSPAN_QEMU_OUT/case_mark-ebpf" 23
```

The pair JSON records the model, seed, PC sequence, leaf, case and event
payloads. The GDB log and actual JSON contain the independent execution.
The check JSON pairs expected and observed transfers at their instruction
steps. A load uses memory before execution and the destination register
afterwards. A store uses its source before execution and memory afterwards.
The next interpreter dispatch supplies the preceding instruction's post-state.
The finish event uses the guest return value. The coverage summary compares
sets of (PC, ordinal, role) separately for each image.

The guest runs on one hart with Sv32 mappings for the original bindings.
The eBPF probe in a temporary xpost/rbpf copy records the virtual byte PC
and register bank before dispatch. The loader resolves single-map pseudo
LDDW indices according to xpost's apply_map_addresses. Both cold and bound
image hashes are recorded. For RV32, GDB steps the original JIT or AOT
bytes. Only a layout-designated helper JALR to address zero enters the
guest lookup routine through GDB. Normal entry at zero runs the image.
The guest implements helper 1 for the fixture ABI, including 256 hash or
array slots of four-byte values at eight-byte strides. It does not boot
the xpost firmware. The checker currently covers these fixtures' packet,
context and map transfers and outer returns.

## Scope of the archived sweep

Seed 42 produced candidate inputs for finish leaves. The sweep greedily
selected the history covering the most remaining roles in each image.
The archive also includes six extra histories for early returns and lookup
misses. Its 45 selected finish histories cover 679 instruction trees and
688 roles across 39 images, counting PCs separately per image. They share
prefixes and can cover many trees in one run. This samples neither every
path nor a separate random input per tree. Of the 39 images, 24 use the
zero-length EXB2 contract.

Ten early pair records omit both `map` and `binding`. Their layout files
confirm empty map lists (all modes of just_drop, case_mark and case_swap,
plus noop LLVM AOT short). The guest helper tracks only one active value
slot, the last successful lookup, and clears it on a miss. GDB checks the
initialized table, then records that slot at dispatch or step boundaries.
These fixtures do not test simultaneous live lookup pointers.

## Fresh same-input just_tx replay

The original just_tx TX samples differ at packet bytes 17 and 39 across
modes. The following command extracts only the logical inputs from path
18 of the archived eBPF record. It copies the original guest and requires
a new destination directory. Run at the repository root with ROOT and
LIBRARY_PATH set as above. The script creates and removes its own container.

```sh
cargo build --release --locked --offline --example qemu_paths
export SAILSPAN_QEMU_OUT=/absolute/path/to/tx-fresh
sh tools/qemu/qemu.sh replay-tx "$ROOT" "$BUNDLE/reference-tx" "$SAILSPAN_QEMU_OUT"
```

The driver accepts `--inputs inputs.json` in place of a seed. Each image
must satisfy the complete assignment, fixed length, legal domain and its
own finish guards before any guest starts. The three runs bypass sweep
caches. See `models.json` for source identity and selected cases and
`comparison.json` for action, final packet, logical context fields and
counter values. Each per-image check verifies the two context pointers
against the binding and compares the full trace to newly inferred events.
The comparison establishes agreement on this one assignment. It provides
no proof of equivalence over the full input domain.

## Leaf and case validation

The separate all-leaves experiment uses the same ROOT, CSV and LIBRARY_PATH
as above. Choose a new output directory. Its parent must exist. No previous
model, guest or trace is needed.

```sh
export SAILSPAN_QEMU_OUT=/absolute/path/to/new-leaves
sh tools/qemu/all_leaves.sh "$ROOT" "$CSV" "$XPOST" "$SAILSPAN_QEMU_OUT"
```

This opt-in command builds a guest, starts a temporary container, runs
three test fixtures, generates 39 model files with three inference workers
and runs the debugger sequentially. Each case starts a fresh QEMU instance.
The wrapper removes the container on exit. To audit the saved files without
executing any guest, run the following command from the same source revision.

```sh
sh tools/qemu/qemu.sh leaf-report "$SAILSPAN_QEMU_OUT"
```

The denominator comes from native Forest trees before sampling. The checker
also compares every image and layout hash against the Stage 1 inputs CSV,
then checks per-role leaf and case counts against the trees CSV. The expected
39-image totals are 679 instruction PCs, 688 roles, 880 leaves and 892 cases.
Of these, 231 finish leaves contain 240 cases. The original 24 short-packet
images retain length zero. Results for those images apply only to their
early exits.

The driver option `42 --all-leaves` solves every finish case. The effective
seed takes the low little-endian 64 bits of SHA-256 over the serialized
base seed, site, ordered control edges and factor segments. Each complete
assignment must satisfy its global guards and the legal domain. A missing
native reference fails verification. The regular sample and replay formats
do not include the extra inventory, references or effective seeds.

For each image, `PAIR.json` records native cases, inputs and expectations.
`PAIR.leaves.json` maps the image, role and native arrival to each canonical
case and its witnesses. A witness locates the execution, event, instruction
step and before/after state in `PAIR-N.actual.json`, `PAIR-N.check.json`
and `PAIR-N.gdb.log`. Vector positions and canonical references are local
to one inference. Use the image hash, site, ordered edges, factor choices
and event prefix to correlate paths across runs. Conditional branch
directions are recomputed from the instruction and GDB operands, including
compressed branches. The full PC sequence checks jump destinations.
Crediting an ancestor requires its exact canonical prefix and a successful
complete trace with matching payloads and states. This samples one input
per finish case. It does not prove equivalence for every input.

The `native-reference-v2` index includes the image, layout, mode, role,
native leaf and case, canonical reference, factor choices and the lookup
result when applicable. Two lookup results can have the same control edges
and factors. Replay checks the hit bit against the observed event and the
actual table. Each v2 run requires a full MI transcript. The checker
replays the commands with the exact path inputs, verified code and layout,
checks stop reasons and register snapshots, then reconstructs the trace
and event report. Unversioned archives may contain legacy text logs, which
cannot establish the same instruction-level evidence.

### Native test fixtures

The following checks run without Docker. They exercise the T01 hand-built
graph and public inference, branch guards, seeded input replay and repeated
loop visits. The Rust negative controls reject malformed evidence.

```sh
cargo test --locked --offline --lib stage3_symbolic_histories
cargo test --locked --offline --test t01 t01_end_to_end
cargo test --locked --offline --test rv32_forest -- sampled_finish_cases_retain_branch_guards_and_fixed_inputs loop_iterations_have_separate_cutoffs_and_writers
cargo test --locked --offline --manifest-path tools/qemu/Cargo.toml
```

The ignored tests `qemu_all_t01_leaves` and `qemu_all_rv32_leaves` are
explicitly enabled by the wrapper. T01 uses the ELF xdp section, a single
hash entry, variable packet length, a relocated LDDW and repeated stores.
The two RV32 programs use the assembled branch fixture at 0x8000 and
the compressed loop at zero. Their native counts are reported separately.
Partial, deliberately faulting or pending forests, synthetic solver-only
tests and fixtures without a corresponding guest ABI are outside this run.

## EXB2 algorithm bodies

The original 39-image sweep includes 24 zero-length early returns. Keep the
original evidence intact. The [EXB2 experiment](exb2.md) uses the same
machine images and a separate complete request for each of eight programs.
It measures every request on eBPF, RV32 JIT and RV32 LLVM AOT.

From the repository root with the same installation as the live runner,
choose a **new** output directory. ROOT must contain the full pair files
(e.g. `matmul-jit.pair.json`) as well as the images. EXB2 needs the
8258-byte contract. The command builds the example and guest, solves the
24 fixed requests, collects fresh MI transcripts and verifies them offline.
The output parent must exist. The default command runs serially.

```sh
export SAILSPAN_QEMU_OUT=/absolute/path/to/exb2-new
export RUST_MIN_STACK=33554432
sh tools/qemu/qemu.sh exb2-all "$ROOT" "$XPOST" "$SAILSPAN_QEMU_OUT"
sh tools/qemu/qemu.sh audit-exb2 "$SAILSPAN_QEMU_OUT"
```

For one image in a separate directory, with the guest and container already
prepared via `build` and `setup`, use the two underlying Rust commands.
Set `SAILSPAN_QEMU_OUT` before setup. Each QEMU process reads the guest from
that directory. Stop the temporary container after the last image.

```sh
target/release/examples/qemu_paths "$ROOT" matmul-llvm-aot 8258 \
  "$SAILSPAN_QEMU_OUT/matmul-llvm-aot.json" 42 --all-leaves --exb2
sh tools/qemu/qemu.sh exb2 "$ROOT" matmul-llvm-aot
docker rm -f "$(cat "$SAILSPAN_QEMU_OUT/container")"
```

`audit-exb2` requires all 24 pairs. It compares an existing summary or writes
one if absent. It requires a native v2 index and MI records, checks the
image and layout against inputs.csv, and validates the full buffer, action,
data accesses and every referenced observation. The exported trees and
canonical inventory supply the denominator for the fixed request. The
short-packet trees.csv describes different histories.
