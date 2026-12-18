# Stage 1 path replay

Run at the repository root. Use the host input directory and the Stage 1 CSV
from the same sweep. The CSV supplies pair names and exact packet lengths. The
archived outer-return grants in `examples/qemu_paths/authorized.rs` apply only
to those image, layout and model hashes.

The guest requires Rust's riscv32imc-unknown-none-elf target and cached xpost
dependencies. The host driver needs the same LLVM and Z3 installation as the
repository tests. The container installs QEMU and GDB and publishes no ports.
For a new sweep, use a clean checkout with an empty `.work/qemu`. The sweep
reuses existing pair JSON and actual traces by filename. It checks the saved
seed and packet length but does not invalidate cached traces when the guest
changes. The coverage command rechecks saved evidence and rewrites reports.
Keep both commands away from the original archive during a fresh replay.

```sh
export ROOT=/Volumes/SSD/bs/sailspan/.work/finish-sailspan/host-inputs
export CSV=/private/tmp/sailspan-sweep39-aeaeaa8.CrrgupnL/stage1-results39.csv
export LIBRARY_PATH=/opt/homebrew/opt/z3/lib
sh tools/qemu/setup.sh
sh tools/qemu/build.sh /Volumes/SSD/bs/xpost
cargo build --release --locked --offline --example qemu_paths
python3 tools/qemu/sweep.py "$ROOT" "$CSV" 42 just_drop-ebpf just_drop-jit just_drop-llvm-aot
python3 tools/qemu/sweep.py "$ROOT" "$CSV" 42 case_mark-ebpf case_mark-jit case_mark-llvm-aot
python3 tools/qemu/sweep.py "$ROOT" "$CSV" 42
python3 tools/qemu/coverage.py "$ROOT" "$CSV"
docker rm -f "$(cat .work/qemu/container)"
```

The optional `python3 tools/qemu/infer_batch.py "$ROOT" "$CSV" 42` precomputes
the remaining short-packet cases with three workers. Wait for it to finish
before sweeping the same names. A zero-length EXB2 run covers the short-packet
guard only. The sampler chooses the first satisfiable case of each finish
leaf, imports full SSA prefixes and checks seeded assignments against the
legal input domain. A sweep fails if those histories leave a site uncovered.
To execute one sampled path again, use its zero-based index while the
container is running, before the removal command above. This runs QEMU
again and overwrites the selected GDB log and actual trace. The checker
rewrites the comparison. Use a disposable copy if preserving the originals.

```sh
sh tools/qemu/run.sh "$ROOT" case_mark-ebpf 23
python3 tools/qemu/check.py .work/qemu/case_mark-ebpf 23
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
python3 tools/qemu/replay_tx.py "$ROOT" .work/qemu .work/tx-fresh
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
