# EXB2 JIT instruction-boundary refinement

All eight published EXB2 JIT pairs pass the full-domain composition on
packet lengths 0–8258. The seven ranked pairs have independently rechecked
[reports and counts](ranked-results.json). Noop uses its single-loop proof.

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
One equal-width native store can agree on packet and context observations.
Multiple native stores for one eBPF store agree only in the unobserved
512-byte data stack, where they update the same ordered bytes. The checker
gets the count and widths from native Sail calls. It rejects a packet or
context split because it changes the ordered observations.

The original manifests put both incoming stack tops at `0x4000`. The
prologue establishes the native data stack 80 bytes below the incoming
SP. The local rules translate direct eBPF r10 accesses by that displacement.
The checked source byte range `[0x3e00, 0x4000)` maps to the native data
range `[0x3db0, 0x3fb0)`. The native private spill and save range starts
at `0x3fbc`. Packet and context addresses are shared across both bindings.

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
The runner attaches the JIT boundaries and the appropriate ranked or
single-loop certificate to each full-domain JIT manifest. It independently
rechecks the successful source, memory, and native proof queries. Set
`results` to the runner's output directory to reproduce the verifier reports.

```sh
for workload in noop bsort copy fletcher32 log2 matmul prime strcmp; do
    target/debug/sailspan verify "$results/$workload-jit.pair.json" \
        > "$results/$workload-jit.report.json"
done
```

The CLI reports `jit_steps.validation` with each eBPF PC and ELF offset, opcode,
native image range, conditional premise and result. The CLI reports its
whole-program verdict after `jit_composition` checks the original entry,
layout, reachable rule coverage and every memory premise.

The seven ranked reports contain 2,104 access proofs and 5,706 solver
queries in total. Each query was replayed in a separate Z3 5.1.0 process.
To recheck the archived reports from the repository root, run the following
with Python 3.11 or later.

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=scripts python3 - <<'PY'
import gzip
import json
from pathlib import Path
from release_matrix import recheck_queries

audit = Path(".audit/taskbook/mcp/sailspan/pr4/exb2-jit-refinement")
summary = json.loads((audit / "ranked-results.json").read_bytes())
for name, row in summary["ranked_jit"].items():
    with gzip.open(audit / row["archive"], "rt") as archive:
        report = json.load(archive)
    queries = list(report["result"]["queries"])
    if row["verdict"] == "equivalent":
        source = report["termination"]["left"]["established"]
        validation = report["jit_steps"]["validation"]
        queries.extend(source["queries"])
        queries.extend(source["jit_memory"]["queries"])
        queries.extend(validation["entry_queries"])
        for rule in validation["rules"]:
            queries.extend(rule["queries"])
        assert len(queries) == sum(row["query_counts"].values())
    recheck_queries(name, queries)
PY
```

To reproduce the noop source termination and coverage comparison, add this
field before running `verify` if the pair predates the current release runner.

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

## Proof coverage and negative controls

Prime's ALU32 DIV at PC `0x8b8` and MOD at PC `0x8e0` both pass in the
current Sail model, including the native DIVU and REMU sequences and the
zero-divisor cases.

The terminating source walks execute the unmodified Sail memory operation
after recording the actual address, width and direction passed to it.
Each `sail_accesses` entry identifies the original entry or cut segment,
the linked PC, the SMT address, and the query that proves the effective
address, complete object bounds and any shared native alignment premise.
The query uses the SMT prefix before the access, so later Sail bounds
guards cannot establish a premise retroactively. For packet accesses
the upper bound is the actual input packet length. Context writes must
lie in bytes 8–15.

The existing ranked certificates pass as supplied. The [copy weak-cut
report](ranked-reports/copy-weak.json.gz) removes the equality for the
saved packet pointer at stack offset 968. The weakened cut permits an
unsupported store at PC `0x8f8` and the verifier returns `undecided`.
The `only_actual_split_stores_require_the_data_stack` regression checks
one equal-width shared word store, rejects two halfword stores to that
same shared address range, and accepts the two halfword stores in the
data stack.

## Noop full-domain composition

Prime's ALU32 DIV at PC `0x8b8` and MOD at PC `0x8e0` both pass in the
current Sail model, including the native DIVU and REMU sequences and the
zero-divisor cases.

Normal `verify` returns `equivalent` on the original mapless contract for
every length 0–8,258 and every packet and context value. The eBPF ELF, RV32
image, layout and model SHA-256 hashes are in the
[verification report](noop-composed.json.gz). The source walk covers 251
instruction PCs and 264 edges. It discharges 117 memory prestate queries
from entry and 45 from the inductive cut. Across the 120 distinct memory PCs,
two access ctx, 110 access the packet and eight access the logical stack.
The packet premises use the current length, ctx premises enforce the writable
suffix, and the effective address and last byte must fit RV32. Each source
effective-address formula is also compared against the argument passed to
the reviewed Sail memory callee.

The register relation equates r0–r9 with their native pairs, including the
r6–r9 spills, and maps source r10 `0x4000` to native r10 `0x3fb0`. The
source stack byte range `[0x3e00, 0x4000)` corresponds to native
`[0x3db0, 0x3fb0)` with a constant displacement of −80. The native save and
spill slots occupy `[0x3fbc, 0x4000)`. The full native stack backing,
packet, ctx and code are checked for overlap. Both data stacks start with
zero bytes. The released prologue accesses only the save and spill slots,
so the relation holds after it runs. The epilogue checks SP, the return
address and x8, x9, x18–x23 for the modeled Sail invocation. The other
unpaired native registers enter each fragment arbitrarily. The certificate
claims preservation only for the listed registers of that invocation.

For an r10 access, the local fragment checks the translated address and
ordered bytes. Other accesses use the same packet or ctx address on both
sides. A fragment may split an unobserved read into consecutive little-endian
parts. Split stores are admitted for direct data-stack references, whose byte
updates preserve the relocated stack relation. Observable packet and ctx
stores keep the original access width and write value. These postconditions
hold after each fragment, including between successive observable events and
across the back edge. The source bound is 1,245,365 instructions. Each native
fragment and the prologue take at most 128 steps, giving a native bound of
159,406,848 modeled steps.

### Recheck just the noop row

Use the hashed `noop.7z` release archive and Python 3.11 or newer. The release
runner checks the archive and indexed member hashes, reconstructs the
interpreter and AOT images, and selects the original JIT bytes. It rechecks
438 queries in separate Z3 processes, including two source induction queries,
162 prestate queries, 273 native prologue and fragment queries, and the
satisfiability of Φ.

```sh
cargo build --locked
out=$(mktemp -d)
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=scripts python3.11 - /path/to/noop.7z "$out" <<'PY'
import csv
import shutil
import sys
from pathlib import Path

import release_matrix as matrix

archive, out = map(Path, sys.argv[1:])
shutil.copyfile(matrix.ROOT / "model/xdp.ir", out / "xdp.ir")
with matrix.ASSETS.open() as assets:
    _, size, sha, _ = next(row for row in csv.reader(assets, delimiter="\t")
                          if row[0] == "noop.7z")
_, pairs = matrix.prepare(archive, int(size), sha.removeprefix("sha256:"), out)
pair = next(path for path in pairs if path.name == "noop-jit.pair.json")
_, result = matrix.verify(matrix.ROOT / "target/debug/sailspan", pair)
assert result["verdict"] == "equivalent" and result["jit_queries"] == 435
PY
```

The negative controls below use the manifest and extracted bytes from that
run. The first increases the native packet-store displacement by one at
file offset `0x134`. The local rule at eBPF PC `0x48` reports a countermodel
to its ordered address check. The second overlaps the native stack backing
with the full-size packet. The layout check fails while source termination
and the local fragments still pass. Both comparisons return `undecided`.

```sh
python3.11 - "$out" <<'PY'
import json
import sys
from pathlib import Path

out = Path(sys.argv[1])
manifest = out / "noop-jit.pair.json"
pair = json.loads(manifest.read_text())
code = bytearray((out / pair["right"]["program"]).read_bytes())
assert len(code) == 4192 and code[0x134] & 0x7f == 0x23
code[0x134] ^= 0x80
(out / "changed-store.bin").write_bytes(code)
pair["right"]["program"] = "changed-store.bin"
(out / "changed-store.pair.json").write_text(json.dumps(pair))

pair = json.loads(manifest.read_text())
pair["right"]["binding"]["stack_top"] = 0x22000
(out / "overlapping-frame.pair.json").write_text(json.dumps(pair))
PY
for control in changed-store overlapping-frame; do
    target/debug/sailspan verify "$out/$control.pair.json" |
        jq -e 'select(.result.verdict == "undecided") | .jit_composition'
done
```

## Earlier integrated local-rule check

The merged verifier reproduced the 251 noop rules with its actual loop
invariant. The layout check passed and 112 distinct reachable memory PCs
retained their premises. For the other seven workloads the CLI reproduced
all recorded rule and entry checks with an ordinary one-step exploration
budget and no loop hint. The fragment checker uses the actual program
bytes, layout and original packet capacity independently of that budget.
To repeat this supplemental pass, add the appropriate `jit_boundaries`
as above and set `max_steps` to 1. These seven runs returned `undecided`
for the whole-program question.

The relocation-aware checker at `7348848` rechecked 3,080 local rules
across the other seven JITs with the same one-step whole-program budget.
The counts were 505 for bsort, 343 for copy, 380 for fletcher32, 519 for
log2, 559 for matmul, 326 for prime and 448 for strcmp. All local rules
passed. The whole-program verdict remained `undecided` in these controls.

A third noop control kept both release programs and the contract fixed.
In a copy of the native boundary array, changing the second offset from
72 to 76 preserved alignment and strict ordering. Running `verify` with
that array produced a countermodel for the ordered access address at
eBPF byte PC 8, and the whole-program verdict was `undecided`.
