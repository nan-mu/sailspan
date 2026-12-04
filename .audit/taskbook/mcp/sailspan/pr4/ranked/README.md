# EXB2 multi-cutpoint experiments

The release bundle used here was `agent-pr4-xdp-equivalen-670f7377e73d6f02/.work/revision-integrated` under the T3 sailspan worktree directory. The main Git checkout had no `.work/revision-integrated` directory. [Input hashes and control results](release-inputs.json) identify the ELF, interpreter image, image layout, and Sail model used for each row.

The bsort and matmul proofs are described in the [disassembly notes and reproduction commands](bsort-matmul.md). The [arithmetic audit](arithmetic/README.md) covers log2 and prime.

The release runner copies the [certificate](../../../../../../tests/fixtures/xdp/v0.1.3/copy-ranked.json) next to the generated `copy-ebpf.pair.json`. Run `sailspan verify` on that manifest to reproduce the copy proof. The certificate uses linked byte PCs 1504 and 1768 and a lexicographic rank for the inner and outer loop. It carries the packet and stack pointers, packet length, loop bounds, and the stack spill of the packet metadata pointer at offset 968.

The checker requires linked step identity and successful Sail operation coverage and rank checks on both images before the CLI can report equivalence. Step identity gives identical ordered observations, including write offsets and values and the final action, from the same initial state. An inductive segment can include states beyond those reached from entry, so the union of modeled PCs and edges describes checked coverage. The entry segment's cut encounters come from feasible entry paths.

| Row | Experiment result |
| --- | --- |
| copy | Normal CLI reported `equivalent` on lengths 0–8258 with free packet and context bytes as specified by the contract. [Full CLI report](copy-ebpf.report.json.gz). |
| bsort | Full-domain multi-cut proof passed on both images. [Report](bsort.report.json.gz). |
| fletcher32 | `equivalent`, 380 identical linked instructions. Each side has one entry path to a cut, 13 entry paths to exit, and a bound of 16,651,378,977 steps. All 21 CLI queries rechecked in Z3. [Summary](fletcher32-regression.json), [full CLI report](fletcher32-release-report.json.gz). |
| log2 | `equivalent` under the release contract. [Arithmetic proof and controls](arithmetic/README.md). |
| matmul | Full-domain multi-cut proof passed on both images. [Report](matmul.report.json.gz). |
| prime | `equivalent` under the release contract. [Arithmetic proof and controls](arithmetic/README.md). |
| strcmp | `equivalent`, 448 identical linked instructions. Each side has one entry path to a cut, 15 entry paths to exit, and a bound of 29,267,054,903 steps. All 15 CLI queries rechecked in Z3. [Summary](strcmp-regression.json), [full CLI report](strcmp-release-report.json.gz). |
| noop | Existing single-loop CLI path still reported equivalent on both release images. [Regression summary](noop-regression.json). |

With an empty certificate (`{"cuts": {}, "rank_bounds": []}`), the released strcmp pair returned `undecided` at byte PC `0x780` on each side. The earlier empty-certificate controls located cycles reachable from the original input domain. The per-row reports above use the subsequently checked invariants to discharge their termination obligations.

A one-step CLI control established linked step identity for all seven pairs and returned `undecided` for each with the reduced budget.

## Copy proof

The ranked checker starts execution at entry and at each cut with a fresh, free SMT array of sort `(Array (_ BitVec 128) (_ BitVec 8))`. Its projection onto indices 0–8257 permits every assignment to the original havoc vector. The reviewed Jib routes packet byte reads and writes through the typed `vector_access` and `vector_update` primops. At each symbolic array operation the solver checks that the current path implies the vector bound. A read uses one `select` and a write uses one `store`. A read at the written index returns the most recently stored byte, and a write leaves every other index's byte unchanged. The Sail packet checks and event emission execute as before. At entry the packet length and initial machine state follow the original contract. The single-loop noop checker uses the explicit byte vector.

The proof checked identity for 343 linked instructions. Each side covered 308 PCs and 324 edges, with `packet_write` and `finish` as the observed event kinds. The global machine-step upper bound is 17,989,841,130. Each side established entry to `0x6e8` and checked preservation and lexicographic decrease for all four transitions between the two cuts, including self-transitions. The ten exported SMT queries independently returned `unsat`, and the original contract query returned `sat`. The original candidate's invariants and ranks passed as supplied.

The [negative control](copy-bad-rank.report.json.gz) sets the second rank component at `0x5e0` to a constant 4096. Both images return a satisfiable negated obligation on `0x5e0` → `0x5e0` at branch PC `0x670`, and the normal CLI returns `undecided`. The Sail regression checks the ordered write offsets and values, the last-write effect at a shared symbolic index, and the final read from a different index. It includes the upper end of the 8258-byte vector.

To rerun all exported SMT queries from the positive report, run this from the repository root.

```sh
python3 - <<'PY'
import gzip
import json
import subprocess

with gzip.open(".audit/taskbook/mcp/sailspan/pr4/ranked/copy-ebpf.report.json.gz", "rt") as report:
    proof = json.load(report)

queries = list(proof["result"]["queries"])
for side in ("left", "right"):
    queries.extend(proof["termination"][side]["established"]["queries"])
for query in queries:
    run = subprocess.run(
        ["z3", "-in", "-smt2"], input=query["smtlib"], text=True,
        capture_output=True, check=True,
    )
    assert run.stdout.strip() == query["result"], run.stdout
    print(query["purpose"], query["result"])
```

The copy result covers the published eBPF ELF and interpreter bytecode pair. Copy's JIT and AOT images are outside this ranked proof.

## Two cuts on the released noop interpreter

The [certificate](noop-two-cuts.json) cuts the loaded ELF and interpreter image at byte PCs 1368 and 1376. The first rank component is `65536 - r6`. The second component falls from one to zero when execution advances between these adjacent loads. On the back edge the first component decreases. With the original 0–8258 contract the CLI returned `equivalent`. All six exported induction queries returned `unsat` in separate Z3 processes. Setting both second components to zero made the cross-cut decrease fail on both images, and the CLI returned `undecided`.

To reproduce, use the original noop interpreter manifest without the single-loop hint and set `ranked_certificate` to the path to the two-cut certificate. The [verification report](noop-two-cuts.report.json.gz) includes the machine and model hashes and per-edge queries. This checks the multi-cut implementation on an already decided release pair.
