# EXB2 log2 and prime interpreter proofs

The compared programs are the released v0.1.3 eBPF ELF and packed eBPF interpreter image for each workload. The original contract allows any length from 0 through 8258, with all packet and context bytes free. Both programs reject packets shorter than 8258 before entering their workload. The induction proofs cover the arbitrary bytes of full-size packets, including header validation, workload error and completion paths.

The CLI checks equality of the linked instruction PCs, words, extension words and read-only data, along with the entry and memory bindings. It then checks completeness and termination separately for each input image using the same Sail model. Equal initial state and equal modeled steps give the same ordered packet writes and final action.

| Workload | Verdict | PCs and edges per image | Sail step upper bound | Independent Z3 replay |
| --- | --- | --- | --- | --- |
| log2 | `equivalent` | 519 PCs, 567 edges | 20,710,216,468 | 210 induction queries unsatisfiable, original contract satisfiable. [Report](log2.report.json.gz), [replay](log2.recheck.txt) |
| prime | `equivalent` | 326 PCs, 344 edges | 255,184,014,524,701 | 26 induction queries unsatisfiable, original contract satisfiable. [Report](prime.report.json.gz), [replay](prime.recheck.txt) |

Both reports have an empty obligation list. The [trial record](trials.md) tracks interrupted candidates, the solver-unknown results from the first prime candidate, and the zero-rank control.

## Cut construction

PCs below are linked byte addresses. LLVM prints instruction slots in decimal for these ELF objects, so each slot is multiplied by eight.

| Workload | Cut PC | Instruction slot | Live rank components |
| --- | --- | --- | --- |
| log2 | `0xb88` | 369 | Rounds remaining, then 1025, then 0 |
| log2 | `0x6f8` | 223 | Rounds remaining, elements remaining, then 3 |
| log2 | `0x790` | 242 | Rounds remaining, elements remaining, then 2 |
| log2 | `0x800` | 256 | Rounds remaining, elements remaining, then 1 |
| log2 | `0x608` | 193 | Rounds remaining, elements remaining, then 0 |
| prime | `0x5f0` | 190 | Rounds remaining, then 8193, then 8192 |
| prime | `0x650` | 202 | Rounds remaining, then 8192, then 8192 |
| prime | `0x6b8` | 215 | Rounds remaining, then 0, then 0 |
| prime | `0x880` | 272 | Rounds remaining, then 8192 minus the candidate, then 8192 |
| prime | `0x8d0` | 282 | Rounds remaining, then 8192 minus the candidate, then 8192 minus the current trial-divisor counter |

**Log2.** At the outer cut the unsigned rounds remaining are `w0 - w8`. In the element body they are `w0 - *(u32 *)(r10-0x40)`, and the elements remaining are `*(u32 *)(r10-0x20) - w3`. Slots 242 and 256 separate the indexed loads from the value-dependent arithmetic. The slot 242 invariant bounds the pointer to the end of the first loaded word. The second word is read only on the path guarded by slots 244–245. At slot 193, the paths rejoin after the fixed 16-, 8-, 4-, 2- and 1-bit stages. The branch from slot 206 to slot 223 follows the increment at slot 203, and the branch from slot 221 to slot 369 follows the round increment at slot 219. The first two rank components strictly decrease on their respective back edges. [Certificate](log2.staged.candidate.json), [release disassembly](log2.loop-disassembly.txt).

**Prime.** The rounds remaining are `w5 - w3` at slots 190 and 202 and `w5 - *(u32 *)(r10-0x18)` inside the round. The candidate is `w1` at slot 272 and `w7` at slot 282. Slot 213 advances it before a return to slot 272. The divisor cut requires `1 <= w6 <= 91`, `w1 = w6`, and `4 <= w7 <= w4 <= 8192`. Slot 282 increments `w6`, and slots 284–285 test the remainder. For a trial that returns through slot 281, the incremented `w6` must be strictly below `w7 / (old_w6 + 2)`. If `old_w6 = 91`, the quotient is at most `8192 / 93 = 88`, so the branch cannot return with the incremented counter of 92. Slot 215 separates divisor exploration from the checksum and output computation. The return from slot 229 to slot 190 follows the round increment at slot 228. [Certificate](prime.staged.candidate.json), [release disassembly](prime.loop-disassembly.txt).

The cuts carry fixed packet and stack bindings and the values required by later guards. Values used only in the payload computation can be arbitrary at a cut. This expands the states checked for termination and operation coverage. The machine-step identity supplies observation equality for the actual initial states.

## Reproduction

Use the release bundle generated under `.work/revision-integrated`. The input ELF, packed image, layout and Sail model hashes are in [release-inputs.json](../release-inputs.json). In the commands below, `release` denotes the absolute path to the bundle. The prepare helper only resolves relative paths and adds the certificate to the release pair manifest.

```sh
audit=.audit/taskbook/mcp/sailspan/pr4/ranked/arithmetic
out=.work/arithmetic
cargo build --offline --release
llvm-objdump -d --no-show-raw-insn "$release/artifacts/log2/objects/log2_bpf.o"
llvm-objdump -d --no-show-raw-insn "$release/artifacts/prime/objects/prime_bpf.o"
python3 "scripts/release_checks/prepare-pair.py" "$release" log2 "$audit/log2.staged.candidate.json" "$out/log2.staged.pair.json"
python3 "scripts/release_checks/prepare-pair.py" "$release" prime "$audit/prime.staged.candidate.json" "$out/prime.staged.pair.json"
target/release/sailspan verify "$out/log2.staged.pair.json" > "$out/log2.staged.json"
target/release/sailspan verify "$out/prime.staged.pair.json" > "$out/prime.staged.json"
python3 "scripts/release_checks/recheck-queries.py" "$out/log2.staged.json" "$out/prime.staged.json"
```

The report bounds count Sail machine steps and can be loose because the checker multiplies the rank space by the longest cut segment. Native runtime budgets and correctness against independent mathematical specifications are outside this comparison.
