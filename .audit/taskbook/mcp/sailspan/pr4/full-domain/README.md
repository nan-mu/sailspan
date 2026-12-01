# Full-domain release verification

The [verified comparisons](verified.json) contain 39 original-domain rows for model `e2fb331710d98f2289306ff78b1e7fc4ec96c504f7582c964e30b5e11fe800db`. Twenty-six are equivalent and thirteen have an observable difference. The [empty-packet controls](short-controls.json) contain 24 supplemental comparisons. Each row links to its compressed verification report, including the solver queries. For every difference there is also a compressed report from a separate certificate-checking process. Each saved query was run in a fresh Z3 process. All eight EXB2 JIT pairs have full-domain proofs. The [ranked JIT audit](../exb2-jit-refinement/ranked-results.json) records per-program bounds, premises and solver counts.

The five network programs use the original inclusive packet length range 0–1518. The two firewall comparisons against the interpreter image and LLVM AOT cover the entire 256-slot hash-map contract. At the first differing observation for the JIT image, both executions read the same map key, one with width four and the other with width one. Both return action 1. The independently runnable [hash-slot obligations](hash-slots.smt2) check the occupancy mask and tagged-key representation. Both negated lemmas are unsatisfiable.

The eight EXB2 LLVM AOT comparisons retain the original 0–8258 domain. Each difference has a full-size witness. The first packet write in the ELF is a byte of value 255 at offset 39. The AOT image writes zero at offset 40. The [release runner](../../../../../../scripts/release_matrix.py) constructs the candidate input files from the published workload format. Run it as described in the [release instructions](../../../../../../tests/fixtures/xdp/v0.1.3/README.md). The manifest in each row is relative to the resulting release output directory. The model and both program hashes can be checked directly against the report.

## Original witnesses

[Four cross-version checks](original-witnesses.json) used the archived release inputs unchanged. For each row, the original and regenerated counterexample objects were identical, including both complete traces and the instruction offsets. The regenerated report passed standalone replay and certificate checking. The first differences have zero-based indices 0 for case_mark AOT, 0 for case_swap AOT, 4 for just_tx AOT and 2 for just_tx JIT.

To reproduce one row, start with its generated pair manifest. Read the corresponding [archived claim](../complete-v0.1.3/certificates/README.md), convert every SMT bit-vector literal in `result.counterexample.input` to an unsigned JSON integer, and save that object in a separate JSON file. Set `witness_inputs` in a copy of the manifest to that file. Run `verify` on the copy, then run `replay` and `check-certificate` on the new report. Compare its whole `result.counterexample` against the archived claim.

## Symbolic matrix input control

For the released matmul ELF/AOT pair, remove `packet_64` through `packet_67` from the generated candidate input file. This leaves the entire first matrix word symbolic and fixes the other 8263 logical input fields. The normal verification entry returned a witness with the word equal to zero. Both machines wrote 14 to scratch offset 96 in each of two rounds. Repeating with that word fixed to 1 and 2 produced 19 and 24 respectively, matching the low byte of the first dot product. Fixing the word to 256 selected the invalid-element path and neither machine wrote to offset 96. Both traces contained 41 observations on this input and 73 on each of the three valid inputs. Each run used the original release contract, ABI and binaries.

## Shorter packets across the EXB2 interpreter and JIT

All [16 additional comparisons](shorter-packets.json) returned `equivalent` for every packet length from 0 through 8257 and unconstrained packet bytes and context. Each report contains both coverage checks and the unsatisfiable difference query. To reproduce, copy each original EXB2 interpreter or JIT pair manifest next to its source, set only `contract.max_packet_length` to 8257, and run `sailspan verify`. The model reserves one fewer address at the end of the packet range for this control. The 8258-byte inputs require a separate proof, supplied here for all eight interpreters.

## Noop interpreter on the entire original domain

The release runner compares the two actual loaded eBPF instruction streams and checks termination on the ELF and packed interpreter image separately. Each side covers 251 instruction PCs and 264 edges, including the back edge at the loop cut. The verified upper bound is 1,245,365 modeled steps per invocation. The original contract is satisfiable. Four exported induction queries were rechecked in separate Z3 processes and returned unsatisfiable. Reducing the proposed iteration bound from 65,536 to one made the loop-entry obligation satisfiable on both sides, and the CLI returned `undecided`. The [full report](reports/noop-ebpf.json.gz) records the proof and the independent load-time checker result. This is a bound for the Sail machine; the libbpf-mcu development oracle has its own one-million-step execution budget.

## Independent review and model rebuild

The [independent review](independent-review.md) covers all 13 release archives, 143 files, 39 contracts and the 24 decided comparisons. Its [CLI results](independent/cli.txt), [SMT query counts](independent/smt.txt), [complete AOT write-trace checks](independent/raw.txt) and [negative controls](independent/controls.txt) are archived here. To repeat the eight AOT checks, run the following from the repository root with the release matrix output directory and a libbpf-mcu checkout containing the pinned development interpreter.

```sh
python3 scripts/release_checks/check_raw.py "$matrix" "$libbpf_mcu"
```

The review found two byte representations of a compiler-generated unused parameter. The build now stabilizes its spelling before installing the generated XDP model. Applying the generation step to both independent builds gave the archived SHA-256, as did two fresh Docker rebuilds. Changing the helper-call event value in the model still caused the termination checker to reject its digest. A control that used the previously unused parameter in the function body retained its original spelling.

## Copy interpreter on the entire original domain

The [release report](reports/copy-ebpf.json.gz) links the actual ELF and packed interpreter and verifies the lexicographic rank at byte PCs 1504 and 1768. Each side checks 308 instruction positions and 324 control-flow edges. The tuple of ranks bounds execution by 17,989,841,130 modeled steps. This is an analytical upper bound over the original domain. Ten induction queries returned unsatisfiable in fresh Z3 processes. The [ranked audit](../ranked/README.md) gives the candidate, the failing inner-rank control and the packet-array memory semantics used at the cuts. An independent reviewer re-solved the contract query and all ten induction queries. The archive records the visited PCs and edges. Reconstructing the edge set and online index-bound checks requires rerunning the CLI.

## All eight EXB2 interpreter images

All eight generated release manifests returned `equivalent` with free packet contents, packet length 0–8258 and the original bindings. For each row the linked source and packed instruction streams agree. Both termination traversals checked the actual Sail transitions from the entry and the invariant cuts. The [verified comparisons](verified.json) include the report, ABI, hashes and certificate selection for each pair. The following counts are for the combined checker. The final column totals induction queries from both images. Each query was checked in a separate Z3 invocation.

| Workload | PCs per image | Edges per image | Induction queries |
| --- | ---: | ---: | ---: |
| bsort | 462 | 482 | 22 |
| copy | 308 | 324 | 10 |
| fletcher32 | 379 | 399 | 20 |
| log2 | 519 | 567 | 210 |
| matmul | 516 | 535 | 18 |
| noop | 251 | 264 | 4 |
| prime | 326 | 344 | 26 |
| strcmp | 410 | 430 | 14 |

### Independent interpreter review

An independent reviewer rebuilt the CLI from clean commit `83eb753`, extracted the eight released interpreters, checked their bytes against the ELF objects and reran all eight proofs. The decompressed verification reports matched the archived reports byte for byte. Separate Z3 processes returned `unsat` for all 324 induction queries and `sat` for all eight contracts. All 3,345 modeled control-flow edges agreed with their release instruction encodings. Thirty executions with the pinned upstream interpreter visited all 25 cuts and 2,701 distinct edges across the programs. Three CLI controls exercised an incorrect stride, a constant rank and a missing cut. Each produced `undecided` on the original program pair. [Independent report](interpreter-review.md)

The [review archive](interpreter-review.tar.gz) contains the query logs, concrete traces and negative-control reports. To repeat the review, copy the five Python scripts from `scripts/release_checks/interpreters` to a fresh output directory and run the commands in the report from the repository root. Supply the directory containing the release archives to `run.py prepare`. For `traces.py`, set its `build_interpreter` checkout argument to your local libbpf-mcu repository containing commit `ce6693a`. The review's eight positive reports are preserved in [reports](reports/) under the names `<workload>-ebpf.json.gz`.

## Noop JIT on the entire original domain

The [combined report](reports/noop-jit.json.gz) discharges source termination, the native entry relation, stack relocation, reachable memory and register premises, instruction refinement and native termination. It records 162 prestate memory checks at 120 distinct source PCs. The original eBPF stack top is `0x4000`, and the corresponding native data-stack top is `0x3fb0`. The native step bound is 159,406,848. The release runner rechecked all 438 solver queries in separate Z3 processes. Changing the offset of the native packet store or overlapping the frame and full packet caused the CLI to return `undecided`. The [composition notes](../exb2-jit-refinement/README.md#noop-full-domain-composition) include the commands and the precise entry-state assumptions.

## Final acceptance

The full taskbook revision `ee7e601459cbeb9b3372437ebafa2264bd08c829` and the active original release requirements passed on implementation snapshot `75927b67a66cdb1ed05115d8f57c35ab7f1b20c3`. All 39 primary comparisons and all 24 empty-packet controls were rerun on the integrated CLI. The primary release runner re-solved 6,670 queries across the original pairs. The independent Astra review re-solved all 6,830 archived queries, including additional fragment queries outside the reachable source PC set. Thirteen differences passed standalone replay and certificate checking, and all four baseline witnesses reproduced the original complete counterexamples. Both Docker model rebuilds matched the pinned IR. All 74 Rust tests, formatting and Clippy passed. The [independent report](delivery-review.md) and [command logs](delivery-logs/) record the tested scope and negative controls. The current noop report includes the 162 Sail access records from the independent run. The [earlier noop proof](../exb2-jit-refinement/noop-composed.json.gz) is retained for comparison.
