# EXB2 multi-cutpoint experiments

The release bundle used here was `agent-pr4-xdp-equivalen-670f7377e73d6f02/.work/revision-integrated` under the T3 sailspan worktree directory. The main Git checkout had no `.work/revision-integrated` directory. [Input hashes and control results](release-inputs.json) identify the ELF, interpreter image, image layout, and Sail model used for each row.

To reproduce the copy experiment, add `"ranked_certificate": "copy.candidate.json"` to a copy of `copy-ebpf.pair.json`. Resolve the release inputs and certificate relative to that manifest, then run `sailspan verify <manifest>`. The certificate candidate uses linked byte PCs 1504 and 1768 and a lexicographic rank for the inner and outer loop. It carries the packet and stack pointers, packet length, loop bounds, and the stack spill of the packet metadata pointer at offset 968. The entry and cut checks quantify over free packet bytes.

The checker requires linked step identity and successful Sail operation coverage and rank checks on both images before the CLI can report equivalence. Step identity gives identical ordered observations, including write offsets and values and the final action, from the same initial state. An inductive segment can include states beyond those reached from entry, so the union of modeled PCs and edges describes checked coverage. The entry segment's cut encounters come from feasible entry paths.

| Row | Experiment result |
| --- | --- |
| copy | Two-cut candidate exercised through the CLI. No completed proof recorded. |
| bsort | Empty-certificate control found a cycle at byte PC `0x6a8` on both images. |
| fletcher32 | Empty-certificate control found a cycle at byte PC `0x690` on both images. |
| log2 | Empty-certificate control found a cycle at byte PC `0xb88` on both images. |
| matmul | Empty-certificate control found a cycle at byte PC `0x610` on both images. |
| prime | Empty-certificate control found a cycle at byte PC `0x650` on both images. |
| strcmp | Empty-certificate control started. No completed result recorded. |
| noop | Existing single-loop CLI path still reported equivalent on both release images. [Regression summary](noop-regression.json). |

The empty-certificate cycles establish a feasible prefix to the respective cycle from the original input domain. Those experiments leave termination, complete operation coverage, and observation agreement unresolved for the corresponding rows. The copy trial leaves the certificate's entry and preservation obligations unresolved until a complete run is available.

A one-step CLI control established linked step identity for all seven pairs and returned `undecided` for each, as expected with the reduced budget. The copy diagnostic completed the ELF entry walk and advanced through the inner cut at `0x5e0`, including the symbolic packet write at `0x650`. It began the successor at `0x658`, where most of the observed time accumulated. The default Isla symbolic vector update defines a conditional value for each packet byte. Replaying that checkpoint is a candidate explanation for the delay. The trace did not establish either the final termination bound or the full set of ordered observations.

## Two cuts on the released noop interpreter

The [certificate](noop-two-cuts.json) cuts the loaded ELF and interpreter image at byte PCs 1368 and 1376. The first rank component is `65536 - r6`. The second component falls from one to zero when execution advances between these adjacent loads. On the back edge the first component decreases. With the original 0–8258 contract the CLI returned `equivalent`. All six exported induction queries returned `unsat` in separate Z3 processes. Setting both second components to zero made the cross-cut decrease fail on both images, and the CLI returned `undecided`.

To reproduce, use the original noop interpreter manifest without the single-loop hint and set `ranked_certificate` to the path to the two-cut certificate. The [verification report](noop-two-cuts.report.json.gz) includes the machine and model hashes and per-edge queries. This checks the multi-cut implementation on an already decided release pair.
