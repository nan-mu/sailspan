# Independent review

An independent Astra reviewer checked commit `e1584d5bd04af5450b04e281f8ead13fafa6c6bd` from a clean checkout. The reviewer compared the sizes and SHA-256 digests of all 13 archives and rebuilt the XDP and checker Jib from Sail. Both builds matched the checked-in files byte for byte. Locked offline Cargo tests, formatting, and Clippy passed.

The reviewer ran `scripts/release_matrix.py` and `scripts/check_release_matrix.py` against a fresh output directory, using the released archives and the independently built CLI. The 39 original-domain comparisons yielded 26 equivalences and 13 differences. All 24 short-packet controls passed. An independent raw-machine execution confirmed the complete first-difference prefix on each of the 13 differences. The original four inputs independently reproduced their complete witnesses, and all four certificates rejected a deleted first-difference event. [Matrix log](strict.log) · [Raw execution evidence](raw-fresh.json.gz) · [Original witnesses](originals.log)

## Summary finding

The reviewer independently recomputed every field of the 63 original summaries and found all fields consistent with the full reports. The reviewed strict runner still allowed a changed summary with an unchanged verdict. Its `case_mark-llvm-aot` probe substituted a first-difference index of 999, removed the count of six certificate queries, marked replay as false, and inserted a purported open obligation. Changes to the full report or certificate continued to be rejected. The correction compares the whole submitted summary against one generated from freshly verified evidence and a successfully replayed and checked certificate. [Independent summary check](check-summary.log) · [Original control](summary-control.log)

## Original Jib semantics

The reviewer built a separate model with a packet store that flipped a bit in the byte written to the array. After regenerating the Jib and updating the scratch verifier's reviewed digest, the real `bsort-jit` invocation returned `undecided`. Its original-Jib check produced a countermodel for the complete memory update on a one-byte write. The isolated four-byte write check failed for the same reason. The reviewer also regenerated the synthetic non-map helper extension. A test call recorded fifth arguments 17 and 42 and produced a differing helper observation. The unextended model returned `undecided`. [Memory mutation diagnostics](mut-lemma.log)

For reproduction, run the [release commands](../../../../../../../tests/fixtures/xdp/v0.1.3/README.md) and both model rebuild scripts from a clean checkout. Run the independent decoder with `python3.11 scripts/release_checks/check_raw.py --reports MATRIX --json MATRIX`, where `MATRIX` is the newly generated directory. The load-time checker covers its documented single-frame eBPF XDP subset. The runtime proofs use the bound programs, original contracts, Sail transition semantics, Isla, and Z3.

## Delivery tree and helper snapshots

An independent incremental review at `435f4355816d8b865038c5460b47f16905f85566` checked the witness snapshot change in `358b45b8f2f87d3469c89a5a1f58530a83730359`. Both `replay` and `check-certificate` accepted the original published-image witness. Each command exited 1 after removal of `helper_call_sites`, alteration of the fifth argument, or alteration of one byte from the historical caller frame. The verifier binary matched the archived runtime digest.

The reviewer regenerated the archived matrix files and reports byte for byte, recomputed the program, model and applicable layout digests for all 39 pairs, checked the original contracts and ABI bindings, and confirmed that the ten temporary intake files were removed. The eight composed JIT reports contained 688 original-Jib access queries with recorded `unsat` results. The incremental review compared the full strict-run log against the original primary run and independently reran the helper controls. The full independent solver rerun above applies to `e1584d5`.

The subsequent summary-validation change passed a fresh primary strict run over all 39 original-domain pairs and 24 short-packet controls. The authentic release summary passed, and the summary with the altered first index, query count, replay flag, and open obligations failed. [Strict rerun](../logs/strict-summary-recheck.log) · [Summary control](../logs/summary-control.log)
