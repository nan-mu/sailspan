# Full-domain release verification

The [verified comparisons](verified.json) contain 23 original-domain rows for model `e2fb331710d98f2289306ff78b1e7fc4ec96c504f7582c964e30b5e11fe800db`. Ten are equivalent and thirteen have an observable difference. The [empty-packet controls](short-controls.json) contain 24 supplemental comparisons. Each row links to its compressed verification report, including the solver queries. For every difference there is also a compressed report from a separate certificate-checking process. Each saved query was run in a fresh Z3 process. The 16 EXB2 interpreter and JIT full-domain comparisons require separate evidence.

The five network programs use the original inclusive packet length range 0–1518. The two firewall comparisons against the interpreter image and LLVM AOT cover the entire 256-slot hash-map contract. At the first differing observation for the JIT image, both executions read the same map key, one with width four and the other with width one. Both return action 1. The independently runnable [hash-slot obligations](hash-slots.smt2) check the occupancy mask and tagged-key representation. Both negated lemmas are unsatisfiable.

The eight EXB2 LLVM AOT comparisons retain the original 0–8258 domain. Each difference has a full-size witness. The first packet write in the ELF is a byte of value 255 at offset 39. The AOT image writes zero at offset 40. The [release runner](../../../../../../scripts/release_matrix.py) constructs the candidate input files from the published workload format. Run it as described in the [release instructions](../../../../../../tests/fixtures/xdp/v0.1.3/README.md). The manifest in each row is relative to the resulting release output directory. The model and both program hashes can be checked directly against the report.

## Original witnesses

[Four cross-version checks](original-witnesses.json) used the archived release inputs unchanged. For each row, the original and regenerated counterexample objects were identical, including both complete traces and the instruction offsets. The regenerated report passed standalone replay and certificate checking. The first differences have zero-based indices 0 for case_mark AOT, 0 for case_swap AOT, 4 for just_tx AOT and 2 for just_tx JIT.

To reproduce one row, start with its generated pair manifest. Read the corresponding [archived claim](../complete-v0.1.3/certificates/README.md), convert every SMT bit-vector literal in `result.counterexample.input` to an unsigned JSON integer, and save that object in a separate JSON file. Set `witness_inputs` in a copy of the manifest to that file. Run `verify` on the copy, then run `replay` and `check-certificate` on the new report. Compare its whole `result.counterexample` against the archived claim.

## Symbolic matrix input control

For the released matmul ELF/AOT pair, remove `packet_64` through `packet_67` from the generated candidate input file. This leaves the entire first matrix word symbolic and fixes the other 8263 logical input fields. The normal verification entry returned a witness with the word equal to zero. Both machines wrote 14 to scratch offset 96 in each of two rounds. Repeating with that word fixed to 1 and 2 produced 19 and 24 respectively, matching the low byte of the first dot product. Fixing the word to 256 selected the invalid-element path and neither machine wrote to offset 96. Both traces contained 41 observations on this input and 73 on each of the three valid inputs. Each run used the original release contract, ABI and binaries.

## Shorter packets across the EXB2 interpreter and JIT

All [16 additional comparisons](shorter-packets.json) returned `equivalent` for every packet length from 0 through 8257 and unconstrained packet bytes and context. Each report contains both coverage checks and the unsatisfiable difference query. To reproduce, copy each original EXB2 interpreter or JIT pair manifest next to its source, set only `contract.max_packet_length` to 8257, and run `sailspan verify`. The model reserves one fewer address at the end of the packet range for this control. The 8258-byte inputs remain a separate obligation for each full-domain judgment.
