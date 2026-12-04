# PR4 prototype evidence

The taskbook author supplied both experiments on branch `pr4`. Each result applies to its prototype entry and inputs. Whole-program coverage and equivalence require new evidence. [Original experiment record](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/b6f85ea82953cb0fb73abaf7efb21c26d26aeefe/tests/sail-symbolic-field.md)

* **Checker experiment.** isla-lib executed the Jib model with digest `600438293dadbec2b61bbeed690bc7337c5b0b42836f71c8eb0ba0c8045dc621`. For instruction bytes `71 11 00 00 00 00 00 00` and packet pointer R1, all 255 positive byte ranges admitted the read and zero was rejected. Z3 4.13.0 ruled out both predicate mismatches. The resulting mask and value interval matched the Linux 6.1.176-1 observations for this transfer. Liveness and precision were outside that prototype.
* **XDP object experiment.** The model with digest `0465c7923d7ceb0320a0456667ff92f44ad8a5464757e9791a525886c7f2f7a1` emitted ctx and packet reads and a pass action for byte 1. An unchecked empty read produced a bounds error. All six expected path predicates for the checked and unchecked programs matched by unsatisfiable exclusive-or queries. The input space comprised an empty or one-byte packet. Packet reads served as diagnostics.

The implementation uses those results for the decision to carry typed operations through Sail and Jib. The prototype register count, addresses and packet length are specific to those experiments.

## Primary verification on 90fd21a82096ee619053be7d7cf5ab9a4e92de4d

The taskbook snapshot is `e4b7adc:taskbook.md`. The final clarification is `2cd9916:taskbook.md`. The maintainer waived the remote glossary read. All original scientific and delivery requirements remain active.

On macOS arm64, Rust 1.100.0 and Z3 5.1.0, the primary agent cloned the implementation commit into an empty directory and ran both README regeneration scripts. The regenerated SHA-256 digests matched the committed XDP model (`42f1c17e380c7cd1b9e99b1767e9e55611dce0a67f5f2d4ee8cc5de7376f0910`) and load-time checker (`244ef6f53380592cbf21ea261f1f0e7f93c8d6a2fe9ab2a1854e7138d6f9dede`). From that checkout, `cargo test --locked` passed 46 tests, and `cargo run --locked -- verify tests/fixtures/xdp/pair.json` followed by `replay` reproduced the rare-byte witness. The original baseline passed 17 tests. The implementation also passed `cargo fmt --check` and `cargo clippy --locked --all-targets -- -D warnings`.

The positive pairs exercise a stack spill, different control-flow shapes (short-circuit and bounded loop), logical scalar arguments in different registers, internal call/return, and cross-ISA map aliasing with different object bases. The negative pairs cover a rare packet byte, a restored write, swapped writes, an extra helper, different keys and context writes. Fixed injection cases cover an absent entry, an unsupported checker operation and a reachable exploration limit. Checker tests independently derive all eight combinations of packet-comparison orientation and check the strict zero-offset exception. The checker models a subset of Linux v6.12. Runtime proofs rely on the explicit machine input contract. See `model/checker.md` and `model/README.md` for supported transfers and limits.

### Released artifacts

Each row used the common 0–1518-byte packet contract. For just_tx, map 1 is a 256-entry array with symbolic 32-bit values. The primary agent ran `sailspan verify tests/fixtures/xdp/v0.1.3/<program>/<mode>.pair.json` on all eight pairs. All four differences also passed `sailspan replay` in a separate process. Each compressed JSON file under `pr4/` preserves the original formal entry's hashes, ABI, contract, load-time results, every Z3 query/response, and both concrete traces for a difference.

| Original ELF | RV32 AOT | RV32 JIT | eBPF checker |
| --- | --- | --- | --- |
| just_drop | Equivalent | Equivalent | Accepted |
| case_swap | Different, first write packet[81] vs packet[40] | Equivalent | Undecided at file offset 120 |
| case_mark | Different, first write packet[81] vs packet[40] | Equivalent | Undecided at file offset 120 |
| just_tx | Different, first differing write packet[6] vs packet[4] | Different, map value read width 4 vs 1 | See recorded diagnostic |

Each differing trace ends in XDP_TX on both sides. Strict event order and access width are part of the contract. AOT/JIT conclusions apply to the hashed release artifacts and these specified entry bindings. JIT/eBPF for case_swap and case_mark exercise input-dependent control flow, packet bounds and ordered mutations. Completed runtime comparisons have zero pending obligations. Check a saved result and rerun its differential witness, for example:

```sh
gzip -dc .audit/taskbook/mcp/sailspan/pr4/just_tx-jit.json.gz > /tmp/just_tx-jit-report.json
cargo run --locked -- replay tests/fixtures/xdp/v0.1.3/just_tx/jit.pair.json /tmp/just_tx-jit-report.json
```

During implementation, an XDP context-field read produced a symbolic packet-vector index and Isla's linear symbolic lookup overflowed the process stack. The primary agent traced the crash to `vector_access` and `Solver::translate_exp`. A balanced symbolic selection and direct modeled context reads preserve the contract and the original rare-byte and restore-byte tests now pass. The model author also rebuilt a temporary one-byte change to the emitted context write offset. The same machine program then produced a replayed first difference at offsets 12 and 13.

The primary-agent verification of the three-layer implementation and the declared program pairs passed. Other helpers, larger objects/maps, eBPF call depth beyond one nested frame and unexplored reachable cycles retain model or proof obligations. Independent acceptance of the delivery snapshot is recorded separately.

## Independent standards review and corrective verification

A fresh GPT-6.2 Astra reviewed the implementation at `90fd21a` and identified three issues. Opcode 0x0d could incorrectly use a direct displacement, a forged report at an oversized input bound could exit replay with success, and a completed-path difference could be hidden by an unfinished path on disjoint inputs. Commit `a9abf1e` restricts the direct-jump encoding, requires a reproduced concrete difference for every successful replay, and excludes unfinished path domains from the witness search. A second fresh GPT-6.2 Astra inspected those three corrections and their assertions at `a9abf1e` and passed all three. Both standards reviewers performed source inspection. The primary agent ran the regressions.

At `a9abf1e`, 50 native tests passed on a fresh checkout after both documented model rebuilds. The clean standalone verify/replay commands reproduced the rare-byte difference. Formatting and Clippy passed. The pinned XDP IR SHA-256 is `67e5951f536b921c97d9891f1c5f1632c8f8eaba414c9e7452ab314281f8ddbf`. The regenerated XDP file differed in the unused parameter spelling at line 137 (`z3zE146` in place of `z3zE145`), yielding digest `3e6e3a79b5f1a31e39bb7b220870db89e38c2ee9ef7a882e6dd3d48a2dc263eb`. The regenerated checker was byte-identical. The release table above was fully re-executed for the pinned XDP IR with unchanged verdicts; the eight archived reports now contain these updated hashes and queries. Four differences were replayed in separate processes and 76 standalone SMT scripts independently re-run with `z3 -in -smt2` matched every saved satisfiability result. The just_tx checker stopped at file offset 120, as for case_mark and case_swap. The generator emits a final blank line in each Jib artifact.

## Independent acceptance and repaired regressions

A separate GPT-6.2 Astra built and ran commit `4a10d304f1ffccbe38e9567d31d46b8c4eff2de2` in an isolated checkout. It compiled a new eBPF C function and RV32 assembly function that both wrote `ctx[8..12] XOR 53` to context offset 12 and returned 2. An RV32 variant first stored zero at the same destination. Verify proved the original pair equivalent and a separate replay of the variant reproduced the extra write even with identical final action and memory. The reviewer independently derived the little-endian XOR expression and checked each ISA's emitted value against it with Z3. Both mismatch queries were unsatisfiable. The reviewer traced the two stores through Sail, Jib, Isla and the difference query. Flipping the emitted low bit in a separate Sail build changed the concrete witness from 53 to 52 for the identical eBPF object.

Both model rebuilds matched the digests at the reviewed commit. The reviewer reproduced eight release verdicts with their archived queries, all four witnesses in standalone replay, all 46 then-current native tests and the legacy local analysis entry. Its independent acceptance requested changes in four areas. The reviewer did not run a Linux kernel verifier or authenticate the upstream release archive independently.

| Reproduction | Result at repaired code commit `9fd07c1c07e2c77e32ea6316ed7e879fbf703480` |
| --- | --- |
| Renamed the lookup-result register in the Jib IR on both sides, then on one side | Both cases produced an unresolved model obligation. Both register slots are required and a helper call requires its paired map result. |
| Attempted byte loads at offsets 0 and 1 in an empty packet | The two eBPF functions compared equivalent. The two RV32 functions also compared equivalent. The terminal error type matches in each pair, and the original access details remain available in concrete traces. |
| Requested a minimum length of 4098 and maximum length of 4097 | The original manifest returned `invalid_contract`. |
| Whole-program proof bypassed the local relation interfaces | The verifier now composes outputs from the eBPF node and boundary evaluators. RV32 uses singleton transfers at legal fetch addresses. A regression follows a spill, a reload and a subsequent exit through these interfaces. The archived comparisons report local evaluation and relation counts for both sides. |

The primary agent reran the original reviewer's three model/contract cases, both fault comparisons and its cross-ISA positive and negative controls. The negative control passed standalone replay. At the repaired code commit `cargo test --locked` passed 54 tests, and formatting and Clippy passed. All eight release pairs and all four standalone counterexample replays passed with the verdicts in the table above. The updated archives contain the per-side composition counts.
A separate Z3 process reproduced the saved satisfiability result for each of the 76 archived SMT-LIB queries.

## Input consistency at large bounds

An independent Astra recheck at `b32d1ae` reproduced the four repaired cases above. A newly compiled cross-ISA branch pair carried symbolic registers, memory and prior writes across region boundaries. Changing one branch produced a replayable difference at the second write. The reviewer also reran both case_swap release comparisons, all 54 tests, independent XOR queries, and a one-bit Sail perturbation on each ISA. It found a remaining input-validation defect: pinning length to zero with a minimum of one, or pinning an eight-bit context byte to 256, changed from invalid to undecided when only the declared maximum grew past the model capacity.

The formal entry now submits the same contract predicates to Z3 at every packet bound. For a capacity-only obligation it can omit declarations for unconstrained packet bytes, since each has an inhabited eight-bit type. All referenced bytes and the other input fields retain their constraints. Native regressions cover both review cases and conflicting or consistent pins at byte 900000000. The large-bound regression checks that the saved evidence includes the contract satisfiability query.
The primary agent reran the two original failures and both small-bound controls, the branch pair and its negative standalone replay. All produced the independent expected results. The native suite passed all 55 tests and Clippy passed.
