# Sailspan Stage 1 Formal Proof Suite (Rocq 9.2)

Mechanized soundness, finite-prefix frontier coverage, no-silent-loss, and backward completeness proofs for **Stage 1 (Single-Program Inference)** of Sailspan under the zero-`rv32-mcu.patch` Route-B architecture.

- **Scope**: Stage 1 single-program symbolic inference (`B_P(u)` vs `O_P(u)`), parameterized over both eBPF and RV32 via a shared `SailArch` interface. Stage 2 cross-program comparison (`tree_verification`, non-short `in_place_response` loops, representative packet length, and tail-padding elimination) is explicitly out of scope.
- **Dependencies**: Pure **Rocq 9.2 `Stdlib`** (`List`, `Bool`, `Arith`, `NArith`, `ZArith`, `Lia`). Zero external opam packages (`stdpp`, `coq-sail`, etc. are not required).
- **Hygiene**: Zero `Admitted`, zero custom `Axiom`/`Parameter`/`Conjecture` declarations. Every audited theorem checks as `Closed under the global context` under `Print Assumptions` and passes independent kernel validation via `rocq check`.

---

## Quick Verification

```bash
./proof/stage1/check.sh
```

`check.sh` performs four checks inside an isolated temporary build directory (keeping the working tree clean of `.vo`/`.glob`/`.aux` artifacts):
1. Greps all `.v` files for forbidden proof-escape commands (`Admitted.`, `admit.`, `Axiom`, `Parameter`, `Conjecture`, `Give_up`).
2. Compiles all 8 proof modules in topological order via `rocq compile`.
3. Runs the independent kernel verifier `rocq check` on every compiled `.vo` module.
4. Compiles `AuditAssumptions.v` and asserts that all **44 audited theorems** report `Closed under the global context`.

---

## Module Architecture

```
SailStep.v ──► LocalStep.v ──► ForwardForest.v ──► ObservationDecode.v ──► Stage1Main.v
                                                                               ▲
HashLookup.v ──────────────────────────────────────────────────────────────────┤
SolverBranch.v ────────────────────────────────────────────────────────────────┤
Rv32Reductions.v ──────────────────────────────────────────────────────────────┘
```

| Module | Pillar / Role | Key Mechanized Results |
|---|---|---|
| `SailStep.v` | Architecture Interface | `SailArch` (`step_preserves_lets`), coupled `Occurrence` & `JointHistory`, `ExecPrefix`, `ExecNormalSteps`, `NativePrefix`, `O_P`, `TerminatingOn`, `HitsUnsupported`, plus concrete `XdpMemory` / `EbpfState` / `Rv32State` schemas. |
| `LocalStep.v` | Pillar 1: Local Steps & CFG | `segment_split_iff`, `split_by_leaders_flatten`, `split_by_leaders_preserves_pair` (`MAX_RV32_SEGMENT=16` & `LinkedPair` atomicity), `flat_request_binding_iff` (Flat-L2), `guarded_or_fallback_exact` & `combined_guard_dec_sound` (guarded specialization + lazy fallback), `demand_no_miss_sound` & `demand_compose_sound` (I7 no-miss backward demand). |
| `HashLookup.v` | Concrete Obligation 1 | `ownership_implies_unique`, `write_value_preserves_unique`, `branchless_lookup_exact` (branchless `Ite` + balanced OR matches sequential scan; miss never reads slot 0), `narrow_width_covers`, `narrow_slot_zero_extend_exact` (lossless `w`-bit zero-extension & no 64-bit `values_base + slot*8` wraparound). |
| `SolverBranch.v` | Concrete Obligation 2 | `sat_and_unsat_implies_neg_sat`, `define_const_preserves_sat`, `decide_opt_preserves_invariant`, `decide_opt_unknown_stays_unresolved`, `decide_opt_equals_ref_on_complete_oracle`. |
| `Rv32Reductions.v` | Concrete Obligation 3 | Conditional refinements for all 6 guarded wrappers: `bare_split_exact` (Rule 0), `off_pmp_exact` & `off_pmp_restores_count` (Rule 1 + `same_lets`), `first_pma_exact` (Rule 2, 34-bit non-wraparound), `aligned_guard_exact` (Rules 3–4, `w in {1,2,4,8}`), `first_fragment_exact`, `first_fragment_completes_end_request`, `first_fragment_multi_fragment_exact` (Rule 5, post-write 8-bit `rv32_request_mask` including `w=8 -> 0xff`). |
| `ForwardForest.v` | Pillar 2: Forward Exploration | `cache_reuse_sound` (`Profile` + `same_lets`), `forward_invariants`, `forward_soundness`, `forward_frontier_coverage` (finite-prefix coverage), `forward_no_silent_loss_unsupported`, `forward_fault_leaf_is_concrete_fault`, `forward_completeness_terminal`, `forward_completeness_terminating`. |
| `ObservationDecode.v` | Pillar 3: Decoding & Targets | `scope_ownership_sound` (`ForestScope` / `matching_cases`), `occurrence_index_reconstructs_events`, `decode_order_invariant`, `decode_preserves_parent_prefix`, `sites_widening_overapproximates`, `sites_widening_change_flag_sound` (`changed |= word.definition.is_some()`), `dynamic_indirect_jump_sound`, `targets_collect_conservative`, `unattached_site_has_no_pending_future`. |
| `Stage1Main.v` | Top-Level Composition | `stage1_soundness` (`B_P <= O_P`), `stage1_frontier_coverage` (finite-prefix + `Targets::collect`), `stage1_no_silent_loss_fault_integrity`, `stage1_no_silent_loss_unsupported`, `stage1_completeness` (`Pending=[] -> O_P <= B_P`), `stage1_completeness_terminating`, `stage1_exact_equivalence` (`Pending=[] -> (B_P <-> O_P)`), `stage1_site_local_pending_exclusion`. |

---

## Proof-to-Code Mapping

| Formal Obligation | Rocq Theorem(s) | Corresponding Rust Implementation |
|---|---|---|
| 1. Branchless hash lookup & narrow slot | `HashLookup.ownership_implies_unique`, `branchless_lookup_exact`, `narrow_slot_zero_extend_exact` | `src/whole_model/xdp/map.rs` (`hash_ownership`, narrow `w`-bit `slot_w` zero-extended to 64 bits, balanced OR + linear `Ite`) |
| 2. Unidirectional `Arrival::decide` | `SolverBranch.decide_opt_preserves_invariant`, `decide_opt_unknown_stays_unresolved`, `decide_opt_equals_ref_on_complete_oracle` | `src/whole_model/xdp/runtime.rs`, `src/whole_model/xdp.rs` (`Arrival::decide` `sat: bool` short-circuit) |
| 3. Six guarded RV32 wrappers | `Rv32Reductions.bare_split_exact`, `off_pmp_exact`, `off_pmp_restores_count`, `first_pma_exact`, `aligned_guard_exact`, `first_fragment_exact`, `first_fragment_completes_end_request`, `first_fragment_multi_fragment_exact` | `src/whole_model/rv32/reductions.rs` (Rules 0–5 including `zsailspan_first_fragment` & `rv32_request_mask`), `src/whole_model/rv32/tests.rs` (`zero_fragment_matches_upstream`) |
| 4. Guarded RV32 block specialization + lazy arrival-time fallback | `LocalStep.guarded_or_fallback_exact`, `combined_guard_dec_sound`; directly wired into `ForwardForest.local_step` | `src/whole_model/local_native/compile.rs`, `src/whole_model/inference/local.rs` (`Bodies.fallback`, `used_fallback`), `src/whole_model/inference/local/blocks.rs` (`aligned_regs`, `clean_dirty_mask`, `has_parent`) |
| 5. Sequential CFG leader splitting (`MAX_RV32_SEGMENT = 16`) | `LocalStep.segment_split_iff`, `split_by_leaders_flatten`, `split_by_leaders_preserves_pair` | `src/whole_model/inference/graph.rs` (`MAX_RV32_SEGMENT = 16`, `LinkedPair` / `zero_helper_calls` atomicity) |
| 6. `sites::register` widening + `definition` drop & indirect jump validation | `ObservationDecode.sites_widening_overapproximates`, `sites_widening_change_flag_sound`, `dynamic_indirect_jump_sound` | `src/whole_model/inference/sites.rs` (`MAX_EXACT_PER_EDGE = 8`, `changed |= word.definition.is_some()`), `src/whole_model/inference/history.rs` (`exit.target == None` post-arrival `xdp_pc` check) |
| Pillar 1: Flat-L2 & I7 Demand | `LocalStep.flat_request_binding_iff`, `demand_no_miss_sound`, `demand_compose_sound` | `src/whole_model/local_native/replay.rs`, `src/whole_model/xdp/runtime.rs`, `src/whole_model/inference/demand.rs` |
| Pillar 2: Cache Reuse, Frontier Coverage & No Silent Loss | `ForwardForest.cache_reuse_sound`, `forward_soundness`, `forward_frontier_coverage`, `forward_no_silent_loss_unsupported`, `forward_fault_leaf_is_concrete_fault`, `forward_completeness_terminal` | `src/whole_model/inference/forward.rs`, `src/whole_model/inference/local.rs`, `src/whole_model/inference/local/blocks.rs` |
| Pillar 3: Forest Scope, Decoding & Conservative Targets | `ObservationDecode.scope_ownership_sound`, `occurrence_index_reconstructs_events`, `decode_order_invariant`, `decode_preserves_parent_prefix`, `targets_collect_conservative` | `src/whole_model/inference/forest.rs`, `src/whole_model/inference/history.rs`, `src/whole_model/inference/targets.rs` |

---

## Honest TCB Boundary (Reviewer Audit Table)

This proof suite explicitly distinguishes what is kernel-checked in Rocq 9.2 from what is covered by Rust regression tests or belongs to the unmechanized Trusted Computing Base (TCB):

| Layer | Status | Scope & Notes |
|---|---|---|
| **Model-Level Stage 1 Soundness, Frontier Coverage, No Silent Loss & Completeness** | **Mechanized in Rocq 9.2** | `SailStep` through `Stage1Main`: 44 audited theorems, `Closed under the global context`, zero `Admitted`, zero custom axioms. Backward completeness (`O_P <= B_P`) is derived from finite-prefix frontier coverage under `exp_work = [] /\ exp_pending = []` (with explicit `TerminatingOn u` bounded-termination specialization), never assumed directly. |
| **Six Concrete Local Obligations** | **Mechanized in Rocq 9.2** | Exact mathematical refinements for hash lookup + narrow slot (`HashLookup.v`), unidirectional `Arrival::decide` (`SolverBranch.v`), all 6 guarded RV32 reductions including post-write 8-bit `request_mask` (`Rv32Reductions.v`), guarded specialization + lazy fallback (`LocalStep.v` -> `ForwardForest.v`), leader splitting + `LinkedPair` atomicity (`LocalStep.v`), and `sites::register` widening + `definition`-drop flag + dynamic indirect jump validation (`ObservationDecode.v`). |
| **Rust Implementation Cross-Checks** | **Tested (232/232 Cargo release tests + 39/39 benchmark pairs)** | Includes `zero_fragment_matches_upstream` (verifying post-write `zrv32_request_mask` against upstream Sail, including `w=8 -> 0xff`), `specialized_block_falls_back_on_misaligned_sp`, `sites` bounds/widening tests, and full 39-pair open symbolic corpus (27 `Equivalent` + 12 `Different` tree-comparison verdicts, `pending=0, faults=0, unclassified=0, obligations=0, complete=true`). |
| **Pinned Sail / Jib IR <-> `SailArch`** | **TCB (Not Mechanized)** | Extraction from upstream Sail definitions to Jib IR (`model/ebpf-typed-xdp.ir` retaining its platform bridge/patch; RV32 with `rv32-mcu.patch` removed while retaining platform adapter/bridge and Rust reductions; `ebpf-environment.sail` and `xdp-hash.sail` remain in `model/upstream/` detached from the rebuild chain) is outside the Rocq kernel. |
| **Isla / Z3 SMT Solver & Rust Extractor/Replay** | **TCB (Not Mechanized)** | Correctness of `isla-lib` symbolic execution, Z3 `SAT`/`UNSAT` responses, and fidelity of Rust data structures (`forward.rs`, `local.rs`, `sites.rs`, `map.rs`, `reductions.rs`) to their Rocq models are outside the Rocq kernel (mitigated by the 232 Rust tests and guarded single-step fallback). |
| **External `TrustedOuterExits` & Stage 2** | **Out of Scope / TCB** | External harness/exit contracts (`TrustedOuterExits`) and Stage 2 cross-program equivalence comparison (`tree_verification`, non-short loops, representative packet length, tail-padding elimination) are explicitly deferred from this Stage 1 package. |

---

## Explicit Reviewer Notes on Two Route-B Engineering Mechanisms

1. **Lazy Arrival-Time Single-Step Fallback (`#4`)**: Rather than assuming block-entry preconditions (`aligned_regs`, `clean_dirty_mask`, `has_parent`, `Profile`, `same_lets`) always hold globally, `LocalStep.dispatch_guarded_or_fallback` explicitly dispatches to the unspecialized single-step fallback whenever the arrival check fails or is undecided, and `ForwardForest.local_step` uses this exact dispatcher at every exploration step.
2. **Sequential Leader Refinement (`#5`, `MAX_RV32_SEGMENT = 16`)**: Splitting long straight-line RV32 basic blocks into segments of at most 16 instructions is proven observationally neutral (`LocalStep.segment_split_iff`), and `LocalStep.split_by_leaders_preserves_pair` proves that prohibiting leader placement on the second instruction of any `LinkedPair` / `zero_helper_calls` pair preserves pair atomicity.
