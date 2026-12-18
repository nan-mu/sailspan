# Sailspan Stage 1 Formal Proof Suite (Rocq 9.2)

The suite proves conditional correctness of single-program exploration. For a legal input, every decoded terminal history has a concrete execution in the model. Every finite execution prefix is accounted for by a node, a leaf, work still to do, or a pending frontier. When both work and pending are empty, the terminal histories coincide (`B_P <-> O_P`).

The framework requires local refinement, single-step coverage and runtime-trigger contracts. Site-local exclusion also requires a sound CFG. The closed four-step example in `Stage1Main.v` runs hash lookup, an RV32 memory operation, a solver split and a finish in the small `RouteBOp` language. It exercises both terminal actions. The proof does not establish a translation from arbitrary Rust, Sail or Jib programs into this language.

- **Scope**: Stage 1 single-program symbolic inference (`B_P(u)` vs `O_P(u)`). Stage 2 cross-program comparison (`tree_verification`, non-short `in_place_response` loops, representative packet length, and tail-padding elimination) is explicitly out of scope.
- **Dependencies**: Pure **Rocq 9.2 `Stdlib`** (`List`, `Bool`, `Arith`, `NArith`, `ZArith`, `Lia`). Zero external opam packages.
- **Hygiene**: Zero `Admitted`, zero `Abort`, zero custom `Axiom`/`Parameter`/`Conjecture` declarations. Every `Theorem`, `Lemma`, `Corollary`, and `Example` across all 9 modules is automatically enumerated and verified `Closed under the global context`, and every module passes independent kernel verification via `rocq check`.

---

## Quick Verification

```bash
./proof/stage1/check.sh
```

`check.sh` runs inside an isolated `mktemp -d` working directory (zero `.vo`, `.glob`, `.aux`, or `.lia.cache` files in the repository):
1. Greps all `.v` files for forbidden proof-escape commands (`Admitted.`, `admit.`, `Axiom`, `Parameter`, `Conjecture`, `Give_up`, `Abort`).
2. Compiles all 9 proof modules in topological order via `rocq compile`.
3. Runs the independent kernel checker `rocq check` on every compiled `.vo` module.
4. Auto-enumerates **every** `Theorem`, `Lemma`, `Corollary`, and `Example` across all 9 modules and asserts 100% report `Closed under the global context`.
5. Independently verifies the curated `AuditAssumptions.v` checklist.

---

## Module Architecture

```
SailStep.v ──► LocalStep.v ──► ForwardForest.v ──► ObservationDecode.v ──┐
                                      ▲                                   │
HashLookup.v ─────────────────────────┼──► RouteBBridge.v ────────────────┼──► Stage1Main.v
SolverBranch.v ───────────────────────┤                                   │
Rv32Reductions.v ─────────────────────┘                                   │
```

| Module | Pillar / Role | Key Mechanized Results |
|---|---|---|
| `SailStep.v` | Architecture Interface | `SailArch` (`step_preserves_lets`), coupled `Occurrence` & `JointHistory`, `ExecPrefix`, `ExecNormalSteps`, `NativePrefix`, `O_P`, non-vacuous `TerminatingOn` (`terminating_implies_has_terminal`), `HitsUnsupported`, and eBPF/RV32 state schemas. |
| `LocalStep.v` | Pillar 1: Local Steps, CFG & Replay | `segment_split_iff`, exact `MAX_RV32_SEGMENT = 16` threshold splitting with protected-pair deferral (`cut_by_threshold_preserves_pair`, `rv32_cut_segment_bound` proving chunk length `<= 17` under `NoAdjacentProtected`), Flat-L2 symbolic environment binding (`flat_symbolic_binding_iff`), parametric compiled relation reuse (`compiled_relation_reuse_sound`), symbol-renaming continuation reuse genuinely dependent on bijection (`build_renamed_env_agrees`, `continuation_reuse_sound`, plus negative probe `continuation_collision_counterexample`), 3-way dispatch with `tw_has_compiled` & `tw_bindings_present`/`dm_attempted_factor` (`three_way_dispatch_sound`), and I7 backward demand + post-fixpoint loop soundness (`demand_no_miss_sound`, `demand_fixpoint_sound`). |
| `HashLookup.v` | Concrete Obligation 1 | `ownership_implies_unique` (`src/whole_model/maps.rs:93`), `write_value_preserves_unique`, exact pairwise `balanced_orb_iff` (`src/relation.rs:24-37`), model of the hash branch in `xdp/map.rs` (`rust_hash_lookup_exact`: static false-skipping, first-candidate direct slot init, linear `Ite`, `balanced_orb`, narrow `w`-bit zero-extension, 64-bit non-wraparound), and value-address usage trace `HashAccessTrace` proving miss emits `AccessNone` (`rust_hash_lookup_miss_no_slot0_read`). |
| `SolverBranch.v` | Concrete Obligation 2 | Multi-decision checkpointed solver (`SolverCheckpoint`) over decidable boolean formulas (`Env -> bool`), certified equality (`ValueEquality`), exact SSA binding (`define_const_ssa_binds_exact`) and freshness (`define_const_ssa_preserves_inv`), exact Rust early-exit `UNKNOWN` `Arrival::decide` control flow (`decide_opt_step` returning `DecUnresolved cp` immediately on `OracleUnknown`, `decide_opt_step_preserves_inv` with branch-tag fidelity, `decide_opt_step_covers`, `decide_opt_unknown_emits_single_parent`, `decide_opt_equals_ref_complete`, and multi-decision `decide_seq_preserves_inv`). |
| `Rv32Reductions.v` | Concrete Obligation 3 | Rule 0 bare M-mode call-context read+write refinement (`bare_split_context_exact`) under `vaddr <= 2^32 - w` + `bare_split_wrap_counterexample`; Rule 1 pinned-Jib PMP semantics (`sys_pmp_count = 0` unconditionally allows all privileges: `zero_pmp_user_allows`, 3-way `PmpNoMatch \| PmpPartialMatch \| PmpFullMatch`: `off_pmp_exact`) + structural `Rv32Lets` scoped `replace_pmp_count` restoration (`off_pmp_restores_lets`, `reductions.rs:264-272, 405-422`); Rule 2 34-bit PMA coverage (`first_pma_exact`); Rules 3–4 alignment & pinned-Jib `MagResult` (`MagOk CannotSplit 0`, `aligned_mag_exact`, `mag_aligned_4_eq_8`); Rule 5 arbitrary-length fragment sequence with real little-endian byte assembly (`insert_fragment_bytes`), truncated store commit `req_data mod 2^(8*w)` (`first_fragment_list_and_end_request_exact`, `store_1byte_truncates`), and little-endian commit encoder `encode_le_bytes`. |
| `ForwardForest.v` | Pillar 2: Forward Exploration | Wired to 3-way `ThreeWayDispatcher`, 6-reason cause-witnessed `PendingReason` (`PendingUnknown`, `PendingUnsupported`, `PendingBudget`, `PendingTimeout`, `PendingUnresolvedPC`, `PendingNoRelation`) with typed defer constructors (`StepDeferBudget`, `StepDeferTimeout`, `StepDeferUnresolvedPC`) relative to `RuntimeOracle`, `forward_soundness`, `forward_pending_cause_sound`, `forward_frontier_coverage`, anti-counterexample `forward_unsupported_root_must_emit_pending`, `forward_fault_leaf_is_concrete_fault`, `forward_unsupported_never_fault_leaf`, and `forward_completeness_terminal` / `forward_completeness_terminating`. |
| `ObservationDecode.v` | Pillar 3. Decoding and site analysis | Unique-leaf matching, occurrence indexing, order-independent decoding, canonical cell maps, sequence coverage, per-edge termination, dynamic migration and per-group target coverage. |
| `RouteBBridge.v` | Concrete explorer and witness | The dispatcher uses the hash and RV32 refinements. The bridge carries the restored PMP environment and the request state into the successor. The explorer forces solver dispatch on resolved satisfiable branches, reports missing relations and allocates fresh IDs. |
| `Stage1Main.v` | Top-Level Composition | Part I: parameterized Stage 1 soundness, pending cause integrity, frontier coverage, no-silent-loss, completeness, exact equivalence, and site-local pending exclusion. Part II: concrete `RouteBRun` theorems (`route_b_stage1_soundness`, `route_b_stage1_exact_equivalence`, `route_b_stage1_frontier_coverage`, `route_b_stage1_unique_ids`, and the closed parameter-free `route_b_stage1_concrete_4step_exact_equivalence`). |

---

## State across operations

### RV32 requests

`request_post` relates consecutive states after a normal memory step. Both `rb_request_post` and the guarded `rb_fast_request_post` establish it. A failure sets the kind to `ReqUnsupported`, records the abort and preserves the entire memory function. A successful end leaves the request registers unchanged, following `model/upstream/rv32-memory.sail` lines 16–19 and 52–67.

`rb_aborted_request_cannot_recommit` composes those postconditions for two operations with no intervening request initialization. The regression `rb_rejects_stale_store` first assembles bytes 1, 2, 3, 4 at address 4096 with an incorrect expected value. Retrying with no fragments and the correct value 67305985 still aborts on both paths. The model starts with a supplied request and does not verify the caller's full begin/end protocol.

The specialized PMP path must restore the lets it threads into the successor. The refinement proof uses `off_pmp_restores_lets` for that property. A direct structural proof of restoration would also suffice.

### Site registration

Rust stores cells in a `BTreeMap<Cell, Word>`. The model uses natural numbers for ordered cell identifiers and optional definition identifiers. `normalize_cells` sorts and deduplicates by key while preserving first-match lookup. This convention resolves malformed lists at the model boundary. Rust maps already have unique keys.

* `edge_arrival_extensional` makes the result and change flag depend only on lookups. `edge_arrival_unchanged` proves that a false flag leaves the entire edge entry unchanged.
* `edge_budget_counts_distinct_entries` relates the hit counter to distinct ordinary states and feedback identities. After eight retained entries, the next arrival starts widening even if it repeats an earlier input.
* `run_edge_arrivals_sound_and_preserves_inv` proves canonicality and coverage over finite arrival sequences given well-formed spans and a bounded tail mask. `edge_record_arrival_terminates_step` and `edge_lex_well_founded` rule out infinitely many changing updates on one edge. Computing the mask from Rust's leading-zero count and scheduling the global queue remain outside the proof.

### Solver bindings

`define_const_ssa` accepts a comparator packaged with a proof that it returns true exactly for equal values. `define_const_ssa_binds_exact` characterizes satisfying environments. `reject_constant_true_equality` rules out the constant-true comparator for booleans. Freshness still requires the previous formula and right-hand side to depend only on earlier symbols.

---

## Proof-to-Code Mapping

| Formal Component | Rocq Theorem(s) | Corresponding Rust / Model File(s) |
|---|---|---|
| 1. Branchless hash lookup & balanced OR | `HashLookup.ownership_implies_unique`, `balanced_orb_iff`, `rust_hash_lookup_exact`, `rust_hash_lookup_miss_no_slot0_read` | `src/whole_model/maps.rs:93`, `src/whole_model/xdp/map.rs`, `src/relation.rs:24-37` |
| 2. Unidirectional `Arrival::decide` & early-exit `UNKNOWN` | `SolverBranch.define_const_ssa_binds_exact`, `define_const_ssa_preserves_inv`, `decide_opt_step_preserves_inv`, `decide_opt_step_covers`, `decide_opt_unknown_emits_single_parent`, `decide_seq_preserves_inv` | `src/whole_model/xdp/runtime.rs:28-57`, `src/whole_model/xdp.rs`, `src/whole_model/local_native.rs:856-869` |
| 3. Six guarded RV32 wrappers | `Rv32Reductions.bare_split_context_exact`, `off_pmp_exact`, `zero_pmp_user_allows`, `off_pmp_restores_lets`, `first_pma_exact`, `aligned_guard_exact`, `aligned_mag_exact`, `mag_aligned_4_eq_8`, `first_fragment_list_and_end_request_exact`, `store_1byte_truncates`, `rb_aborted_request_cannot_recommit` | `src/whole_model/rv32/reductions.rs`, `src/whole_model/rv32/reductions/tests.rs`, `model/rv32-xdp.ir`, `model/upstream/rv32-memory.sail` |
| 4. 3-way dispatch & parametric / renamed continuation replay | `LocalStep.compiled_relation_reuse_sound`, `continuation_reuse_sound`, `continuation_collision_counterexample`, `three_way_dispatch_sound` | `src/whole_model/local.rs:353-410, 629-644, 701-707`, `src/whole_model/local/blocks.rs`, `src/whole_model/local_native.rs`, `src/whole_model/continuation.rs` |
| 5. CFG leader threshold splitting (`MAX_RV32_SEGMENT = 16`) | `LocalStep.segment_split_iff`, `cut_by_threshold_preserves_pair`, `rv32_cut_segment_bound` | `src/whole_model/inference/graph.rs:138-159` |
| 6. `sites::register` `Span` widening + per-edge budget, `matching_cases`, dynamic migration & `Targets::collect` | `ObservationDecode.matching_cases_exact`, `span_widen_encloses`, `widen_cells_overapproximates`, `widen_cells_changed_false_exact`, `widen_cells_measure_decreases`, `edge_arrival_extensional`, `run_edge_arrivals_sound_and_preserves_inv`, `edge_record_arrival_terminates_step`, `dynamic_migration_sound`, `targets_collect_per_group_sound` | `src/whole_model/inference/sites.rs:756-843`, `src/whole_model/inference/sites/bounds.rs:10-95`, `src/whole_model/observation.rs:50-59`, `src/whole_model/inference/history.rs:28-35, 64-111`, `src/whole_model/inference/advance.rs:127-131`, `src/whole_model/observation/frontier.rs:24-97` |
| Pillar 1: Flat-L2 & I7 Demand | `LocalStep.flat_symbolic_binding_iff`, `demand_no_miss_sound`, `demand_fixpoint_sound` | `src/whole_model/local_native/replay.rs`, `src/whole_model/xdp/runtime.rs`, `src/whole_model/inference/demand.rs:251-316` |
| Pillar 2: Forward Exploration & Cause-Witnessed Pending | `ForwardForest.forward_soundness`, `forward_pending_cause_sound`, `forward_frontier_coverage`, `forward_unsupported_root_must_emit_pending`, `forward_fault_leaf_is_concrete_fault`, `forward_completeness_terminal` | `src/whole_model/forward.rs`, `src/whole_model/inference.rs`, `src/whole_model/inference/advance.rs`, `src/whole_model/local/step.rs` |

---

## Honest TCB Boundary & Explicit Modeling Scope

| Layer | Status | Scope & Notes |
|---|---|---|
| **Parameterized Stage 1 Framework + Concrete `RouteBRun` Instantiation** | **Mechanized in Rocq 9.2** | All 9 modules compile and pass `rocq check`; 100% of `Theorem`/`Lemma`/`Corollary`/`Example` declarations report `Closed under the global context`. In `RouteBRun`, `RBStepSingleNormal` rejects `OpBranch` (`route_b_branch_must_use_solver`), `RBStepNoRelation` emits `PendingNoRelation` (`route_b_no_relation_emits_pending`), specialized dispatch uses `HashLookup` + `Rv32Reductions` (while fallback dispatch remains valid when fast guards fail), and `route_b_stage1_concrete_4step_exact_equivalence` provides a closed, parameter-free, constructive 4-step witness using `demo_sat_oracle`. |
| **Local obligations** | **Model-level proofs** | The table above identifies the reference algorithms and their Rust counterparts. Solver dispatch, hash lookup and RV32 memory refinement enter the concrete example. Other results, including site registration and CFG partitioning, have separate hypotheses and proofs. |
| **Rule 0 32-Bit Non-Wraparound Side Condition** | **Mechanized + Rust-Guarded & Tested** | `Rv32Reductions.bare_split_context_exact` requires `vaddr <= 2^32 - w` (`bare_split_wrap_counterexample` witnesses divergence at `0xffffffff, w = 2`). `src/whole_model/rv32/reductions.rs`'s `bare()` enforces `addr <= (1u64 << 32) - n` (concrete or Z3 `Bvugt` UNSAT), cross-checked by `bare_wraps_across_top_falls_back` in `src/whole_model/rv32/reductions/tests.rs`. |
| **Contract Boundaries Within Models** | **Explicitly Scoped** | `ForwardForest` pending cause integrity is relative to the external `RuntimeOracle` trigger predicates; `SolverBranch` models Rust `Err` returns as retained parent checkpoints; `demand_fixpoint_sound` proves soundness of any post-fixpoint (not Rust's worklist solver in `demand.rs:251-316`); `targets_collect_per_group_sound` proves multi-step coverage given a `GroupClassification` witness (not Rust's DFS loop in `frontier.rs:61-95`); `rv32_cut_segment_bound` (`<= 17`) is conditional on `NoAdjacentProtected`; `edge_record_arrival` models a single `(pc, from)` edge's deduplication, feedback-identity, and 8->9 widening transitions (not Rust's full multi-edge `VecDeque` worklist over all CFG edges in `sites.rs:756-850`); `dynamic_migration_sound` relies on explicit compiled-exit (`Hcompiled`) and post-step (`Hpost`) PC contracts discharged by `valid_migration_step`. |
| **Pinned Sail / Jib IR <-> `SailArch` & `RouteBState`** | **TCB (Not Mechanized)** | Extraction from upstream Sail to Jib IR (`model/ebpf-typed-xdp.ir` retaining its platform bridge/patch; RV32 with `rv32-mcu.patch` removed while retaining platform adapter/bridge and Rust reductions; `ebpf-environment.sail` and `xdp-hash.sail` remain in `model/upstream/` detached from the rebuild chain) and fidelity of `RouteBState` to full RV32/eBPF ISA states are outside the Rocq kernel. |
| **Isla / Z3 SMT Solver & Rust-to-Rocq Fidelity** | **TCB (Not Mechanized)** | Soundness of `isla-lib`, Z3 `SAT`/`UNSAT`, and faithful Rust implementation of the modeled data structures and algorithms are outside the Rocq kernel. |
| **External `TrustedOuterExits` & Stage 2** | **Out of Scope / TCB** | External harness contracts (`TrustedOuterExits`) and Stage 2 cross-program comparison (`tree_verification`, non-short loops, representative packet length, tail-padding elimination) are explicitly excluded from this Stage 1 package. |
