# Sailspan Stage 1 Formal Proof Suite (Rocq 9.2)

Mechanized soundness, finite-prefix frontier coverage, cause-witnessed no-silent-loss, and backward completeness proofs for **Stage 1 (Single-Program Inference)** of Sailspan under the zero-`rv32-mcu.patch` Route-B architecture.

**Precise Claim Statement**:
> Under explicit local-refinement, single-step expansion-coverage, trusted runtime-trigger (`RuntimeOracle`), and single-step CFG soundness contracts, this Rocq 9.2 suite mechanically proves soundness (`B_P <= O_P`), cause-witnessed pending integrity, finite-prefix frontier coverage, and conditional backward completeness (`O_P <= B_P` when `exp_work = [] /\ exp_pending = []`) for the parameterized Stage 1 symbolic exploration framework; mechanizes the core mathematical and algorithmic properties of Sailspan's six Route-B optimizations/reductions (including permanent negative regression probes); and instantiates the top-level theorems over a concrete `RouteBRun` explorer (`RouteBBridge`) that forces `SolverBranch.decide_opt_step` on branches, `HashLookup` + all six `Rv32Reductions` rules on local steps, strictly unique fresh node IDs (`NoDup`), and includes a non-vacuous 4-step executable witness (`route_b_stage1_concrete_4step_exact_equivalence`).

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
| `HashLookup.v` | Concrete Obligation 1 | `ownership_implies_unique` (`src/whole_model/maps.rs:93`), `write_value_preserves_unique`, exact pairwise `balanced_orb_iff` (`src/relation.rs:24-37`), full Rust `xdp/map.rs` pipeline (`rust_hash_lookup_exact`: static false-skipping, first-candidate direct slot init, linear `Ite`, `balanced_orb`, narrow `w`-bit zero-extension, 64-bit non-wraparound), and value-address usage trace `HashAccessTrace` proving miss emits `AccessNone` (`rust_hash_lookup_miss_no_slot0_read`). |
| `SolverBranch.v` | Concrete Obligation 2 | Multi-decision checkpointed solver (`SolverCheckpoint`), SSA freshness (`define_const_ssa_preserves_inv`), exact Rust early-exit `UNKNOWN` `Arrival::decide` control flow (`decide_opt_step` returning `DecUnresolved cp` immediately on `OracleUnknown`, `decide_opt_step_preserves_inv` with branch-tag fidelity, `decide_opt_step_covers`, `decide_opt_unknown_emits_single_parent`, `decide_opt_equals_ref_complete`, and multi-decision `decide_seq_preserves_inv`). |
| `Rv32Reductions.v` | Concrete Obligation 3 | Rule 0 bare M-mode call-context read+write refinement (`bare_split_context_exact`) under `vaddr <= 2^32 - w` + `bare_split_wrap_counterexample`; Rule 1 pinned-Jib PMP semantics (`sys_pmp_count = 0` unconditionally allows all privileges: `zero_pmp_user_allows`, 3-way `PmpNoMatch \| PmpPartialMatch \| PmpFullMatch`: `off_pmp_exact`) + structural `Rv32Lets` scoped `replace_pmp_count` restoration (`off_pmp_restores_lets`, `reductions.rs:264-272, 405-422`); Rule 2 34-bit PMA coverage (`first_pma_exact`); Rules 3–4 alignment & pinned-Jib `MagResult` (`MagOk CannotSplit 0`, `aligned_mag_exact`, `mag_aligned_4_eq_8`); Rule 5 arbitrary-length fragment sequence with real little-endian byte assembly (`insert_fragment_bytes`) and truncated store commit `req_data mod 2^(8*w)` (`first_fragment_list_and_end_request_exact`, `store_1byte_truncates`). |
| `ForwardForest.v` | Pillar 2: Forward Exploration | Wired to 3-way `ThreeWayDispatcher`, 6-reason cause-witnessed `PendingReason` (`PendingUnknown`, `PendingUnsupported`, `PendingBudget`, `PendingTimeout`, `PendingUnresolvedPC`, `PendingNoRelation`) with typed defer constructors (`StepDeferBudget`, `StepDeferTimeout`, `StepDeferUnresolvedPC`) relative to `RuntimeOracle`, `forward_soundness`, `forward_pending_cause_sound`, `forward_frontier_coverage`, anti-counterexample `forward_unsupported_root_must_emit_pending`, `forward_fault_leaf_is_concrete_fault`, `forward_unsupported_never_fault_leaf`, and `forward_completeness_terminal` / `forward_completeness_terminating`. |
| `ObservationDecode.v` | Pillar 3: Decoding, `Span` Widening & Targets | Exact `ObservationTree::matching_cases` (`matching_cases_exact`, `matching_cases_rejects_foreign_and_ambiguous`), occurrence indexing & leaf-order-invariant decoding `B_P`, real `Span` (`u128` interval + threshold widening `span_widen_encloses`), `widen_cells` (`widen_cells_overapproximates`, `widen_cells_changed_false_exact`, `widen_cells_measure_decreases`), per-edge `MAX_EXACT_PER_EDGE = 8` arrival state machine (`edge_record_arrival_covers`, `edge_record_arrival_terminates_step`), exact dynamic migration validation with top-level `edge_target = Some target`, execution-derived history preservation (`dynamic_migration_sound`, plus negative regressions `migration_rejects_none_target`, `migration_rejects_wrong_target`, `migration_rejects_half_present_factor`), and per-pending-group `Targets::collect` proved by induction from `SingleStepCfgSound` (`targets_collect_per_group_sound`). |
| `RouteBBridge.v` | Concrete Route-B Explorer & Witness | Concrete `route_b_arch`, concrete `route_b_dispatcher` threading `env_lets env_after` into post-state (`rb_fast_step_refines_ref` depending on `HashLookup` + all 6 rules of `Rv32Reductions` including `off_pmp_restores_lets`), concrete `RouteBExplorerStep` / `RouteBRun` forcing `SolverBranch.decide_opt_step` on branches with tag-determined next PCs and strictly unique fresh node IDs (`route_b_run_to_forward_run`, `route_b_run_unique_ids`), plus concrete non-vacuous 4-step witness `route_b_concrete_4step_witness`. |
| `Stage1Main.v` | Top-Level Composition | Part I: parameterized Stage 1 soundness, pending cause integrity, frontier coverage, no-silent-loss, completeness, exact equivalence, and site-local pending exclusion. Part II: concrete `RouteBRun` theorems (`route_b_stage1_soundness`, `route_b_stage1_exact_equivalence`, `route_b_stage1_frontier_coverage`, `route_b_stage1_unique_ids`, `route_b_stage1_concrete_4step_exact_equivalence`) that fail compilation if any of `HashLookup`, `SolverBranch`, or `Rv32Reductions` is ablated. |

---

## Proof-to-Code Mapping

| Formal Component | Rocq Theorem(s) | Corresponding Rust / Model File(s) |
|---|---|---|
| 1. Branchless hash lookup & balanced OR | `HashLookup.ownership_implies_unique`, `balanced_orb_iff`, `rust_hash_lookup_exact`, `rust_hash_lookup_miss_no_slot0_read` | `src/whole_model/maps.rs:93`, `src/whole_model/xdp/map.rs`, `src/relation.rs:24-37` |
| 2. Unidirectional `Arrival::decide` & early-exit `UNKNOWN` | `SolverBranch.define_const_ssa_preserves_inv`, `decide_opt_step_preserves_inv`, `decide_opt_step_covers`, `decide_opt_unknown_emits_single_parent`, `decide_seq_preserves_inv` | `src/whole_model/xdp/runtime.rs:28-57`, `src/whole_model/xdp.rs`, `src/whole_model/local_native.rs:856-869` |
| 3. Six guarded RV32 wrappers | `Rv32Reductions.bare_split_context_exact`, `off_pmp_exact`, `zero_pmp_user_allows`, `off_pmp_restores_lets`, `first_pma_exact`, `aligned_guard_exact`, `aligned_mag_exact`, `mag_aligned_4_eq_8`, `first_fragment_list_and_end_request_exact`, `store_1byte_truncates` | `src/whole_model/rv32/reductions.rs`, `src/whole_model/rv32/reductions/tests.rs`, `model/rv32-xdp.ir`, `model/upstream/rv32-memory.sail` |
| 4. 3-way dispatch & parametric / renamed continuation replay | `LocalStep.compiled_relation_reuse_sound`, `continuation_reuse_sound`, `continuation_collision_counterexample`, `three_way_dispatch_sound` | `src/whole_model/local.rs:353-410, 629-644, 701-707`, `src/whole_model/local/blocks.rs`, `src/whole_model/local_native.rs`, `src/whole_model/continuation.rs` |
| 5. CFG leader threshold splitting (`MAX_RV32_SEGMENT = 16`) | `LocalStep.segment_split_iff`, `cut_by_threshold_preserves_pair`, `rv32_cut_segment_bound` | `src/whole_model/inference/graph.rs:138-159` |
| 6. `sites::register` `Span` widening + per-edge budget, `matching_cases`, dynamic migration & `Targets::collect` | `ObservationDecode.matching_cases_exact`, `span_widen_encloses`, `widen_cells_overapproximates`, `widen_cells_changed_false_exact`, `widen_cells_measure_decreases`, `edge_record_arrival_covers`, `edge_record_arrival_terminates_step`, `dynamic_migration_sound`, `targets_collect_per_group_sound` | `src/whole_model/inference/sites.rs:756-843`, `src/whole_model/inference/sites/bounds.rs:10-95`, `src/whole_model/observation.rs:50-59`, `src/whole_model/inference/history.rs:28-35, 64-111`, `src/whole_model/inference/advance.rs:127-131`, `src/whole_model/observation/frontier.rs:24-97` |
| Pillar 1: Flat-L2 & I7 Demand | `LocalStep.flat_symbolic_binding_iff`, `demand_no_miss_sound`, `demand_fixpoint_sound` | `src/whole_model/local_native/replay.rs`, `src/whole_model/xdp/runtime.rs`, `src/whole_model/inference/demand.rs:251-316` |
| Pillar 2: Forward Exploration & Cause-Witnessed Pending | `ForwardForest.forward_soundness`, `forward_pending_cause_sound`, `forward_frontier_coverage`, `forward_unsupported_root_must_emit_pending`, `forward_fault_leaf_is_concrete_fault`, `forward_completeness_terminal` | `src/whole_model/forward.rs`, `src/whole_model/inference.rs`, `src/whole_model/inference/advance.rs`, `src/whole_model/local/step.rs` |

---

## Honest TCB Boundary & Explicit Modeling Scope

| Layer | Status | Scope & Notes |
|---|---|---|
| **Parameterized Stage 1 Framework + Concrete `RouteBRun` Instantiation** | **Mechanized in Rocq 9.2** | All 9 modules compile and pass `rocq check`; 100% of `Theorem`/`Lemma`/`Corollary`/`Example` declarations report `Closed under the global context`. Ablating any of `HashLookup`, `SolverBranch`, or `Rv32Reductions` breaks `RouteBBridge` and all concrete end-to-end theorems in `Stage1Main` Part II. `route_b_stage1_concrete_4step_exact_equivalence` witnesses non-vacuous end-to-end execution. |
| **Six Concrete Local Obligations (Model Level)** | **Mechanized in Rocq 9.2** | Faithfully models balanced OR + first-candidate hash lookup + value-address trace, exact Rust early-exit `UNKNOWN` `Arrival::decide`, all 6 RV32 wrappers (aligned with pinned Jib PMP `count=0` / 3-way match, `MagOk CannotSplit 0`, and `truncate(..., 8*w)` store commit), 3-way dispatch with `bindings`/`attempted_factor`, renaming-dependent continuation reuse, `MAX_RV32_SEGMENT = 16` threshold (`<= 17` under `NoAdjacentProtected`), `Span` widening + per-edge `MAX_EXACT_PER_EDGE = 8` state machine, unique-leaf `matching_cases`, dynamic migration (with top-level `edge_target = Some target` and execution-derived history), and per-group `Targets::collect`. |
| **Rule 0 32-Bit Non-Wraparound Side Condition** | **Mechanized + Rust-Guarded & Tested** | `Rv32Reductions.bare_split_context_exact` requires `vaddr <= 2^32 - w` (`bare_split_wrap_counterexample` witnesses divergence at `0xffffffff, w = 2`). `src/whole_model/rv32/reductions.rs`'s `bare()` enforces `addr <= (1u64 << 32) - n` (concrete or Z3 `Bvugt` UNSAT), cross-checked by `bare_wraps_across_top_falls_back` in `src/whole_model/rv32/reductions/tests.rs`. |
| **Contract Boundaries Within Models** | **Explicitly Scoped** | `ForwardForest` pending cause integrity is relative to the external `RuntimeOracle` trigger predicates; `demand_fixpoint_sound` proves soundness of any post-fixpoint (not Rust's worklist solver in `demand.rs:251-316`); `targets_collect_per_group_sound` proves multi-step coverage given a `GroupClassification` witness (not Rust's DFS loop in `frontier.rs:61-95`); `rv32_cut_segment_bound` (`<= 17`) is conditional on `NoAdjacentProtected`; `edge_record_arrival` models per-edge budget/widening transitions (not full multi-edge `sites::register` feedback-identity worklist). |
| **Pinned Sail / Jib IR <-> `SailArch` & `RouteBState`** | **TCB (Not Mechanized)** | Extraction from upstream Sail to Jib IR (`model/ebpf-typed-xdp.ir` retaining its platform bridge/patch; RV32 with `rv32-mcu.patch` removed while retaining platform adapter/bridge and Rust reductions; `ebpf-environment.sail` and `xdp-hash.sail` remain in `model/upstream/` detached from the rebuild chain) and fidelity of `RouteBState` to full RV32/eBPF ISA states are outside the Rocq kernel. |
| **Isla / Z3 SMT Solver & Rust-to-Rocq Fidelity** | **TCB (Not Mechanized)** | Soundness of `isla-lib`, Z3 `SAT`/`UNSAT`, and faithful Rust implementation of the modeled data structures and algorithms are outside the Rocq kernel. |
| **External `TrustedOuterExits` & Stage 2** | **Out of Scope / TCB** | External harness contracts (`TrustedOuterExits`) and Stage 2 cross-program comparison (`tree_verification`, non-short loops, representative packet length, tail-padding elimination) are explicitly excluded from this Stage 1 package. |
