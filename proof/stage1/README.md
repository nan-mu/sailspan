# Sailspan Stage 1 Formal Proof Suite (Rocq 9.2)

Mechanized soundness, finite-prefix frontier coverage, cause-witnessed no-silent-loss, and backward completeness proofs for **Stage 1 (Single-Program Inference)** of Sailspan under the zero-`rv32-mcu.patch` Route-B architecture.

**Precise Claim Statement**:
> Under explicit local refinement, single-step expansion coverage, and single-step CFG soundness contracts, this Rocq 9.2 suite mechanically proves soundness (`B_P <= O_P`), cause-witnessed pending integrity, finite-prefix frontier coverage, and conditional backward completeness (`O_P <= B_P` when `exp_work = [] /\ exp_pending = []`) for the parameterized Stage 1 symbolic exploration framework; independently mechanizes the core mathematical properties of Sailspan's six Route-B optimizations/reductions; and instantiates the top-level theorems on a concrete Route-B RV32+XDP machine (`RouteBBridge`) whose local template soundness and symbolic branch expansion depend directly on `HashLookup`, `SolverBranch`, and all six rules of `Rv32Reductions`.

- **Scope**: Stage 1 single-program symbolic inference (`B_P(u)` vs `O_P(u)`). Stage 2 cross-program comparison (`tree_verification`, non-short `in_place_response` loops, representative packet length, and tail-padding elimination) is explicitly out of scope.
- **Dependencies**: Pure **Rocq 9.2 `Stdlib`** (`List`, `Bool`, `Arith`, `NArith`, `ZArith`, `Lia`). Zero external opam packages.
- **Hygiene**: Zero `Admitted`, zero `Abort`, zero custom `Axiom`/`Parameter`/`Conjecture` declarations. Every `Theorem`, `Lemma`, and `Corollary` across all 9 modules is automatically enumerated and verified `Closed under the global context`, and every module passes independent kernel verification via `rocq check`.

---

## Quick Verification

```bash
./proof/stage1/check.sh
```

`check.sh` runs entirely inside an isolated `mktemp -d` working directory (so no `.vo`, `.glob`, `.aux`, or `.lia.cache` files ever touch the repository):
1. Greps all `.v` files for forbidden proof-escape commands (`Admitted.`, `admit.`, `Axiom`, `Parameter`, `Conjecture`, `Give_up`, `Abort`).
2. Compiles all 9 proof modules in topological order via `rocq compile`.
3. Runs the independent kernel checker `rocq check` on every compiled `.vo` module.
4. Auto-enumerates **every** `Theorem`, `Lemma`, and `Corollary` across all 9 modules and asserts 100% report `Closed under the global context`.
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
| `LocalStep.v` | Pillar 1: Local Steps, CFG & Replay | `segment_split_iff`, exact `MAX_RV32_SEGMENT = 16` threshold splitting with pair deferral (`cut_by_threshold_preserves_pair`, `rv32_cut_segment_bound` proving chunk length `<= 17` under non-adjacent protected pairs), Flat-L2 symbolic environment binding (`flat_symbolic_binding_iff`), parametric compiled relation reuse (`compiled_relation_reuse_sound`), renamed continuation reuse (`continuation_reuse_sound`), 3-way dispatch (`three_way_dispatch_sound`: `Specialized \| Fallback \| Unresolved`), and I7 backward demand + loop fixpoint soundness (`demand_no_miss_sound`, `demand_fixpoint_sound`). |
| `HashLookup.v` | Concrete Obligation 1 | `ownership_implies_unique`, `write_value_preserves_unique`, exact pairwise `balanced_orb_iff` (`src/relation.rs:24-37`), full Rust `xdp/map.rs` pipeline (`rust_hash_lookup_exact`: static false-skipping, first-candidate direct slot init, linear `Ite`, `balanced_orb`, narrow `w`-bit zero-extension, 64-bit non-wraparound), and explicit `HashAccessTrace` proving miss emits `AccessNone` and never reads slot 0 (`rust_hash_lookup_miss_no_slot0_read`). |
| `SolverBranch.v` | Concrete Obligation 2 | Multi-decision checkpointed solver (`SolverCheckpoint`), SSA freshness (`define_const_ssa_preserves_inv`), unidirectional `decide_opt_step` (`decide_opt_step_preserves_inv`, `decide_opt_step_covers`, `decide_opt_unknown_emits_pending` emitting explicit `PendingUnknown` checkpoints, `decide_opt_equals_ref_complete`, and multi-decision `decide_seq_preserves_inv`). |
| `Rv32Reductions.v` | Concrete Obligation 3 | Rule 0 call-context bare M-mode read+write refinement (`bare_split_context_exact`) under explicit 32-bit non-wraparound (`vaddr <= 2^32 - w`) plus `bare_split_wrap_counterexample`; Rule 1 full PMP priority/lock/permission check (`off_pmp_exact`) + stateful `Rv32LetsEnv` scoped `replace_let` restoration on both `CallOk` and `CallErr` (`off_pmp_restores_lets`); Rule 2 34-bit PMA coverage (`first_pma_exact`); Rules 3–4 alignment & MAG struct (`aligned_guard_exact`, `aligned_mag_exact`); Rule 5 arbitrary-length fragment sequence + full `rv32_end_request` (`first_fragment_exact`, `first_fragment_list_and_end_request_exact`). |
| `ForwardForest.v` | Pillar 2: Forward Exploration | Wired to 3-way `ThreeWayDispatcher`, 6-reason cause-witnessed `PendingReason` (`PendingUnknown`, `PendingUnsupported`, `PendingBudget`, `PendingTimeout`, `PendingUnresolvedPC`, `PendingNoRelation`) with typed defer constructors (`StepDeferBudget`, `StepDeferTimeout`, `StepDeferUnresolvedPC`), `forward_soundness`, `forward_pending_cause_sound`, `forward_frontier_coverage`, anti-counterexample `forward_unsupported_root_must_emit_pending`, `forward_fault_leaf_is_concrete_fault`, `forward_unsupported_never_fault_leaf`, and `forward_completeness_terminal` / `forward_completeness_terminating`. |
| `ObservationDecode.v` | Pillar 3: Decoding, `Span` Widening & Targets | Exact `ObservationTree::matching_cases` (`matching_cases_exact`, `matching_cases_rejects_foreign_and_ambiguous`), occurrence indexing & leaf-order-invariant decoding `B_P`, real `Span` (`u128` interval + threshold widening `span_widen_encloses`) & `widen_cells` (`widen_cells_overapproximates`, `widen_cells_changed_false_exact`, strict termination measure `widen_cells_measure_decreases`), dynamic migration validation with derived history preservation (`dynamic_migration_sound`), and per-pending-group `Targets::collect` proved by induction from `SingleStepCfgSound` (`targets_collect_per_group_sound`). |
| `RouteBBridge.v` | Concrete Route-B Instantiation | Concrete `SailArch` (`route_b_arch`), concrete `ThreeWayDispatcher` (`route_b_dispatcher`) whose `TemplateSound` proof invokes `HashLookup` and Rules 0–5 of `Rv32Reductions` (`rb_fast_step_refines_ref`, `rb_scoped_pmp_preserves_lets`), and concrete `SolverBranch`-powered branch expander (`route_b_solver_branch_expansion_sound_and_covers`). |
| `Stage1Main.v` | Top-Level Composition | Part I: parameterized `stage1_soundness`, `stage1_pending_cause_integrity`, `stage1_frontier_coverage`, `stage1_no_silent_loss_fault_integrity`, `stage1_no_silent_loss_unsupported_root`, `stage1_unsupported_never_in_B_P`, `stage1_completeness`, `stage1_completeness_terminating`, `stage1_exact_equivalence`, `stage1_site_local_pending_exclusion`. Part II: concrete ablation-proof `route_b_stage1_soundness`, `route_b_stage1_exact_equivalence`, `route_b_stage1_frontier_coverage`, `route_b_stage1_solver_branch_step`. |

---

## Proof-to-Code Mapping

| Formal Component | Rocq Theorem(s) | Corresponding Rust File(s) |
|---|---|---|
| 1. Branchless hash lookup & balanced OR | `HashLookup.ownership_implies_unique`, `balanced_orb_iff`, `rust_hash_lookup_exact`, `rust_hash_lookup_miss_no_slot0_read` | `src/whole_model/xdp/map.rs`, `src/relation.rs` (`combine`) |
| 2. Unidirectional `Arrival::decide` & checkpoints | `SolverBranch.define_const_ssa_preserves_inv`, `decide_opt_step_preserves_inv`, `decide_opt_step_covers`, `decide_opt_unknown_emits_pending`, `decide_seq_preserves_inv` | `src/whole_model/xdp/runtime.rs`, `src/whole_model/xdp.rs`, `src/whole_model/local_native.rs` |
| 3. Six guarded RV32 wrappers | `Rv32Reductions.bare_split_context_exact`, `bare_split_wrap_counterexample`, `off_pmp_exact`, `off_pmp_restores_lets`, `first_pma_exact`, `aligned_guard_exact`, `aligned_mag_exact`, `first_fragment_exact`, `first_fragment_list_and_end_request_exact` | `src/whole_model/rv32/reductions.rs`, `src/whole_model/rv32/reductions/tests.rs` |
| 4. 3-way dispatch (`Specialized \| Fallback \| Unresolved`) & parametric replay | `LocalStep.compiled_relation_reuse_sound`, `continuation_reuse_sound`, `three_way_dispatch_sound` | `src/whole_model/local.rs`, `src/whole_model/local/blocks.rs`, `src/whole_model/local_native.rs`, `src/whole_model/local_native/compile.rs`, `src/whole_model/continuation.rs` |
| 5. CFG leader threshold splitting (`MAX_RV32_SEGMENT = 16`) | `LocalStep.segment_split_iff`, `cut_by_threshold_preserves_pair`, `rv32_cut_segment_bound` | `src/whole_model/inference/graph.rs` |
| 6. `sites::register` `Span` widening, `matching_cases`, dynamic migration & `Targets::collect` | `ObservationDecode.matching_cases_exact`, `span_widen_encloses`, `widen_cells_overapproximates`, `widen_cells_changed_false_exact`, `widen_cells_measure_decreases`, `dynamic_migration_sound`, `targets_collect_per_group_sound` | `src/whole_model/inference/sites.rs`, `src/whole_model/inference/sites/bounds.rs`, `src/whole_model/observation.rs`, `src/whole_model/inference/history.rs`, `src/whole_model/inference/advance.rs`, `src/whole_model/observation/frontier.rs`, `src/whole_model/inference/pipeline.rs` |
| Pillar 1: Flat-L2 & I7 Demand | `LocalStep.flat_symbolic_binding_iff`, `demand_no_miss_sound`, `demand_fixpoint_sound` | `src/whole_model/local_native/replay.rs`, `src/whole_model/xdp/runtime.rs`, `src/whole_model/inference/demand.rs` |
| Pillar 2: Forward Exploration & No Silent Loss | `ForwardForest.forward_soundness`, `forward_pending_cause_sound`, `forward_frontier_coverage`, `forward_unsupported_root_must_emit_pending`, `forward_fault_leaf_is_concrete_fault`, `forward_completeness_terminal` | `src/whole_model/forward.rs`, `src/whole_model/inference.rs`, `src/whole_model/inference/advance.rs`, `src/whole_model/local/step.rs` |

---

## Honest TCB Boundary & Explicit Modeling Caveats

| Layer | Status | Scope & Notes |
|---|---|---|
| **Parameterized Stage 1 Framework + Concrete `RouteBBridge` Composition** | **Mechanized in Rocq 9.2** | All 9 modules compile and pass `rocq check`; 100% of `Theorem`/`Lemma`/`Corollary` declarations report `Closed under the global context`. Top-level `RouteBBridge`/`Stage1Main` Part II theorems fail compilation if any of `HashLookup`, `SolverBranch`, or `Rv32Reductions` is ablated. |
| **Six Concrete Local Obligations (Model Level)** | **Mechanized in Rocq 9.2** | Faithfully models balanced OR + first-candidate hash lookup + miss access trace, multi-decision checkpointed solver branching, all 6 RV32 wrappers, 3-way dispatch (`Specialized \| Fallback \| Unresolved`), `MAX_RV32_SEGMENT = 16` threshold with pair deferral (length `<= 17`), real `Span` + `widen_cells` with termination measure, unique-leaf `matching_cases`, dynamic migration (both factor & fallback paths), and per-group `Targets::collect`. |
| **Rule 0 32-Bit Non-Wraparound Side Condition** | **Explicitly Documented Boundary** | `Rv32Reductions.bare_split_context_exact` requires `vaddr <= 2^32 - w`, and `bare_split_wrap_counterexample` proves that at `vaddr = 0xffffffff, w = 2` a 32-bit split wraps to physical address `0` while an unsplit access does not. Note that `src/whole_model/rv32/reductions.rs`'s `bare()` currently checks `1 <= w <= 8`, `eff = cur = Machine`, and `MPRV = 0` without checking `vaddr <= 2^32 - w`; closing this Rust-side guard or proving unreachability of wrapping accesses in XDP memory remains an explicit audit item. |
| **Pinned Sail / Jib IR <-> `SailArch`** | **TCB (Not Mechanized)** | Extraction from upstream Sail definitions to Jib IR (`model/ebpf-typed-xdp.ir` retaining its platform bridge/patch; RV32 with `rv32-mcu.patch` removed while retaining platform adapter/bridge and Rust reductions; `ebpf-environment.sail` and `xdp-hash.sail` remain in `model/upstream/` detached from the rebuild chain) is outside the Rocq kernel. |
| **Isla / Z3 SMT Solver & Rust-to-Rocq Fidelity** | **TCB (Not Mechanized)** | Soundness of `isla-lib`, Z3 `SAT`/`UNSAT`, and correspondence between the Rust code and its Rocq models (including full Rust CFG/demand/forest-reconstruction code and `RouteBState` vs real RV32/eBPF ISA state) are outside the Rocq kernel. |
| **External `TrustedOuterExits` & Stage 2** | **Out of Scope / TCB** | External harness contracts (`TrustedOuterExits`) and Stage 2 cross-program comparison (`tree_verification`, non-short loops, representative packet length, tail-padding elimination) are explicitly excluded from this Stage 1 suite. |
