(** * Axiom-Freedom Audit ([AuditAssumptions])

    Prints kernel assumptions for every top-level Stage 1 theorem and every
    local pillar / concrete obligation theorem. All entries must report:
      [Closed under the global context] *)

From SailspanStage1 Require Import
  SailStep
  LocalStep
  HashLookup
  SolverBranch
  Rv32Reductions
  ForwardForest
  ObservationDecode
  Stage1Main.

Print Assumptions LocalStep.LocalStep.segment_split_iff.
Print Assumptions LocalStep.LocalStep.split_by_leaders_flatten.
Print Assumptions LocalStep.LocalStep.split_by_leaders_preserves_pair.
Print Assumptions LocalStep.LocalStep.flat_request_binding_iff.
Print Assumptions LocalStep.LocalStep.guarded_or_fallback_exact.
Print Assumptions LocalStep.LocalStep.demand_no_miss_sound.

Print Assumptions HashLookup.HashLookup.ownership_implies_unique.
Print Assumptions HashLookup.HashLookup.branchless_lookup_exact.
Print Assumptions HashLookup.HashLookup.narrow_slot_zero_extend_exact.

Print Assumptions SolverBranch.SolverBranch.sat_and_unsat_implies_neg_sat.
Print Assumptions SolverBranch.SolverBranch.decide_opt_preserves_invariant.
Print Assumptions SolverBranch.SolverBranch.decide_opt_unknown_stays_unresolved.
Print Assumptions SolverBranch.SolverBranch.decide_opt_equals_ref_on_complete_oracle.

Print Assumptions Rv32Reductions.Rv32Reductions.bare_split_exact.
Print Assumptions Rv32Reductions.Rv32Reductions.off_pmp_exact.
Print Assumptions Rv32Reductions.Rv32Reductions.off_pmp_restores_count.
Print Assumptions Rv32Reductions.Rv32Reductions.first_pma_exact.
Print Assumptions Rv32Reductions.Rv32Reductions.aligned_guard_exact.
Print Assumptions Rv32Reductions.Rv32Reductions.first_fragment_exact.
Print Assumptions Rv32Reductions.Rv32Reductions.first_fragment_completes_end_request.
Print Assumptions Rv32Reductions.Rv32Reductions.first_fragment_multi_fragment_exact.

Print Assumptions ForwardForest.ForwardForest.cache_reuse_sound.
Print Assumptions ForwardForest.ForwardForest.forward_soundness.
Print Assumptions ForwardForest.ForwardForest.forward_frontier_coverage.
Print Assumptions ForwardForest.ForwardForest.forward_no_silent_loss_unsupported.
Print Assumptions ForwardForest.ForwardForest.forward_fault_leaf_is_concrete_fault.
Print Assumptions ForwardForest.ForwardForest.forward_completeness_terminal.
Print Assumptions ForwardForest.ForwardForest.forward_completeness_terminating.

Print Assumptions ObservationDecode.ObservationDecode.scope_ownership_sound.
Print Assumptions ObservationDecode.ObservationDecode.occurrence_index_reconstructs_events.
Print Assumptions ObservationDecode.ObservationDecode.decode_order_invariant.
Print Assumptions ObservationDecode.ObservationDecode.decode_preserves_parent_prefix.
Print Assumptions ObservationDecode.ObservationDecode.sites_widening_overapproximates.
Print Assumptions ObservationDecode.ObservationDecode.sites_widening_change_flag_sound.
Print Assumptions ObservationDecode.ObservationDecode.dynamic_indirect_jump_sound.
Print Assumptions ObservationDecode.ObservationDecode.targets_collect_conservative.

Print Assumptions Stage1Main.Stage1Main.stage1_soundness.
Print Assumptions Stage1Main.Stage1Main.stage1_frontier_coverage.
Print Assumptions Stage1Main.Stage1Main.stage1_no_silent_loss_fault_integrity.
Print Assumptions Stage1Main.Stage1Main.stage1_no_silent_loss_unsupported.
Print Assumptions Stage1Main.Stage1Main.stage1_completeness.
Print Assumptions Stage1Main.Stage1Main.stage1_completeness_terminating.
Print Assumptions Stage1Main.Stage1Main.stage1_exact_equivalence.
Print Assumptions Stage1Main.Stage1Main.stage1_site_local_pending_exclusion.
