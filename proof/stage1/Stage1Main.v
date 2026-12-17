(** * Stage 1 Top-Level Soundness, Frontier Coverage, Completeness & Exact Equivalence ([Stage1Main])

    Composes all three pillars and all six concrete local obligations of
    Sailspan Stage 1 (Single-Program Inference, zero-[rv32-mcu.patch] Route B):

    - Architecture interface: [SailStep] (eBPF & RV32 parameterized semantics)
    - Pillar 1: [LocalStep] (CFG cutpoint splitting + [LinkedPair] atomicity,
      Flat-L2 request binding, guarded specialization + lazy arrival-time
      single-step fallback, I7 no-miss backward demand)
    - Concrete local obligations:
      - [HashLookup] (branchless linear [Ite] + OR hash lookup & narrow-slot
        zero-extension under [hash_ownership])
      - [SolverBranch] (unidirectional [Arrival::decide] branch pruning &
        [Unknown] non-loss)
      - [Rv32Reductions] (all 6 guarded RV32 wrappers including post-write
        8-bit [rv32_request_mask] and multi-fragment composition)
    - Pillar 2: [ForwardForest] (continuation cache reuse, symbolic worklist
      exploration, forward soundness, strengthened finite-prefix frontier
      coverage, no silent loss, backward completeness)
    - Pillar 3: [ObservationDecode] ([ForestScope] ownership, occurrence
      indexing, predecessor-order decoding [B_P], static [sites::register]
      widening + [definition]-drop fixed-point flag, dynamic indirect jump
      validation, conservative [Targets::collect])

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import
  SailStep
  LocalStep
  HashLookup
  SolverBranch
  Rv32Reductions
  ForwardForest
  ObservationDecode.
Import ListNotations.
Import SailStep.
Import LocalStep.
Import ForwardForest.
Import ObservationDecode.

Module Stage1Main.

Section Stage1EndToEnd.
Context (A : SailArch).
Context (R_at : N -> GuardedStepRelation A).
Context (F_fb : FallbackSingleStep A).

Let Input := ArchInput A.
Let State := ArchState A.
Let Choice := ArchChoice A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

(** ** Theorem A (Stage 1 Soundness): [B_P(u) <= O_P(u)]
    Every joint observable history decoded from the Stage 1 observation forest
    is a true concrete terminal native execution history of [A] on legal input
    [u] (preserving occurrences, payloads, provenance, relative order, and
    finish/fault outcome jointly in one witness). *)
Theorem stage1_soundness st :
  ForwardRun A R_at F_fb (init_explorer A) st ->
  forall u h,
    B_P A st u h ->
    O_P A u h.
Proof.
  intros Hrun u h [Hleg (lf & Hlf & Hg & <-)].
  eapply forward_soundness; eauto.
Qed.

(** ** Theorem B (Strengthened Finite-Prefix Frontier Coverage + Conservative Site Attachment)
    Whenever the forward worklist completes ([exp_work st = []]), every legal
    finite native prefix [NativePrefix A u n h s_end] either:
    1. Matches an exact recorded running node in [exp_nodes st], OR
    2. Matches an exact decoded terminal history in [B_P A st u h], OR
    3. Has a retained [PendingFrontier] in [exp_pending st] whose guard holds
       on [u], whose prefix state/events match the concrete trace prefix, AND
       under [ClosedCfgOverapproximates], every future observation occurrence
       along the remainder of the trace is conservatively attached to its
       [ObservationSite] by [Targets::collect]. *)
Theorem stage1_frontier_coverage cfg_open cfg_reaches st :
  ForwardRun A R_at F_fb (init_explorer A) st ->
  exp_work A st = [] ->
  ClosedCfgOverapproximates A cfg_open cfg_reaches ->
  forall u n h s_end,
    NativePrefix A u n h s_end ->
    (hist_outcome h = OutRunning /\
     exists nd, In nd (exp_nodes A st) /\
       node_guard A nd u /\
       node_events A nd u = hist_events h /\
       node_outcome A nd u = OutRunning /\
       node_state A nd u = s_end) \/
    B_P A st u h \/
    (exists pf rem h_rem,
       In pf (exp_pending A st) /\
       pend_guard A pf u /\
       (pend_depth A pf + rem = n)%nat /\
       ExecPrefix A rem (pend_state A pf u) h_rem s_end /\
       h = append_events (pend_events A pf u) h_rem /\
       forall occ,
         In occ (hist_events h_rem) ->
         pending_attached_to_site A cfg_open cfg_reaches pf u (occ_site occ) = true).
Proof.
  intros Hrun Hwork Hcfg u n h s_end Hnat.
  pose proof (proj1 Hnat) as Hleg.
  destruct (forward_frontier_coverage A R_at F_fb st Hrun Hwork u n h s_end Hnat)
    as [Hnode | [(lf & Hlf & Hlfg & Hlfh & _) | (pf & rem & h_rem & Hpf & Hpfg & Hdep & Hexec & Hh)]].
  - left; exact Hnode.
  - right; left. split; [exact Hleg | exists lf; repeat split; assumption].
  - right; right.
    exists pf, rem, h_rem.
    repeat split; try assumption.
    intros occ Hocc.
    eapply targets_collect_conservative; eauto.
Qed.

(** ** Theorem C (No Silent Loss & No Pending-to-Fault Misclassification)
    1. Every [OutFault] decoded in [B_P] is backed by a genuine concrete
       [ExecPrefix] fault (never an [Unknown], [StepUnsupported], timeout,
       budget, or unresolved-PC artifact).
    2. Reaching [StepUnsupported] on any expanded frontier emits a
       [PendingUnsupported] entry that persists monotonically in [exp_pending]. *)
Theorem stage1_no_silent_loss_fault_integrity st :
  ForwardRun A R_at F_fb (init_explorer A) st ->
  forall u ev code off width,
    B_P A st u (mkHistory ev (OutFault code off width)) ->
    exists n s_end,
      legal_input A u /\
      ExecPrefix A n (init_state A u) (mkHistory ev (OutFault code off width)) s_end.
Proof.
  intros Hrun u ev code off width [Hleg (lf & Hlf & Hg & Heq)].
  injection Heq as Hev Hout.
  pose proof (forward_fault_leaf_is_concrete_fault A R_at F_fb st Hrun lf u code off width
                Hlf Hleg Hg Hout) as Hexec.
  rewrite Hev in Hexec.
  exists (node_depth A lf), (node_state A lf u).
  split; assumption.
Qed.

Theorem stage1_no_silent_loss_unsupported
    pre w post leaves pending nodes next_work new_leaves new_pending st_final u c r :
  let st2 := mkExplorer A (pre ++ next_work ++ post) (leaves ++ new_leaves)
               (pending ++ new_pending) (nodes ++ map (work_to_node A) next_work ++ new_leaves) in
  ExpansionCovers A R_at F_fb w next_work new_leaves new_pending ->
  ForwardRun A R_at F_fb st2 st_final ->
  legal_input A u ->
  wi_guard A w u ->
  step A (wi_state A w u) c = StepUnsupported r ->
  exists pf,
    In pf (exp_pending A st_final) /\
    pend_guard A pf u /\
    pend_reason A pf = PendingUnsupported.
Proof.
  eapply forward_no_silent_loss_unsupported.
Qed.

(** ** Theorem D (Stage 1 Backward Completeness): [O_P(u) <= B_P(u)]
    Derived from [stage1_frontier_coverage] when [exp_work = []] and
    [exp_pending = []] (never assumed directly). *)
Theorem stage1_completeness st :
  ForwardRun A R_at F_fb (init_explorer A) st ->
  exp_work A st = [] ->
  exp_pending A st = [] ->
  forall u h,
    O_P A u h ->
    B_P A st u h.
Proof.
  intros Hrun Hwork Hpend u h Hop.
  destruct Hop as (n & s_end & Hnat & Hterm).
  pose proof (proj1 Hnat) as Hleg.
  destruct (forward_completeness_terminal A R_at F_fb st Hrun Hwork Hpend u h)
    as (lf & Hlf & Hg & Hh).
  - exists n, s_end; split; assumption.
  - split; [exact Hleg | exists lf; repeat split; assumption].
Qed.

(** Bounded-termination specialization (explicitly respecting Dots #1650
    terminating legal domain condition [TerminatingOn A u]). *)
Corollary stage1_completeness_terminating st :
  ForwardRun A R_at F_fb (init_explorer A) st ->
  exp_work A st = [] ->
  exp_pending A st = [] ->
  forall u,
    legal_input A u ->
    TerminatingOn A u ->
    exists bound : nat,
      forall n h s_end,
        ExecPrefix A n (init_state A u) h s_end ->
        (bound <= n)%nat ->
        B_P A st u h.
Proof.
  intros Hrun Hwork Hpend u Hleg (bound & Hterm).
  exists bound. intros n h s_end Hexec Hge.
  apply (stage1_completeness st Hrun Hwork Hpend u h).
  exists n, s_end.
  split; [split; [exact Hleg | exact Hexec] | eapply Hterm; eauto].
Qed.

(** ** Theorem E (Stage 1 Exact Equivalence): [B_P(u) <-> O_P(u)]
    Under zero pending frontiers ([exp_work = []], [exp_pending = []]),
    the decoded Stage 1 observation behavior [B_P] is exact (sound and
    complete) with respect to concrete native execution [O_P]. *)
Theorem stage1_exact_equivalence st :
  ForwardRun A R_at F_fb (init_explorer A) st ->
  exp_work A st = [] ->
  exp_pending A st = [] ->
  forall u h,
    B_P A st u h <-> O_P A u h.
Proof.
  intros Hrun Hwork Hpend u h.
  split.
  - apply (stage1_soundness st Hrun).
  - apply (stage1_completeness st Hrun Hwork Hpend).
Qed.

(** ** Theorem F (Site-Local Completeness under Partial Pending Frontiers)
    Even when [exp_pending <> []] globally, if a static [ObservationSite] has
    no attached pending frontier on input [u] under [ClosedCfgOverapproximates],
    then NO pending frontier in [exp_pending st] can reach a future observation
    at that site on [u]. *)
Theorem stage1_site_local_pending_exclusion cfg_open cfg_reaches st u site :
  ClosedCfgOverapproximates A cfg_open cfg_reaches ->
  (forall pf, In pf (exp_pending A st) ->
     pend_guard A pf u ->
     pending_attached_to_site A cfg_open cfg_reaches pf u site = false) ->
  forall pf n h_rem s_end occ,
    In pf (exp_pending A st) ->
    pend_guard A pf u ->
    ExecPrefix A n (pend_state A pf u) h_rem s_end ->
    In occ (hist_events h_rem) ->
    occ_site occ <> site.
Proof.
  apply unattached_site_has_no_pending_future.
Qed.

End Stage1EndToEnd.

End Stage1Main.
