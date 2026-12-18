(** * Stage 1 Top-Level Soundness, Frontier Coverage, No Silent Loss,
      Completeness & Concrete Route-B Composition ([Stage1Main])

    Part I proves the parameterized Stage 1 end-to-end theorems over any
    [SailArch], 3-way local dispatcher [ThreeWayDispatcher], cause-witnessed
    [RuntimeOracle], and single-step CFG contract [SingleStepCfgSound].

    Part II instantiates the top-level framework on the concrete [RouteBRun]
    explorer ([RouteBBridge]), where:
    - [OpHashLookup] and [OpRv32BareLoad] support specialized dispatch via
      [route_b_dispatcher] (whose [TemplateSound] proof invokes [HashLookup] and
      all 6 rules of [Rv32Reductions], including structural [off_pmp_restores_lets]
      and [EndOkStoreCommit]-coupled memory updates) as well as fallback dispatch;
    - [RBStepSingleNormal] forbids [OpBranch] ([is_branch_op = false]), so every
      resolved expansion of a satisfiable [OpBranch] MUST use [RBStepBranch]
      ([SolverBranch.decide_opt_step], proved by [route_b_branch_must_use_solver])
      with strictly unique fresh node IDs ([NoDup]);
    - [RBStepNoRelation] handles unresolved dispatch ([OutcomeUnresolved]) by
      emitting [PendingNoRelation];
    - [route_b_stage1_concrete_4step_exact_equivalence] is a completely CLOSED,
      parameter-free, constructive witness (using [demo_sat_oracle]) traversing
      Hash (specialized) -> RV32 (specialized, all 6 rules) -> dual-branch
      Solver -> Finish, proving [B_P <-> O_P], [NoDup] IDs, and both distinct
      terminal leaves.

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import
  SailStep
  LocalStep
  HashLookup
  SolverBranch
  Rv32Reductions
  ForwardForest
  ObservationDecode
  RouteBBridge.
Import ListNotations.
Import SailStep.
Import LocalStep.
Import HashLookup.
Import SolverBranch.
Import Rv32Reductions.
Import ForwardForest.
Import ObservationDecode.
Import RouteBBridge.

Module Stage1Main.

(** ** Part I: Parameterized Stage 1 End-to-End Theorems *)

Section Stage1EndToEnd.
Context (A : SailArch).
Context (ProfileKey InVals : Type).
Context (D_at : N -> ThreeWayDispatcher A ProfileKey InVals).
Context (RO : RuntimeOracle A).

Let Input := ArchInput A.
Let State := ArchState A.
Let Choice := ArchChoice A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

Theorem stage1_soundness st :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  forall u h,
    B_P A st u h ->
    O_P A u h.
Proof.
  intros Hrun u h [Hleg (lf & Hlf & Hg & <-)].
  eapply forward_soundness; eauto.
Qed.

Theorem stage1_pending_cause_integrity st :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  PendingCausesValid A ProfileKey InVals D_at RO st.
Proof.
  apply forward_pending_cause_sound.
Qed.

Theorem stage1_frontier_coverage static_cfg sites_at_pc st :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  exp_work A st = [] ->
  SingleStepCfgSound A static_cfg sites_at_pc ->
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
       forall (cls : GroupClassification static_cfg (Some (pc_of A (pend_state A pf u)))) occ,
         In occ (hist_events h_rem) ->
         group_attaches_to_site static_cfg sites_at_pc cls (occ_site occ)).
Proof.
  intros Hrun Hwork Hcfg u n h s_end Hnat.
  pose proof (proj1 Hnat) as Hleg.
  destruct (forward_frontier_coverage A ProfileKey InVals D_at RO st Hrun Hwork u n h s_end Hnat)
    as [Hnode | [(lf & Hlf & Hlfg & Hlfh & _) | (pf & rem & h_rem & Hpf & Hpfg & Hdep & Hexec & Hh)]].
  - left; exact Hnode.
  - right; left. split; [exact Hleg | exists lf; split; [exact Hlf | split; [exact Hlfg | exact Hlfh]]].
  - right; right.
    exists pf, rem, h_rem.
    split; [exact Hpf | split; [exact Hpfg | split; [exact Hdep | split; [exact Hexec | split; [exact Hh|]]]]].
    intros cls occ Hocc.
    eapply targets_collect_per_group_sound; eauto.
Qed.

Theorem stage1_no_silent_loss_fault_integrity st :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  forall u ev code off width,
    B_P A st u (mkHistory ev (OutFault code off width)) ->
    exists n s_end,
      legal_input A u /\
      ExecPrefix A n (init_state A u) (mkHistory ev (OutFault code off width)) s_end.
Proof.
  intros Hrun u ev code off width [Hleg (lf & Hlf & Hg & Heq)].
  injection Heq as Hev Hout.
  pose proof (forward_fault_leaf_is_concrete_fault A ProfileKey InVals D_at RO st Hrun lf u code off width
                Hlf Hleg Hg Hout) as Hexec.
  rewrite Hev in Hexec.
  exists (node_depth A lf), (node_state A lf u).
  split; assumption.
Qed.

Theorem stage1_no_silent_loss_unsupported_root st u c code :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  exp_work A st = [] ->
  legal_input A u ->
  ~ ro_budget_exceeded A RO (root_work A) ->
  ~ ro_timed_out A RO (root_work A) ->
  ~ ro_pc_unresolved A RO (root_work A) ->
  dispatch_at A ProfileKey InVals D_at (init_state A u) c <> OutcomeUnresolved A ->
  step A (init_state A u) c = StepUnsupported code ->
  exists pf,
    In pf (exp_pending A st) /\
    pend_guard A pf u /\
    pend_reason A pf = PendingUnsupported.
Proof.
  apply forward_unsupported_root_must_emit_pending.
Qed.

Theorem stage1_unsupported_never_in_B_P st u :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  legal_input A u ->
  (forall c, exists code, step A (init_state A u) c = StepUnsupported code) ->
  forall h, ~ B_P A st u h.
Proof.
  intros Hrun Hleg Hunsup h [_ (lf & Hlf & Hg & _)].
  eapply (forward_unsupported_never_fault_leaf A ProfileKey InVals D_at RO st u Hrun Hleg Hunsup lf Hlf Hg).
Qed.

Theorem stage1_completeness st :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  exp_work A st = [] ->
  exp_pending A st = [] ->
  forall u h,
    O_P A u h ->
    B_P A st u h.
Proof.
  intros Hrun Hwork Hpend u h Hop.
  destruct Hop as (n & s_end & Hnat & Hterm).
  pose proof (proj1 Hnat) as Hleg.
  destruct (forward_completeness_terminal A ProfileKey InVals D_at RO st Hrun Hwork Hpend u h)
    as (lf & Hlf & Hg & Hh).
  - exists n, s_end; split; assumption.
  - split; [exact Hleg | exists lf; split; [exact Hlf | split; [exact Hg | exact Hh]]].
Qed.

Corollary stage1_completeness_terminating st :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  exp_work A st = [] ->
  exp_pending A st = [] ->
  forall u,
    legal_input A u ->
    TerminatingOn A u ->
    (exists h, B_P A st u h) /\
    exists bound : nat,
      forall n h s_end,
        ExecPrefix A n (init_state A u) h s_end ->
        (bound <= n)%nat ->
        B_P A st u h.
Proof.
  intros Hrun Hwork Hpend u Hleg Hterm.
  pose proof (terminating_implies_has_terminal A u Hleg Hterm) as [h0 Hop0].
  destruct Hterm as (bound & _ & Hbound).
  split.
  - exists h0. apply (stage1_completeness st Hrun Hwork Hpend u h0 Hop0).
  - exists bound. intros n h s_end Hexec Hge.
    apply (stage1_completeness st Hrun Hwork Hpend u h).
    exists n, s_end.
    split; [split; [exact Hleg | exact Hexec] | eapply Hbound; eauto].
Qed.

Theorem stage1_exact_equivalence st :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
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

Theorem stage1_site_local_pending_exclusion static_cfg sites_at_pc pf u
    (cls : GroupClassification static_cfg (Some (pc_of A (pend_state A pf u))))
    site n h_rem s_end occ :
  SingleStepCfgSound A static_cfg sites_at_pc ->
  ~ group_attaches_to_site static_cfg sites_at_pc cls site ->
  ExecPrefix A n (pend_state A pf u) h_rem s_end ->
  In occ (hist_events h_rem) ->
  occ_site occ <> site.
Proof.
  apply unattached_group_excludes_site.
Qed.

End Stage1EndToEnd.

(** ** Part II: Concrete End-to-End Theorems Over [RouteBRun]

    Every theorem below takes [RouteBRun], where [RBStepSingleNormal] forbids
    [OpBranch] (forcing every resolved satisfiable branch through
    [RBStepBranch] -> [SolverBranch.decide_opt_step]), [RBStepNoRelation]
    handles missing-relation arrivals, [route_b_dispatcher] connects specialized
    dispatch to [HashLookup] + [Rv32Reductions] Rules 0–5 (with fallback still
    available when fast guards fail), and node IDs satisfy strict [NoDup]. *)

Section ConcreteRouteBEndToEnd.

Variable Val : Type.
Variable prog : N -> RouteBOp.
Variable legal : Env Val -> Prop.
Variable init : Env Val -> RouteBState.
Variable lets_key : Rv32Lets.
Variable guard_dec : RouteBState -> bool.
Hypothesis Hguard_sound : forall s, guard_dec s = true -> rb_fast_guard prog s.
Variable lets_dec : RouteBState -> bool.
Hypothesis Hlets_sound : forall s, lets_dec s = true -> rb_lets s = lets_key.
Variable has_compiled_dec has_parent_dec parent_present_dec bindings_dec : RouteBState -> bool.

Let RB_Arch := route_b_arch (Env Val) legal init prog.
Let RB_Disp (_ : N) :=
  route_b_dispatcher (Env Val) legal init prog lets_key
    guard_dec Hguard_sound lets_dec Hlets_sound
    has_compiled_dec has_parent_dec parent_present_dec bindings_dec.

Variable RO : RuntimeOracle RB_Arch.

Theorem route_b_stage1_soundness st nid :
  RouteBRun Val prog legal init RB_Disp RO (init_explorer RB_Arch, 1) (st, nid) ->
  forall u h,
    B_P RB_Arch st u h ->
    O_P RB_Arch u h.
Proof.
  intro Hrb.
  apply (stage1_soundness RB_Arch unit RouteBState RB_Disp RO st).
  eapply route_b_run_to_forward_run; exact Hrb.
Qed.

Theorem route_b_stage1_exact_equivalence st nid :
  RouteBRun Val prog legal init RB_Disp RO (init_explorer RB_Arch, 1) (st, nid) ->
  exp_work RB_Arch st = [] ->
  exp_pending RB_Arch st = [] ->
  forall u h,
    B_P RB_Arch st u h <-> O_P RB_Arch u h.
Proof.
  intros Hrb Hw Hp.
  apply (stage1_exact_equivalence RB_Arch unit RouteBState RB_Disp RO st);
    [eapply route_b_run_to_forward_run; exact Hrb | exact Hw | exact Hp].
Qed.

Theorem route_b_stage1_frontier_coverage static_cfg sites_at_pc st nid :
  RouteBRun Val prog legal init RB_Disp RO (init_explorer RB_Arch, 1) (st, nid) ->
  exp_work RB_Arch st = [] ->
  SingleStepCfgSound RB_Arch static_cfg sites_at_pc ->
  forall u n h s_end,
    NativePrefix RB_Arch u n h s_end ->
    (hist_outcome h = OutRunning /\
     exists nd, In nd (exp_nodes RB_Arch st) /\
       node_guard RB_Arch nd u /\
       node_events RB_Arch nd u = hist_events h /\
       node_outcome RB_Arch nd u = OutRunning /\
       node_state RB_Arch nd u = s_end) \/
    B_P RB_Arch st u h \/
    (exists pf rem h_rem,
       In pf (exp_pending RB_Arch st) /\
       pend_guard RB_Arch pf u /\
       (pend_depth RB_Arch pf + rem = n)%nat /\
       ExecPrefix RB_Arch rem (pend_state RB_Arch pf u) h_rem s_end /\
       h = append_events (pend_events RB_Arch pf u) h_rem /\
       forall (cls : GroupClassification static_cfg (Some (pc_of RB_Arch (pend_state RB_Arch pf u)))) occ,
         In occ (hist_events h_rem) ->
         group_attaches_to_site static_cfg sites_at_pc cls (occ_site occ)).
Proof.
  intros Hrb Hw Hcfg.
  apply (stage1_frontier_coverage RB_Arch unit RouteBState RB_Disp RO static_cfg sites_at_pc st);
    [eapply route_b_run_to_forward_run; exact Hrb | exact Hw | exact Hcfg].
Qed.

Theorem route_b_stage1_unique_ids st nid :
  RouteBRun Val prog legal init RB_Disp RO (init_explorer RB_Arch, 1) (st, nid) ->
  NoDup (map (node_id RB_Arch) (exp_nodes RB_Arch st)).
Proof.
  intro Hrb.
  exact (proj1 (route_b_run_unique_ids Val prog legal init RB_Disp RO st nid Hrb)).
Qed.

End ConcreteRouteBEndToEnd.

(** Concrete Theorem 5 (Completely Closed, Parameter-Free 4-Step Witness):
    Uses the closed constructive [demo_sat_oracle] (zero parameters, zero
    axioms) to traverse [OpHashLookup] (specialized) -> [OpRv32BareLoad]
    (specialized, all 6 rules, committed store) -> [OpBranch] ([RBStepBranch] /
    [SolverBranch.decide_opt_step]) -> [OpFinish 2] / [OpFinish 1], proving
    [B_P <-> O_P], unique IDs [NoDup], AND both distinct terminal histories. *)
Theorem route_b_stage1_concrete_4step_exact_equivalence :
  let D_at (_ : N) :=
    route_b_dispatcher (Env bool) (fun _ => True) demo_init demo_prog demo_lets
      demo_fast_guard_dec demo_fast_guard_dec_sound
      demo_lets_dec demo_lets_dec_sound
      (fun _ => true) (fun _ => true) (fun _ => false) (fun _ => true) in
  exists st nid,
    RouteBRun bool demo_prog (fun _ => True) demo_init D_at demo_ro (init_explorer demo_arch, 1) (st, nid) /\
    NoDup (map (node_id demo_arch) (exp_nodes demo_arch st)) /\
    (forall u h, B_P demo_arch st u h <-> O_P demo_arch u h) /\
    (exists h_t, B_P demo_arch st (fun _ => true) h_t /\ hist_outcome h_t = OutFinish 2%N) /\
    (exists h_f, B_P demo_arch st (fun _ => false) h_f /\ hist_outcome h_f = OutFinish 1%N).
Proof.
  intro D_at.
  destruct route_b_concrete_4step_witness as (st & nid & Hrun & Hw & Hp & Hnd & (lft & Hlt & Hgt & Houtt) & (lff & Hlf & Hgf & Houtf)).
  exists st, nid.
  split; [exact Hrun|].
  split; [exact Hnd|].
  split.
  - apply (route_b_stage1_exact_equivalence bool demo_prog (fun _ => True) demo_init demo_lets
             demo_fast_guard_dec demo_fast_guard_dec_sound demo_lets_dec demo_lets_dec_sound
             (fun _ => true) (fun _ => true) (fun _ => false) (fun _ => true) demo_ro st nid Hrun Hw Hp).
  - split.
    + exists (mkHistory (node_events demo_arch lft (fun _ => true)) (node_outcome demo_arch lft (fun _ => true))).
      split; [split; [exact I | exists lft; split; [exact Hlt | split; [exact Hgt | reflexivity]]] | exact Houtt].
    + exists (mkHistory (node_events demo_arch lff (fun _ => false)) (node_outcome demo_arch lff (fun _ => false))).
      split; [split; [exact I | exists lff; split; [exact Hlf | split; [exact Hgf | reflexivity]]] | exact Houtf].
Qed.

End Stage1Main.
