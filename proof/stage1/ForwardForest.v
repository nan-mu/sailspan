(** * Pillar 2: Symbolic Forward Exploration, 3-Way Dispatch, Cause-Witnessed
      Pending Frontiers & Frontier Coverage ([ForwardForest])

    Mechanizes Pillar 2 of Sailspan Stage 1 (closing audit B2, B3, and 4.5):
    1. Directly wired to Pillar 1's 3-way local dispatcher
       ([LocalStep.ThreeWayDispatcher]: [OutcomeSpecialized], [OutcomeFallback],
       and [OutcomeUnresolved] matching [src/whole_model/local.rs:353-410, 701-707]);
    2. Explicit 6-reason [PendingReason] ([PendingUnknown], [PendingUnsupported],
       [PendingBudget], [PendingTimeout], [PendingUnresolvedPC], [PendingNoRelation])
       backed by cause-witnessed [PendingCause] predicates and typed defer
       constructors ([StepDeferBudget], [StepDeferTimeout], [StepDeferUnresolvedPC]),
       eliminating arbitrary reason mislabeling (closing Codex's B3 counterexample);
    3. Forward soundness ([forward_soundness]): every terminal leaf in [exp_leaves]
       represents a true concrete [O_P A u h] trace;
    4. Pending cause integrity ([forward_pending_cause_sound]): every pending
       frontier in [exp_pending] carries an exact witness of its labeled reason;
    5. Strengthened finite-prefix frontier coverage ([forward_frontier_coverage])
       and anti-counterexample no-silent-loss theorems
       ([forward_no_silent_loss_unsupported], [forward_unsupported_root_must_emit_pending],
       [forward_fault_leaf_is_concrete_fault], [forward_unsupported_never_fault_leaf]);
    6. Backward completeness ([forward_completeness_terminal],
       [forward_completeness_terminating]) derived strictly from
       [forward_frontier_coverage] when [exp_work = []] and [exp_pending = []].

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import SailStep LocalStep.
Import ListNotations.
Import SailStep.
Import LocalStep.

Module ForwardForest.

Section Exploration.
Context (A : SailArch).
Context (ProfileKey InVals : Type).

Ltac split_all := repeat match goal with |- _ /\ _ => split end.

Let Input := ArchInput A.
Let State := ArchState A.
Let Choice := ArchChoice A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

(** Per-PC 3-way local dispatcher ([Specialized | Fallback | Unresolved]). *)
Variable D_at : N -> ThreeWayDispatcher A ProfileKey InVals.

Definition dispatch_at (s : State) (c : Choice) : ThreeWayOutcome A :=
  run_three_way A (D_at (pc_of A s)) s c.

(** Helper: any resolved 3-way outcome ([OutcomeSpecialized] or [OutcomeFallback])
    produces the exact concrete Sail step [step A s c]. *)
Lemma dispatch_resolved_exact s c res meta :
  (dispatch_at s c = OutcomeSpecialized A res meta \/
   dispatch_at s c = OutcomeFallback A res meta) ->
  res = step A s c.
Proof.
  intros [H | H];
  pose proof (three_way_dispatch_sound A (D_at (pc_of A s)) s c) as Hs;
  unfold dispatch_at in H; rewrite H in Hs; tauto.
Qed.

(** Explicit enumeration of all 6 non-fault unresolved frontier reasons. *)
Inductive PendingReason : Type :=
| PendingUnknown : PendingReason
| PendingUnsupported : PendingReason
| PendingBudget : PendingReason
| PendingTimeout : PendingReason
| PendingUnresolvedPC : PendingReason
| PendingNoRelation : PendingReason.

Record ForestNode : Type := mkForestNode {
  node_id : nat;
  node_parent : option nat;
  node_guard : Input -> Prop;
  node_depth : nat;
  node_events : Input -> list Occ;
  node_outcome : Input -> Outcome;
  node_state : Input -> State;
}.

Record WorkItem : Type := mkWorkItem {
  wi_id : nat;
  wi_parent : option nat;
  wi_guard : Input -> Prop;
  wi_depth : nat;
  wi_events : Input -> list Occ;
  wi_state : Input -> State;
}.

Definition work_to_node (w : WorkItem) : ForestNode :=
  mkForestNode
    (wi_id w)
    (wi_parent w)
    (wi_guard w)
    (wi_depth w)
    (wi_events w)
    (fun _ => OutRunning)
    (wi_state w).

Record PendingFrontier : Type := mkPendingFrontier {
  pend_reason : PendingReason;
  pend_node : nat;
  pend_guard : Input -> Prop;
  pend_depth : nat;
  pend_events : Input -> list Occ;
  pend_state : Input -> State;
}.

Definition defer_work (r : PendingReason) (w : WorkItem) : PendingFrontier :=
  mkPendingFrontier
    r
    (wi_id w)
    (wi_guard w)
    (wi_depth w)
    (wi_events w)
    (wi_state w).

(** Runtime environment trigger predicates for non-architectural pending causes. *)
Record RuntimeOracle : Type := mkRuntimeOracle {
  ro_budget_exceeded : WorkItem -> Prop;
  ro_timed_out : WorkItem -> Prop;
  ro_pc_unresolved : WorkItem -> Prop;
  ro_solver_unknown : WorkItem -> Input -> Prop;
}.

Variable RO : RuntimeOracle.

(** Exact cause witness required for EVERY [PendingFrontier] emitted on [w]
    at input [u]. Prevents mislabeling [StepUnsupported] as [PendingBudget]
    or fabricating arbitrary reasons (closing audit B3). *)
Definition PendingCause (r : PendingReason) (w : WorkItem) (u : Input) : Prop :=
  match r with
  | PendingUnknown => ro_solver_unknown RO w u
  | PendingUnsupported => exists c code, step A (wi_state w u) c = StepUnsupported code
  | PendingBudget => ro_budget_exceeded RO w
  | PendingTimeout => ro_timed_out RO w
  | PendingUnresolvedPC => ro_pc_unresolved RO w
  | PendingNoRelation => exists c, dispatch_at (wi_state w u) c = OutcomeUnresolved A
  end.

(** ** 1. Soundness & Coverage Contract for One Symbolic Step Expansion *)

Definition ResolvedStep (s : State) (c : Choice) (res : StepResult State (ArchPayload A) (ArchProvenance A)) : Prop :=
  exists meta,
    dispatch_at s c = OutcomeSpecialized A res meta \/
    dispatch_at s c = OutcomeFallback A res meta.

Definition ExpansionSound
    (w : WorkItem)
    (next_work : list WorkItem)
    (new_leaves : list ForestNode)
    (new_pending : list PendingFrontier) : Prop :=
  (forall w', In w' next_work ->
     wi_parent w' = Some (wi_id w) /\
     wi_depth w' = S (wi_depth w) /\
     forall u, legal_input A u -> wi_guard w' u ->
       wi_guard w u /\
       exists c ev,
         ResolvedStep (wi_state w u) c (StepNormal ev (wi_state w' u)) /\
         wi_events w' u = wi_events w u ++ ev) /\
  (forall lf, In lf new_leaves ->
     node_parent lf = Some (wi_id w) /\
     node_depth lf = S (wi_depth w) /\
     forall u, legal_input A u -> node_guard lf u ->
       wi_guard w u /\
       ((exists c ev act s1,
           ResolvedStep (wi_state w u) c (StepFinish ev act s1) /\
           node_events lf u = wi_events w u ++ ev /\
           node_outcome lf u = OutFinish act /\
           node_state lf u = s1) \/
        (exists c ev code off width s1,
           ResolvedStep (wi_state w u) c (StepFault ev code off width s1) /\
           node_events lf u = wi_events w u ++ ev /\
           node_outcome lf u = OutFault code off width /\
           node_state lf u = s1))) /\
  (forall pf, In pf new_pending ->
     pend_node pf = wi_id w /\
     pend_depth pf = wi_depth w /\
     forall u, legal_input A u -> pend_guard pf u ->
       wi_guard w u /\
       pend_events pf u = wi_events w u /\
       pend_state pf u = wi_state w u /\
       PendingCause (pend_reason pf) w u).

Definition ExpansionCovers
    (w : WorkItem)
    (next_work : list WorkItem)
    (new_leaves : list ForestNode)
    (new_pending : list PendingFrontier) : Prop :=
  forall u c,
    legal_input A u ->
    wi_guard w u ->
    match dispatch_at (wi_state w u) c with
    | OutcomeUnresolved _ =>
        exists pf, In pf new_pending /\
          pend_guard pf u /\
          pend_reason pf = PendingNoRelation
    | OutcomeSpecialized _ res _ | OutcomeFallback _ res _ =>
        match res with
        | StepNormal ev s1 =>
            (exists w', In w' next_work /\
               wi_guard w' u /\
               wi_state w' u = s1 /\
               wi_events w' u = wi_events w u ++ ev) \/
            (exists pf, In pf new_pending /\ pend_guard pf u)
        | StepFinish ev act s1 =>
            (exists lf, In lf new_leaves /\
               node_guard lf u /\
               node_events lf u = wi_events w u ++ ev /\
               node_outcome lf u = OutFinish act /\
               node_state lf u = s1) \/
            (exists pf, In pf new_pending /\ pend_guard pf u)
        | StepFault ev code off width s1 =>
            (exists lf, In lf new_leaves /\
               node_guard lf u /\
               node_events lf u = wi_events w u ++ ev /\
               node_outcome lf u = OutFault code off width /\
               node_state lf u = s1) \/
            (exists pf, In pf new_pending /\ pend_guard pf u)
        | StepUnsupported _ =>
            exists pf, In pf new_pending /\
              pend_guard pf u /\
              pend_reason pf = PendingUnsupported
        end
    end.

(** ** 2. Explorer State & Cause-Witnessed Forward Worklist Execution *)

Record ExplorerState : Type := mkExplorer {
  exp_work : list WorkItem;
  exp_leaves : list ForestNode;
  exp_pending : list PendingFrontier;
  exp_nodes : list ForestNode;
}.

Definition root_work : WorkItem :=
  mkWorkItem 0 None (fun u => legal_input A u) 0 (fun _ => []) (init_state A).

Definition init_explorer : ExplorerState :=
  mkExplorer [root_work] [] [] [work_to_node root_work].

(** Cause-witnessed explorer transition:
    every deferral constructor carries an explicit trigger hypothesis
    ([ro_budget_exceeded], [ro_timed_out], [ro_pc_unresolved]), making
    arbitrary reason mislabeling unconstructible. *)
Inductive ExplorerStep : ExplorerState -> ExplorerState -> Prop :=
| StepExpand pre w post leaves pending nodes next_work new_leaves new_pending :
    ExpansionSound w next_work new_leaves new_pending ->
    ExpansionCovers w next_work new_leaves new_pending ->
    ExplorerStep
      (mkExplorer (pre ++ w :: post) leaves pending nodes)
      (mkExplorer
         (pre ++ next_work ++ post)
         (leaves ++ new_leaves)
         (pending ++ new_pending)
         (nodes ++ map work_to_node next_work ++ new_leaves))
| StepDeferBudget pre w post leaves pending nodes :
    ro_budget_exceeded RO w ->
    ExplorerStep
      (mkExplorer (pre ++ w :: post) leaves pending nodes)
      (mkExplorer (pre ++ post) leaves (pending ++ [defer_work PendingBudget w]) nodes)
| StepDeferTimeout pre w post leaves pending nodes :
    ro_timed_out RO w ->
    ExplorerStep
      (mkExplorer (pre ++ w :: post) leaves pending nodes)
      (mkExplorer (pre ++ post) leaves (pending ++ [defer_work PendingTimeout w]) nodes)
| StepDeferUnresolvedPC pre w post leaves pending nodes :
    ro_pc_unresolved RO w ->
    ExplorerStep
      (mkExplorer (pre ++ w :: post) leaves pending nodes)
      (mkExplorer (pre ++ post) leaves (pending ++ [defer_work PendingUnresolvedPC w]) nodes).

Inductive ForwardRun : ExplorerState -> ExplorerState -> Prop :=
| RunRefl st : ForwardRun st st
| RunStep st1 st2 st3 :
    ExplorerStep st1 st2 ->
    ForwardRun st2 st3 ->
    ForwardRun st1 st3.

(** ** 3. Structural, Semantic & Pending-Provenance Invariants *)

Definition ExplorerSound (st : ExplorerState) : Prop :=
  (forall w, In w (exp_work st) ->
     forall u, legal_input A u -> wi_guard w u ->
       ExecNormalSteps A (wi_depth w) (init_state A u) (wi_events w u) (wi_state w u)) /\
  (forall lf, In lf (exp_leaves st) ->
     forall u, legal_input A u -> node_guard lf u ->
       ExecPrefix A (node_depth lf) (init_state A u)
         (mkHistory (node_events lf u) (node_outcome lf u)) (node_state lf u) /\
       is_terminal (node_outcome lf u) = true) /\
  (forall pf, In pf (exp_pending st) ->
     forall u, legal_input A u -> pend_guard pf u ->
       ExecNormalSteps A (pend_depth pf) (init_state A u) (pend_events pf u) (pend_state pf u)) /\
  (forall nd, In nd (exp_nodes st) ->
     forall u, legal_input A u -> node_guard nd u ->
       ExecPrefix A (node_depth nd) (init_state A u)
         (mkHistory (node_events nd u) (node_outcome nd u)) (node_state nd u)).

(** Every pending frontier in [exp_pending] carries an exact cause witness for
    its [pend_reason] (matched to an originating [WorkItem] at the same state). *)
Definition PendingCausesValid (st : ExplorerState) : Prop :=
  forall pf, In pf (exp_pending st) ->
    exists w,
      pend_node pf = wi_id w /\
      pend_depth pf = wi_depth w /\
      forall u, legal_input A u -> pend_guard pf u ->
        wi_guard w u /\
        pend_events pf u = wi_events w u /\
        pend_state pf u = wi_state w u /\
        PendingCause (pend_reason pf) w u.

Definition WorkInNodes (st : ExplorerState) : Prop :=
  forall w, In w (exp_work st) -> In (work_to_node w) (exp_nodes st).

Definition LeavesInNodes (st : ExplorerState) : Prop :=
  forall lf, In lf (exp_leaves st) -> In lf (exp_nodes st).

Definition ParentChainConsistent (st : ExplorerState) : Prop :=
  forall nd pid,
    In nd (exp_nodes st) ->
    node_parent nd = Some pid ->
    exists p,
      In p (exp_nodes st) /\
      node_id p = pid /\
      node_depth nd = S (node_depth p) /\
      forall u, legal_input A u -> node_guard nd u ->
        node_guard p u /\
        exists ev_step, node_events nd u = node_events p u ++ ev_step.

Definition PrefixCoveredByWork (st : ExplorerState) (u : Input) (n : nat) (h : Hist) (s_end : State) : Prop :=
  exists w rem h_rem,
    In w (exp_work st) /\
    wi_guard w u /\
    (wi_depth w + rem = n)%nat /\
    ExecPrefix A rem (wi_state w u) h_rem s_end /\
    h = append_events (wi_events w u) h_rem.

Definition PrefixCoveredByPending (st : ExplorerState) (u : Input) (n : nat) (h : Hist) (s_end : State) : Prop :=
  exists pf rem h_rem,
    In pf (exp_pending st) /\
    pend_guard pf u /\
    (pend_depth pf + rem = n)%nat /\
    ExecPrefix A rem (pend_state pf u) h_rem s_end /\
    h = append_events (pend_events pf u) h_rem.

Definition FrontierCovered (st : ExplorerState) : Prop :=
  forall u n h s_end,
    NativePrefix A u n h s_end ->
    (hist_outcome h = OutRunning /\
     exists nd, In nd (exp_nodes st) /\
       node_guard nd u /\
       node_events nd u = hist_events h /\
       node_outcome nd u = OutRunning /\
       node_state nd u = s_end) \/
    (exists lf, In lf (exp_leaves st) /\
       node_guard lf u /\
       mkHistory (node_events lf u) (node_outcome lf u) = h /\
       node_state lf u = s_end) \/
    PrefixCoveredByWork st u n h s_end \/
    PrefixCoveredByPending st u n h s_end.

Lemma exec_normal_steps_snoc k s0 ev s1 c ev_step s2 :
  ExecNormalSteps A k s0 ev s1 ->
  step A s1 c = StepNormal ev_step s2 ->
  ExecNormalSteps A (S k) s0 (ev ++ ev_step) s2.
Proof.
  intros H1 Hstep.
  replace (S k) with (k + 1)%nat by lia.
  eapply exec_normal_steps_trans; [exact H1|].
  rewrite <- (app_nil_r ev_step).
  eapply NormalStep; [exact Hstep | constructor].
Qed.

Lemma exec_normal_steps_to_prefix k s0 ev s1 :
  ExecNormalSteps A k s0 ev s1 ->
  ExecPrefix A k s0 (mkHistory ev OutRunning) s1.
Proof.
  intro H.
  replace k with (k + 0)%nat by lia.
  replace (mkHistory ev OutRunning) with (append_events ev empty_history)
    by (unfold append_events, empty_history; simpl; now rewrite app_nil_r).
  eapply exec_normal_then_prefix; [exact H | constructor].
Qed.

Lemma exec_normal_steps_snoc_finish k s0 ev s1 c ev_step act s2 :
  ExecNormalSteps A k s0 ev s1 ->
  step A s1 c = StepFinish ev_step act s2 ->
  ExecPrefix A (S k) s0 (mkHistory (ev ++ ev_step) (OutFinish act)) s2.
Proof.
  intros H1 Hstep.
  replace (S k) with (k + 1)%nat by lia.
  change (mkHistory (ev ++ ev_step) (OutFinish act))
    with (append_events ev (mkHistory ev_step (OutFinish act))).
  eapply exec_normal_then_prefix; [exact H1 | eapply ExecFinish; exact Hstep].
Qed.

Lemma exec_normal_steps_snoc_fault k s0 ev s1 c ev_step code off w s2 :
  ExecNormalSteps A k s0 ev s1 ->
  step A s1 c = StepFault ev_step code off w s2 ->
  ExecPrefix A (S k) s0 (mkHistory (ev ++ ev_step) (OutFault code off w)) s2.
Proof.
  intros H1 Hstep.
  replace (S k) with (k + 1)%nat by lia.
  change (mkHistory (ev ++ ev_step) (OutFault code off w))
    with (append_events ev (mkHistory ev_step (OutFault code off w))).
  eapply exec_normal_then_prefix; [exact H1 | eapply ExecFault; exact Hstep].
Qed.

(** ** 4. Proof of Invariant Initialization & Preservation *)

Lemma init_invariants :
  ExplorerSound init_explorer /\
  PendingCausesValid init_explorer /\
  WorkInNodes init_explorer /\
  LeavesInNodes init_explorer /\
  ParentChainConsistent init_explorer /\
  FrontierCovered init_explorer.
Proof.
  unfold ExplorerSound, PendingCausesValid, WorkInNodes, LeavesInNodes,
         ParentChainConsistent, FrontierCovered.
  split; [split; [|split; [|split]] | split; [|split; [|split; [|split]]]].
  - intros w [<-|[]] u Hleg _; simpl. constructor.
  - intros x Hx; simpl in Hx; contradiction.
  - intros x Hx; simpl in Hx; contradiction.
  - intros nd [<-|[]] u Hleg _; simpl. constructor.
  - intros pf Hpf; simpl in Hpf; contradiction.
  - intros w [<-|[]]; simpl; auto.
  - intros x Hx; simpl in Hx; contradiction.
  - intros nd pid [<-|[]] Hpar; simpl in Hpar; discriminate.
  - intros u n h s_end [Hleg Hexec].
    right; right; left.
    exists root_work, n, h. simpl.
    split_all; [left; reflexivity | exact Hleg | reflexivity | exact Hexec | destruct h; reflexivity].
Qed.

Lemma resolved_step_eq s c res :
  ResolvedStep s c res -> step A s c = res.
Proof.
  intros (meta & H). symmetry. eapply dispatch_resolved_exact; eauto.
Qed.

Lemma step_preserves_sound st1 st2 :
  ExplorerSound st1 ->
  ExplorerStep st1 st2 ->
  ExplorerSound st2.
Proof.
  intros (Hwork & Hleaves & Hpend & Hnodes) Hstep.
  unfold ExplorerSound.
  destruct Hstep as
    [pre w post leaves pending nodes next_work new_leaves new_pending Hsound _
    |pre w post leaves pending nodes Hbud
    |pre w post leaves pending nodes Hto
    |pre w post leaves pending nodes Hpcu].
  - destruct Hsound as (Hnw & Hnl & Hnp).
    assert (Hw_in : In w (pre ++ w :: post)) by (apply in_or_app; right; left; reflexivity).
    simpl in *.
    split_all.
    + intros w' Hin u Hleg Hg.
      apply in_app_or in Hin as [Hpre | Hin].
      * apply Hwork; [apply in_or_app; left; exact Hpre | exact Hleg | exact Hg].
      * apply in_app_or in Hin as [Hnew | Hpost].
        -- destruct (Hnw w' Hnew) as (_ & Hdep & Hstep').
           destruct (Hstep' u Hleg Hg) as (Hwg & c & ev & Hloc & Hev).
           apply resolved_step_eq in Hloc.
           rewrite Hdep, Hev.
           eapply exec_normal_steps_snoc; [apply Hwork; eauto | exact Hloc].
        -- apply Hwork; [apply in_or_app; right; right; exact Hpost | exact Hleg | exact Hg].
    + intros lf Hin u Hleg Hg.
      apply in_app_or in Hin as [Hold | Hnew].
      * apply Hleaves; assumption.
      * destruct (Hnl lf Hnew) as (_ & Hdep & Hstep').
        destruct (Hstep' u Hleg Hg) as (Hwg & [(c & ev & act & s1 & Hloc & Hev & Hout & Hst)
                                              |(c & ev & code & off & width & s1 & Hloc & Hev & Hout & Hst)]).
        -- apply resolved_step_eq in Hloc.
           rewrite Hdep, Hev, Hout, Hst. split; [|reflexivity].
           eapply exec_normal_steps_snoc_finish; [apply Hwork; eauto | exact Hloc].
        -- apply resolved_step_eq in Hloc.
           rewrite Hdep, Hev, Hout, Hst. split; [|reflexivity].
           eapply exec_normal_steps_snoc_fault; [apply Hwork; eauto | exact Hloc].
    + intros pf Hin u Hleg Hg.
      apply in_app_or in Hin as [Hold | Hnew].
      * apply Hpend; assumption.
      * destruct (Hnp pf Hnew) as (_ & Hdep & Hstep').
        destruct (Hstep' u Hleg Hg) as (Hwg & Hev & Hst & _).
        rewrite Hdep, Hev, Hst. apply Hwork; eauto.
    + intros nd Hin u Hleg Hg.
      apply in_app_or in Hin as [Hold | Hin].
      * apply Hnodes; assumption.
      * apply in_app_or in Hin as [Hmap | Hnew].
        -- apply in_map_iff in Hmap as (w' & <- & Hw').
           simpl in *.
           destruct (Hnw w' Hw') as (_ & Hdep & Hstep').
           destruct (Hstep' u Hleg Hg) as (Hwg & c & ev & Hloc & Hev).
           apply resolved_step_eq in Hloc.
           rewrite Hdep, Hev.
           apply exec_normal_steps_to_prefix.
           eapply exec_normal_steps_snoc; [apply Hwork; eauto | exact Hloc].
        -- destruct (Hnl nd Hnew) as (_ & Hdep & Hstep').
           destruct (Hstep' u Hleg Hg) as (Hwg & [(c & ev & act & s1 & Hloc & Hev & Hout & Hst)
                                                 |(c & ev & code & off & width & s1 & Hloc & Hev & Hout & Hst)]).
           ++ apply resolved_step_eq in Hloc.
              rewrite Hdep, Hev, Hout, Hst.
              eapply exec_normal_steps_snoc_finish; [apply Hwork; eauto | exact Hloc].
           ++ apply resolved_step_eq in Hloc.
              rewrite Hdep, Hev, Hout, Hst.
              eapply exec_normal_steps_snoc_fault; [apply Hwork; eauto | exact Hloc].
  - (* StepDeferBudget *)
    assert (Hw_in : In w (pre ++ w :: post)) by (apply in_or_app; right; left; reflexivity).
    simpl in *. split_all; try assumption.
    + intros w' Hin u Hleg Hg. apply in_app_or in Hin as [Hpre | Hpost];
      apply Hwork; [apply in_or_app; left; exact Hpre | exact Hleg | exact Hg
                   |apply in_or_app; right; right; exact Hpost | exact Hleg | exact Hg].
    + intros pf Hin u Hleg Hg. apply in_app_or in Hin as [Hold | [<- | []]];
      [apply Hpend; assumption | simpl in *; apply Hwork; eauto].
  - (* StepDeferTimeout *)
    assert (Hw_in : In w (pre ++ w :: post)) by (apply in_or_app; right; left; reflexivity).
    simpl in *. split_all; try assumption.
    + intros w' Hin u Hleg Hg. apply in_app_or in Hin as [Hpre | Hpost];
      apply Hwork; [apply in_or_app; left; exact Hpre | exact Hleg | exact Hg
                   |apply in_or_app; right; right; exact Hpost | exact Hleg | exact Hg].
    + intros pf Hin u Hleg Hg. apply in_app_or in Hin as [Hold | [<- | []]];
      [apply Hpend; assumption | simpl in *; apply Hwork; eauto].
  - (* StepDeferUnresolvedPC *)
    assert (Hw_in : In w (pre ++ w :: post)) by (apply in_or_app; right; left; reflexivity).
    simpl in *. split_all; try assumption.
    + intros w' Hin u Hleg Hg. apply in_app_or in Hin as [Hpre | Hpost];
      apply Hwork; [apply in_or_app; left; exact Hpre | exact Hleg | exact Hg
                   |apply in_or_app; right; right; exact Hpost | exact Hleg | exact Hg].
    + intros pf Hin u Hleg Hg. apply in_app_or in Hin as [Hold | [<- | []]];
      [apply Hpend; assumption | simpl in *; apply Hwork; eauto].
Qed.

Lemma step_preserves_pending_causes st1 st2 :
  PendingCausesValid st1 ->
  ExplorerStep st1 st2 ->
  PendingCausesValid st2.
Proof.
  intros Hpc Hstep pf Hin.
  destruct Hstep as
    [pre w post leaves pending nodes next_work new_leaves new_pending Hsound _
    |pre w post leaves pending nodes Hbud
    |pre w post leaves pending nodes Hto
    |pre w post leaves pending nodes Hpcu]; simpl in Hin;
    apply in_app_or in Hin as [Hold | Hnew]; try (apply Hpc; exact Hold).
  - destruct Hsound as (_ & _ & Hnp).
    exists w. apply Hnp; exact Hnew.
  - destruct Hnew as [<- | []]. exists w. simpl.
    split_all; [reflexivity | reflexivity | intros u _ Hg; split_all; auto].
  - destruct Hnew as [<- | []]. exists w. simpl.
    split_all; [reflexivity | reflexivity | intros u _ Hg; split_all; auto].
  - destruct Hnew as [<- | []]. exists w. simpl.
    split_all; [reflexivity | reflexivity | intros u _ Hg; split_all; auto].
Qed.

Lemma step_preserves_work_in_nodes st1 st2 :
  WorkInNodes st1 ->
  ExplorerStep st1 st2 ->
  WorkInNodes st2.
Proof.
  intros Hwin Hstep.
  destruct Hstep; simpl in *; intros w' Hin.
  - apply in_app_or in Hin as [Hpre | Hin].
    + apply in_or_app; left. apply Hwin. apply in_or_app; left; exact Hpre.
    + apply in_app_or in Hin as [Hnew | Hpost].
      * apply in_or_app; right; apply in_or_app; left. apply in_map; exact Hnew.
      * apply in_or_app; left. apply Hwin. apply in_or_app; right; right; exact Hpost.
  - apply in_app_or in Hin as [Hpre | Hpost]; apply Hwin;
      [apply in_or_app; left; exact Hpre | apply in_or_app; right; right; exact Hpost].
  - apply in_app_or in Hin as [Hpre | Hpost]; apply Hwin;
      [apply in_or_app; left; exact Hpre | apply in_or_app; right; right; exact Hpost].
  - apply in_app_or in Hin as [Hpre | Hpost]; apply Hwin;
      [apply in_or_app; left; exact Hpre | apply in_or_app; right; right; exact Hpost].
Qed.

Lemma step_preserves_leaves_in_nodes st1 st2 :
  LeavesInNodes st1 ->
  ExplorerStep st1 st2 ->
  LeavesInNodes st2.
Proof.
  intros Hlin Hstep.
  destruct Hstep; simpl in *; intros lf Hin; try (apply Hlin; exact Hin).
  apply in_app_or in Hin as [Hold | Hnew].
  - apply in_or_app; left; apply Hlin; exact Hold.
  - apply in_or_app; right; apply in_or_app; right; exact Hnew.
Qed.

Lemma step_preserves_parent_chain st1 st2 :
  WorkInNodes st1 ->
  ParentChainConsistent st1 ->
  ExplorerStep st1 st2 ->
  ParentChainConsistent st2.
Proof.
  intros Hwin Hpar Hstep.
  destruct Hstep as
    [pre w post leaves pending nodes next_work new_leaves new_pending Hsound _
    |pre w post leaves pending nodes _
    |pre w post leaves pending nodes _
    |pre w post leaves pending nodes _]; simpl in *; try exact Hpar.
  destruct Hsound as (Hnw & Hnl & _).
  assert (Hw_node : In (work_to_node w) nodes).
  { apply Hwin. apply in_or_app; right; left; reflexivity. }
  intros nd pid Hin Hnp.
  apply in_app_or in Hin as [Hold | Hin].
  - destruct (Hpar nd pid Hold Hnp) as (p & Hp & Hid & Hdep & Hext).
    exists p. split_all; [apply in_or_app; left; exact Hp | exact Hid | exact Hdep | exact Hext].
  - apply in_app_or in Hin as [Hmap | Hnew].
    + apply in_map_iff in Hmap as (w' & <- & Hw').
      destruct (Hnw w' Hw') as (Hpar' & Hdep' & Hstep').
      simpl in Hnp. rewrite Hpar' in Hnp. injection Hnp as <-.
      exists (work_to_node w). simpl.
      split_all; [apply in_or_app; left; exact Hw_node | reflexivity | exact Hdep' |].
      intros u Hleg Hg.
      destruct (Hstep' u Hleg Hg) as (Hwg & c & ev & _ & Hev).
      split; [exact Hwg | exists ev; exact Hev].
    + destruct (Hnl nd Hnew) as (Hpar' & Hdep' & Hstep').
      rewrite Hpar' in Hnp. injection Hnp as <-.
      exists (work_to_node w). simpl.
      split_all; [apply in_or_app; left; exact Hw_node | reflexivity | exact Hdep' |].
      intros u Hleg Hg.
      destruct (Hstep' u Hleg Hg) as (Hwg & [(c & ev & act & s1 & _ & Hev & _ & _)
                                            |(c & ev & code & off & width & s1 & _ & Hev & _ & _)]).
      * split; [exact Hwg | exists ev; exact Hev].
      * split; [exact Hwg | exists ev; exact Hev].
Qed.

Lemma step_preserves_frontier_coverage st1 st2 :
  WorkInNodes st1 ->
  FrontierCovered st1 ->
  ExplorerStep st1 st2 ->
  FrontierCovered st2.
Proof.
  intros Hwin Hcov Hstep.
  destruct Hstep as
    [pre w post leaves pending nodes next_work new_leaves new_pending Hsound Hexp
    |pre w post leaves pending nodes _
    |pre w post leaves pending nodes _
    |pre w post leaves pending nodes _].
  - destruct Hsound as (Hnw & Hnl & Hnp).
    assert (Hw_node : In (work_to_node w) nodes).
    { apply Hwin. apply in_or_app; right; left; reflexivity. }
    intros u n h s_end Hnat.
    pose proof (proj1 Hnat) as Hleg.
    destruct (Hcov u n h s_end Hnat) as
      [(Hout & nd & Hnd & Hng & Hnev & Hnout & Hns)
      |[(lf & Hlf & Hlfg & Hlfh & Hlfs)
       |[(w0 & rem & h_rem & Hw0 & Hw0g & Hdep & Hexec & Hh)
        |(pf & rem & h_rem & Hpf & Hpfg & Hdep & Hexec & Hh)]]]; simpl in *.
    + left. split; [exact Hout|].
      exists nd. split_all; [apply in_or_app; left; exact Hnd | assumption..].
    + right; left.
      exists lf. split_all; [apply in_or_app; left; exact Hlf | assumption..].
    + apply in_app_or in Hw0 as [Hpre | [<- | Hpost]].
      * right; right; left.
        exists w0, rem, h_rem.
        split_all; [apply in_or_app; left; exact Hpre | assumption..].
      * inversion Hexec as
          [s0
          |rem' s0 c ev s1 h2 s2 Hst Hrest
          |rem' s0 c ev act s1 Hst
          |rem' s0 c ev code off width s1 Hst]; subst.
        -- left. unfold append_events, empty_history; simpl. rewrite app_nil_r.
           split; [reflexivity|].
           exists (work_to_node w). simpl.
           split_all; [apply in_or_app; left; exact Hw_node | exact Hw0g | reflexivity | reflexivity | reflexivity].
        -- pose proof (Hexp u c Hleg Hw0g) as Hc.
           destruct (dispatch_at (wi_state w u) c) as [res meta | res meta | ] eqn:Hdisp.
           ++ pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_introl Hdisp)) as Hres.
              rewrite Hres, Hst in Hc.
              destruct Hc as [(w' & Hw' & Hw'g & Hw's & Hw'e) | (pf & Hpf & Hpfg)].
              ** right; right; left. destruct (Hnw w' Hw') as (_ & Hw'dep & _).
                 exists w', rem', h2. split_all;
                   [apply in_or_app; right; apply in_or_app; left; exact Hw'
                   |exact Hw'g | lia | rewrite Hw's; exact Hrest
                   |unfold append_events; destruct h2; simpl; rewrite Hw'e, app_assoc; reflexivity].
              ** right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
                 destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
                 exists pf, (S rem'), (append_events ev h2). split_all;
                   [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                   |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
           ++ pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_intror Hdisp)) as Hres.
              rewrite Hres, Hst in Hc.
              destruct Hc as [(w' & Hw' & Hw'g & Hw's & Hw'e) | (pf & Hpf & Hpfg)].
              ** right; right; left. destruct (Hnw w' Hw') as (_ & Hw'dep & _).
                 exists w', rem', h2. split_all;
                   [apply in_or_app; right; apply in_or_app; left; exact Hw'
                   |exact Hw'g | lia | rewrite Hw's; exact Hrest
                   |unfold append_events; destruct h2; simpl; rewrite Hw'e, app_assoc; reflexivity].
              ** right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
                 destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
                 exists pf, (S rem'), (append_events ev h2). split_all;
                   [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                   |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
           ++ destruct Hc as (pf & Hpf & Hpfg & _).
              right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
              destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
              exists pf, (S rem'), (append_events ev h2). split_all;
                [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
        -- pose proof (Hexp u c Hleg Hw0g) as Hc.
           destruct (dispatch_at (wi_state w u) c) as [res meta | res meta | ] eqn:Hdisp.
           ++ pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_introl Hdisp)) as Hres.
              rewrite Hres, Hst in Hc.
              destruct Hc as [(lf & Hlf & Hlfg & Hlfev & Hlfout & Hlfs) | (pf & Hpf & Hpfg)].
              ** right; left. exists lf. split_all;
                   [apply in_or_app; right; exact Hlf | exact Hlfg
                   |unfold append_events; simpl; rewrite Hlfev, Hlfout; reflexivity | exact Hlfs].
              ** right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
                 destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
                 exists pf, (S rem'), (mkHistory ev (OutFinish act)). split_all;
                   [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                   |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
           ++ pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_intror Hdisp)) as Hres.
              rewrite Hres, Hst in Hc.
              destruct Hc as [(lf & Hlf & Hlfg & Hlfev & Hlfout & Hlfs) | (pf & Hpf & Hpfg)].
              ** right; left. exists lf. split_all;
                   [apply in_or_app; right; exact Hlf | exact Hlfg
                   |unfold append_events; simpl; rewrite Hlfev, Hlfout; reflexivity | exact Hlfs].
              ** right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
                 destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
                 exists pf, (S rem'), (mkHistory ev (OutFinish act)). split_all;
                   [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                   |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
           ++ destruct Hc as (pf & Hpf & Hpfg & _).
              right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
              destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
              exists pf, (S rem'), (mkHistory ev (OutFinish act)). split_all;
                [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
        -- pose proof (Hexp u c Hleg Hw0g) as Hc.
           destruct (dispatch_at (wi_state w u) c) as [res meta | res meta | ] eqn:Hdisp.
           ++ pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_introl Hdisp)) as Hres.
              rewrite Hres, Hst in Hc.
              destruct Hc as [(lf & Hlf & Hlfg & Hlfev & Hlfout & Hlfs) | (pf & Hpf & Hpfg)].
              ** right; left. exists lf. split_all;
                   [apply in_or_app; right; exact Hlf | exact Hlfg
                   |unfold append_events; simpl; rewrite Hlfev, Hlfout; reflexivity | exact Hlfs].
              ** right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
                 destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
                 exists pf, (S rem'), (mkHistory ev (OutFault code off width)). split_all;
                   [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                   |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
           ++ pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_intror Hdisp)) as Hres.
              rewrite Hres, Hst in Hc.
              destruct Hc as [(lf & Hlf & Hlfg & Hlfev & Hlfout & Hlfs) | (pf & Hpf & Hpfg)].
              ** right; left. exists lf. split_all;
                   [apply in_or_app; right; exact Hlf | exact Hlfg
                   |unfold append_events; simpl; rewrite Hlfev, Hlfout; reflexivity | exact Hlfs].
              ** right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
                 destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
                 exists pf, (S rem'), (mkHistory ev (OutFault code off width)). split_all;
                   [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                   |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
           ++ destruct Hc as (pf & Hpf & Hpfg & _).
              right; right; right. destruct (Hnp pf Hpf) as (_ & Hpfdep & Hpfst).
              destruct (Hpfst u Hleg Hpfg) as (_ & Hpfev & Hpfstate & _).
              exists pf, (S rem'), (mkHistory ev (OutFault code off width)). split_all;
                [apply in_or_app; right; exact Hpf | exact Hpfg | lia
                |rewrite Hpfstate; exact Hexec | rewrite Hpfev; reflexivity].
      * right; right; left. exists w0, rem, h_rem.
        split_all; [apply in_or_app; right; apply in_or_app; right; exact Hpost | assumption..].
    + right; right; right. exists pf, rem, h_rem.
      split_all; [apply in_or_app; left; exact Hpf | assumption..].
  - (* StepDeferBudget *)
    intros u n h s_end Hnat.
    destruct (Hcov u n h s_end Hnat) as
      [Hnode | [Hleaf | [(w0 & rem & h_rem & Hw0 & Hw0g & Hdep & Hexec & Hh) | Hpend]]]; simpl in *;
      [left; exact Hnode | right; left; exact Hleaf | |].
    + apply in_app_or in Hw0 as [Hpre | [<- | Hpost]].
      * right; right; left. exists w0, rem, h_rem. split_all; [apply in_or_app; left; exact Hpre | assumption..].
      * right; right; right. exists (defer_work PendingBudget w), rem, h_rem. simpl.
        split_all; [apply in_or_app; right; left; reflexivity | assumption..].
      * right; right; left. exists w0, rem, h_rem. split_all; [apply in_or_app; right; exact Hpost | assumption..].
    + right; right; right. destruct Hpend as (pf & rem & h_rem & Hpf & Hpfg & Hdep & Hexec & Hh).
      exists pf, rem, h_rem. split_all; [apply in_or_app; left; exact Hpf | assumption..].
  - (* StepDeferTimeout *)
    intros u n h s_end Hnat.
    destruct (Hcov u n h s_end Hnat) as
      [Hnode | [Hleaf | [(w0 & rem & h_rem & Hw0 & Hw0g & Hdep & Hexec & Hh) | Hpend]]]; simpl in *;
      [left; exact Hnode | right; left; exact Hleaf | |].
    + apply in_app_or in Hw0 as [Hpre | [<- | Hpost]].
      * right; right; left. exists w0, rem, h_rem. split_all; [apply in_or_app; left; exact Hpre | assumption..].
      * right; right; right. exists (defer_work PendingTimeout w), rem, h_rem. simpl.
        split_all; [apply in_or_app; right; left; reflexivity | assumption..].
      * right; right; left. exists w0, rem, h_rem. split_all; [apply in_or_app; right; exact Hpost | assumption..].
    + right; right; right. destruct Hpend as (pf & rem & h_rem & Hpf & Hpfg & Hdep & Hexec & Hh).
      exists pf, rem, h_rem. split_all; [apply in_or_app; left; exact Hpf | assumption..].
  - (* StepDeferUnresolvedPC *)
    intros u n h s_end Hnat.
    destruct (Hcov u n h s_end Hnat) as
      [Hnode | [Hleaf | [(w0 & rem & h_rem & Hw0 & Hw0g & Hdep & Hexec & Hh) | Hpend]]]; simpl in *;
      [left; exact Hnode | right; left; exact Hleaf | |].
    + apply in_app_or in Hw0 as [Hpre | [<- | Hpost]].
      * right; right; left. exists w0, rem, h_rem. split_all; [apply in_or_app; left; exact Hpre | assumption..].
      * right; right; right. exists (defer_work PendingUnresolvedPC w), rem, h_rem. simpl.
        split_all; [apply in_or_app; right; left; reflexivity | assumption..].
      * right; right; left. exists w0, rem, h_rem. split_all; [apply in_or_app; right; exact Hpost | assumption..].
    + right; right; right. destruct Hpend as (pf & rem & h_rem & Hpf & Hpfg & Hdep & Hexec & Hh).
      exists pf, rem, h_rem. split_all; [apply in_or_app; left; exact Hpf | assumption..].
Qed.

Lemma forward_pending_monotone st1 st2 :
  ForwardRun st1 st2 ->
  forall pf, In pf (exp_pending st1) -> In pf (exp_pending st2).
Proof.
  induction 1 as [st | st1 st2 st3 Hstep _ IH]; intros pf Hin.
  - exact Hin.
  - apply IH. destruct Hstep; simpl in *; apply in_or_app; left; exact Hin.
Qed.

(** ** 5. Main Pillar 2 Theorems *)

Theorem forward_invariants st :
  ForwardRun init_explorer st ->
  ExplorerSound st /\
  PendingCausesValid st /\
  WorkInNodes st /\
  LeavesInNodes st /\
  ParentChainConsistent st /\
  FrontierCovered st.
Proof.
  intro Hrun.
  assert (Hgen : forall st1 st2,
    ForwardRun st1 st2 ->
    (ExplorerSound st1 /\ PendingCausesValid st1 /\ WorkInNodes st1 /\
     LeavesInNodes st1 /\ ParentChainConsistent st1 /\ FrontierCovered st1) ->
    (ExplorerSound st2 /\ PendingCausesValid st2 /\ WorkInNodes st2 /\
     LeavesInNodes st2 /\ ParentChainConsistent st2 /\ FrontierCovered st2)).
  { intros st1 st2 Hr. induction Hr as [s | s1 s2 s3 Hstep _ IH]; intro Hinv.
    - exact Hinv.
    - apply IH. destruct Hinv as (Hs & Hpc & Hw & Hl & Hp & Hf).
      split_all.
      + eapply step_preserves_sound; eauto.
      + eapply step_preserves_pending_causes; eauto.
      + eapply step_preserves_work_in_nodes; eauto.
      + eapply step_preserves_leaves_in_nodes; eauto.
      + eapply step_preserves_parent_chain; eauto.
      + eapply step_preserves_frontier_coverage; eauto. }
  apply (Hgen init_explorer st Hrun init_invariants).
Qed.

Theorem forward_soundness st :
  ForwardRun init_explorer st ->
  forall lf u,
    In lf (exp_leaves st) ->
    legal_input A u ->
    node_guard lf u ->
    O_P A u (mkHistory (node_events lf u) (node_outcome lf u)).
Proof.
  intros Hrun lf u Hlf Hleg Hg.
  destruct (forward_invariants st Hrun) as ((_ & Hleaves & _ & _) & _).
  destruct (Hleaves lf Hlf u Hleg Hg) as (Hexec & Hterm).
  exists (node_depth lf), (node_state lf u).
  split; [split; [exact Hleg | exact Hexec] | exact Hterm].
Qed.

(** Theorem 2.2 (Pending Cause Integrity — Closing B3):
    Every [PendingFrontier] in [exp_pending st] has an exact cause witness for
    its [pend_reason] (preventing silent or arbitrary reason mislabeling). *)
Theorem forward_pending_cause_sound st :
  ForwardRun init_explorer st ->
  PendingCausesValid st.
Proof.
  intro Hrun.
  destruct (forward_invariants st Hrun) as (_ & Hpc & _). exact Hpc.
Qed.

Theorem forward_frontier_coverage st :
  ForwardRun init_explorer st ->
  exp_work st = [] ->
  forall u n h s_end,
    NativePrefix A u n h s_end ->
    (hist_outcome h = OutRunning /\
     exists nd, In nd (exp_nodes st) /\
       node_guard nd u /\
       node_events nd u = hist_events h /\
       node_outcome nd u = OutRunning /\
       node_state nd u = s_end) \/
    (exists lf, In lf (exp_leaves st) /\
       node_guard lf u /\
       mkHistory (node_events lf u) (node_outcome lf u) = h /\
       node_state lf u = s_end) \/
    PrefixCoveredByPending st u n h s_end.
Proof.
  intros Hrun Hwork_nil u n h s_end Hnat.
  destruct (forward_invariants st Hrun) as (_ & _ & _ & _ & _ & Hcov).
  destruct (Hcov u n h s_end Hnat) as [Hnode | [Hleaf | [Hwork | Hpend]]].
  - left; exact Hnode.
  - right; left; exact Hleaf.
  - destruct Hwork as (w & _ & _ & Hw & _).
    rewrite Hwork_nil in Hw. contradiction.
  - right; right; exact Hpend.
Qed.

(** Theorem 2.3 (Anti-Counterexample No-Silent-Loss for [StepUnsupported] — Closing B3):
    Whenever the root state reaches [StepUnsupported] on a legal input [u],
    is NOT over budget / timed out / unresolved PC, and has a resolved 3-way
    relation, ANY completed [ForwardRun] ([exp_work st = []]) MUST emit a
    [PendingUnsupported] frontier covering [u] — ruling out Codex's B3
    [StepDefer ... PendingBudget] counterexample! *)
Theorem forward_unsupported_root_must_emit_pending st u c code :
  ForwardRun init_explorer st ->
  exp_work st = [] ->
  legal_input A u ->
  ~ ro_budget_exceeded RO root_work ->
  ~ ro_timed_out RO root_work ->
  ~ ro_pc_unresolved RO root_work ->
  dispatch_at (init_state A u) c <> OutcomeUnresolved A ->
  step A (init_state A u) c = StepUnsupported code ->
  exists pf,
    In pf (exp_pending st) /\
    pend_guard pf u /\
    pend_reason pf = PendingUnsupported.
Proof.
  intros Hrun Hempty Hleg Hnb Hnt Hnp Hrel Hunsup.
  inversion Hrun as [|st1 st2 st3 Hstep Hrest]; subst.
  - simpl in Hempty; discriminate.
  - inversion Hstep as
      [pre w post leaves pending nodes next_work new_leaves new_pending Hsound Hcov Heq1 Heq2
      |pre w post leaves pending nodes Hbud Heq1 Heq2
      |pre w post leaves pending nodes Hto Heq1 Heq2
      |pre w post leaves pending nodes Hpcu Heq1 Heq2].
    + assert (Hw : w = root_work).
      { destruct pre; simpl in Heq1; [injection Heq1 as <- _; reflexivity|].
        destruct pre; simpl in Heq1; discriminate. }
      subst w.
      pose proof (Hcov u c Hleg Hleg) as Hc. simpl in Hc.
      destruct (dispatch_at (init_state A u) c) as [res meta | res meta | ] eqn:Hdisp.
      * pose proof (dispatch_resolved_exact (init_state A u) c res meta (or_introl Hdisp)) as Hres.
        rewrite Hres, Hunsup in Hc.
        destruct Hc as (pf & Hpf & Hpfg & Hpfr).
        exists pf. split_all; [|exact Hpfg | exact Hpfr].
        eapply forward_pending_monotone; [exact Hrest | rewrite <- Heq2; simpl; exact Hpf].
      * pose proof (dispatch_resolved_exact (init_state A u) c res meta (or_intror Hdisp)) as Hres.
        rewrite Hres, Hunsup in Hc.
        destruct Hc as (pf & Hpf & Hpfg & Hpfr).
        exists pf. split_all; [|exact Hpfg | exact Hpfr].
        eapply forward_pending_monotone; [exact Hrest | rewrite <- Heq2; simpl; exact Hpf].
      * contradiction.
    + assert (Hw : w = root_work).
      { destruct pre; simpl in Heq1; [injection Heq1 as <- _; reflexivity|].
        destruct pre; simpl in Heq1; discriminate. }
      subst w. contradiction.
    + assert (Hw : w = root_work).
      { destruct pre; simpl in Heq1; [injection Heq1 as <- _; reflexivity|].
        destruct pre; simpl in Heq1; discriminate. }
      subst w. contradiction.
    + assert (Hw : w = root_work).
      { destruct pre; simpl in Heq1; [injection Heq1 as <- _; reflexivity|].
        destruct pre; simpl in Heq1; discriminate. }
      subst w. contradiction.
Qed.

Theorem forward_no_silent_loss_unsupported
    pre w post leaves pending nodes next_work new_leaves new_pending st_final u c r :
  let st2 := mkExplorer (pre ++ next_work ++ post) (leaves ++ new_leaves)
               (pending ++ new_pending) (nodes ++ map work_to_node next_work ++ new_leaves) in
  ExpansionCovers w next_work new_leaves new_pending ->
  ForwardRun st2 st_final ->
  legal_input A u ->
  wi_guard w u ->
  dispatch_at (wi_state w u) c <> OutcomeUnresolved A ->
  step A (wi_state w u) c = StepUnsupported r ->
  exists pf,
    In pf (exp_pending st_final) /\
    pend_guard pf u /\
    pend_reason pf = PendingUnsupported.
Proof.
  intros st2 Hcov Hrun Hleg Hwg Hrel Hunsup.
  pose proof (Hcov u c Hleg Hwg) as Hc.
  destruct (dispatch_at (wi_state w u) c) as [res meta | res meta | ] eqn:Hdisp; [| |contradiction].
  - pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_introl Hdisp)) as Hres.
    rewrite Hres, Hunsup in Hc.
    destruct Hc as (pf & Hpf & Hpfg & Hpfr).
    exists pf. split_all; [|exact Hpfg | exact Hpfr].
    eapply forward_pending_monotone; [exact Hrun | simpl; apply in_or_app; right; exact Hpf].
  - pose proof (dispatch_resolved_exact (wi_state w u) c res meta (or_intror Hdisp)) as Hres.
    rewrite Hres, Hunsup in Hc.
    destruct Hc as (pf & Hpf & Hpfg & Hpfr).
    exists pf. split_all; [|exact Hpfg | exact Hpfr].
    eapply forward_pending_monotone; [exact Hrun | simpl; apply in_or_app; right; exact Hpf].
Qed.

(** Theorem 2.4 (No Misclassification of Pending Reasons as Program Faults):
    1. Every [OutFault] leaf in [exp_leaves] is backed by a concrete [ExecPrefix]
       fault trace;
    2. If every choice at [init_state A u] returns [StepUnsupported], NO leaf
       in [exp_leaves] can EVER hold on [u] (in particular, NEVER [OutFault]!). *)
Theorem forward_fault_leaf_is_concrete_fault st :
  ForwardRun init_explorer st ->
  forall lf u code off width,
    In lf (exp_leaves st) ->
    legal_input A u ->
    node_guard lf u ->
    node_outcome lf u = OutFault code off width ->
    ExecPrefix A (node_depth lf) (init_state A u)
      (mkHistory (node_events lf u) (OutFault code off width)) (node_state lf u).
Proof.
  intros Hrun lf u code off width Hlf Hleg Hg Hout.
  destruct (forward_invariants st Hrun) as ((_ & Hleaves & _ & _) & _).
  destruct (Hleaves lf Hlf u Hleg Hg) as (Hexec & _).
  rewrite Hout in Hexec. exact Hexec.
Qed.

Lemma exec_prefix_terminal_needs_supported_step n s h s' :
  ExecPrefix A n s h s' ->
  is_terminal (hist_outcome h) = true ->
  exists c, match step A s c with StepUnsupported _ => False | _ => True end.
Proof.
  intros Hexec Hterm.
  destruct Hexec as [s|n s c ev s1 h2 s2 Hst _|n s c ev act s1 Hst|n s c ev code off w s1 Hst];
    simpl in Hterm; [discriminate | | |];
    exists c; rewrite Hst; exact I.
Qed.

Theorem forward_unsupported_never_fault_leaf st u :
  ForwardRun init_explorer st ->
  legal_input A u ->
  (forall c, exists code, step A (init_state A u) c = StepUnsupported code) ->
  forall lf, In lf (exp_leaves st) -> ~ node_guard lf u.
Proof.
  intros Hrun Hleg Hunsup lf Hlf Hg.
  destruct (forward_invariants st Hrun) as ((_ & Hleaves & _ & _) & _).
  destruct (Hleaves lf Hlf u Hleg Hg) as (Hexec & Hterm).
  destruct (exec_prefix_terminal_needs_supported_step _ _ _ _ Hexec Hterm) as [c Hsup].
  destruct (Hunsup c) as [rc Hrc].
  rewrite Hrc in Hsup. exact Hsup.
Qed.

(** Theorem 2.5 (Backward Completeness Derived from [forward_frontier_coverage]): *)
Theorem forward_completeness_terminal st :
  ForwardRun init_explorer st ->
  exp_work st = [] ->
  exp_pending st = [] ->
  forall u h,
    O_P A u h ->
    exists lf,
      In lf (exp_leaves st) /\
      node_guard lf u /\
      mkHistory (node_events lf u) (node_outcome lf u) = h.
Proof.
  intros Hrun Hwork_nil Hpend_nil u h (n & s_end & Hnat & Hterm).
  destruct (forward_frontier_coverage st Hrun Hwork_nil u n h s_end Hnat)
    as [(Hout & _) | [(lf & Hlf & Hlfg & Hlfh & _) | Hpend]].
  - rewrite Hout in Hterm. discriminate.
  - exists lf. split_all; assumption.
  - destruct Hpend as (pf & _ & _ & Hpf & _).
    rewrite Hpend_nil in Hpf. contradiction.
Qed.

(** Corollary 2.6 (Non-Vacuous Completeness over Bounded Terminating Legal Domain):
    Under the strengthened [TerminatingOn A u] (which guarantees at least one
    concrete terminal execution exists!), when [exp_work = []] and [exp_pending = []],
    there EXISTS a concrete leaf witnessing [u], AND every execution of length
    [>= bound] terminates and is witnessed by an exact leaf in [exp_leaves st]. *)
Corollary forward_completeness_terminating st :
  ForwardRun init_explorer st ->
  exp_work st = [] ->
  exp_pending st = [] ->
  forall u,
    legal_input A u ->
    TerminatingOn A u ->
    (exists lf, In lf (exp_leaves st) /\ node_guard lf u) /\
    exists bound : nat,
      forall n h s_end,
        ExecPrefix A n (init_state A u) h s_end ->
        (bound <= n)%nat ->
        exists lf,
          In lf (exp_leaves st) /\
          node_guard lf u /\
          mkHistory (node_events lf u) (node_outcome lf u) = h.
Proof.
  intros Hrun Hwork_nil Hpend_nil u Hleg (bound & (n0 & h0 & s0 & _ & Hexec0 & Hterm0) & Hterm).
  split.
  - destruct (forward_completeness_terminal st Hrun Hwork_nil Hpend_nil u h0) as (lf & Hlf & Hg & _).
    + exists n0, s0. split; [split; assumption | exact Hterm0].
    + exists lf; split; assumption.
  - exists bound. intros n h s_end Hexec Hge.
    eapply forward_completeness_terminal; eauto.
    exists n, s_end. split; [split; [exact Hleg | exact Hexec] | eapply Hterm; eauto].
Qed.

End Exploration.

End ForwardForest.
