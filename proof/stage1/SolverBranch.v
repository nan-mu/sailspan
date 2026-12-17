(** * Concrete Local Obligation 2: Unidirectional [Arrival::decide], Checkpoints & SSA Freshness ([SolverBranch])

    Faithfully mechanizes [src/whole_model/xdp/runtime.rs:28-55] and
    [src/whole_model/local_native.rs:856-869]:
    1. Multi-decision solver checkpoints [(SolverCheckpoint)] with an explicit
       [cp_known_sat : bool] flag and SSA symbol counter [cp_next_sym : nat];
    2. Explicit SSA freshness predicate [DependsBelow next_sym P] proving that
       [define_const_ssa] introducing fresh symbol [v >= next_sym] preserves
       exact satisfiability of all prior assertions;
    3. Unidirectional [decide_opt_step]: when [cp_known_sat = true] and the
       oracle proves [g] UNSAT, the negated checkpoint [(~g)] is guaranteed SAT
       without a redundant second solver call, preserving the [CheckpointInv]
       invariant across arbitrary multi-decision sequences ([decide_seq_preserves_inv]);
    4. Explicit [PendingUnknown] emission (NEVER [ValidOutcome = True]!):
       whenever the oracle returns [OracleUnknown] on either [g] or [~g],
       [decide_opt_step] explicitly records a [PendingUnknown] checkpoint
       covering every satisfying environment of the undecided branch
       ([decide_opt_step_covers], [decide_opt_unknown_emits_pending]);
    5. Exact equivalence to the two-query reference [decide_ref_step] whenever
       the oracle is complete on the query ([decide_opt_equals_ref_complete]).

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Module SolverBranch.

Section CheckpointedSolver.

Variable Val : Type.

(** Symbolic environment mapping SSA symbol ids [nat] to concrete values. *)
Definition Env := nat -> Val.
Definition Formula := Env -> Prop.

Definition Sat (phi : Formula) : Prop := exists e, phi e.
Definition Unsat (phi : Formula) : Prop := forall e, ~ phi e.

Definition conj_f (a b : Formula) : Formula := fun e => a e /\ b e.
Definition neg_f (a : Formula) : Formula := fun e => ~ a e.

Lemma sat_and_unsat_implies_neg_sat (phi g : Formula) :
  Sat phi -> Unsat (conj_f phi g) -> Sat (conj_f phi (neg_f g)).
Proof.
  intros [e Hphi] Hunsat.
  exists e. split; [exact Hphi | intro Hg; exact (Hunsat e (conj Hphi Hg))].
Qed.

(** SSA freshness: formula [phi] only inspects symbols with id [< bound]. *)
Definition DependsBelow (bound : nat) (phi : Formula) : Prop :=
  forall e1 e2, (forall i, (i < bound)%nat -> e1 i = e2 i) -> (phi e1 <-> phi e2).

Definition update_env (e : Env) (sym : nat) (v : Val) : Env :=
  fun i => if Nat.eqb i sym then v else e i.

Lemma depends_below_mono b1 b2 phi :
  (b1 <= b2)%nat -> DependsBelow b1 phi -> DependsBelow b2 phi.
Proof.
  intros Hle Hdep e1 e2 Hagree.
  apply Hdep. intros i Hi. apply Hagree. lia.
Qed.

Lemma depends_below_conj b phi g :
  DependsBelow b phi -> DependsBelow b g -> DependsBelow b (conj_f phi g).
Proof.
  intros Hp Hg e1 e2 Hagree. unfold conj_f.
  rewrite (Hp e1 e2 Hagree), (Hg e1 e2 Hagree). reflexivity.
Qed.

Lemma depends_below_neg b g :
  DependsBelow b g -> DependsBelow b (neg_f g).
Proof.
  intros Hg e1 e2 Hagree. unfold neg_f.
  rewrite (Hg e1 e2 Hagree). reflexivity.
Qed.

(** Checkpointed solver state matching [Arrival] ([xdp/runtime.rs:28-55]). *)
Record SolverCheckpoint : Type := mkCheckpoint {
  cp_phi : Formula;
  cp_known_sat : bool;
  cp_next_sym : nat;
}.

(** Core solver checkpoint invariant:
    - [cp_known_sat = true -> Sat cp_phi];
    - all assertions in [cp_phi] only refer to symbols [< cp_next_sym]. *)
Definition CheckpointInv (cp : SolverCheckpoint) : Prop :=
  (cp_known_sat cp = true -> Sat (cp_phi cp)) /\
  DependsBelow (cp_next_sym cp) (cp_phi cp).

(** Introducing a fresh SSA [define_const] binding [sym = rhs(e)] at [cp_next_sym]. *)
Definition define_const_ssa (cp : SolverCheckpoint) (rhs : Env -> Val) : SolverCheckpoint :=
  let sym := cp_next_sym cp in
  mkCheckpoint
    (conj_f (cp_phi cp) (fun e => e sym = rhs e))
    (cp_known_sat cp)
    (S sym).

Definition ExprDependsBelow (bound : nat) (rhs : Env -> Val) : Prop :=
  forall e1 e2, (forall i, (i < bound)%nat -> e1 i = e2 i) -> rhs e1 = rhs e2.

(** Theorem 2.1 (SSA Fresh [define_const] Preserves Satisfiability & Invariant):
    Binding fresh symbol [cp_next_sym] to any expression [rhs] over existing
    symbols [< cp_next_sym] preserves [CheckpointInv] (including [cp_known_sat]). *)
Theorem define_const_ssa_preserves_inv cp rhs :
  CheckpointInv cp ->
  ExprDependsBelow (cp_next_sym cp) rhs ->
  CheckpointInv (define_const_ssa cp rhs).
Proof.
  intros [Hsat Hdep] Hrhs.
  unfold define_const_ssa, CheckpointInv; simpl.
  split.
  - intro Hk. destruct (Hsat Hk) as [e Hphi].
    exists (update_env e (cp_next_sym cp) (rhs e)).
    unfold conj_f, update_env.
    assert (Hagree : forall i, (i < cp_next_sym cp)%nat ->
              (if Nat.eqb i (cp_next_sym cp) then rhs e else e i) = e i).
    { intros i Hi. destruct (Nat.eqb i (cp_next_sym cp)) eqn:Heq; [apply Nat.eqb_eq in Heq; lia | reflexivity]. }
    split.
    + apply (proj2 (Hdep _ e Hagree)). exact Hphi.
    + rewrite Nat.eqb_refl. symmetry. apply Hrhs. exact Hagree.
  - intros e1 e2 Hagree. unfold conj_f.
    assert (Hsub : forall i, (i < cp_next_sym cp)%nat -> e1 i = e2 i).
    { intros i Hi. apply Hagree. lia. }
    rewrite (Hdep e1 e2 Hsub), (Hrhs e1 e2 Hsub), (Hagree (cp_next_sym cp) ltac:(lia)).
    reflexivity.
Qed.

(** Sound SMT solver oracle result. *)
Inductive OracleRes : Type :=
| OracleSat : OracleRes
| OracleUnsat : OracleRes
| OracleUnknown : OracleRes.

Record SoundOracle : Type := mkOracle {
  query : Formula -> OracleRes;
  query_sat_sound : forall p, query p = OracleSat -> Sat p;
  query_unsat_sound : forall p, query p = OracleUnsat -> Unsat p;
}.

(** Concrete output of one [Arrival::decide] step:
    - [step_active]: resolved satisfiable child checkpoints (0, 1, or 2 branches);
    - [step_pending]: explicit unresolved [PendingUnknown] checkpoints emitted
      whenever the oracle returned [OracleUnknown]. *)
Record DecideResult : Type := mkDecideResult {
  dec_active : list SolverCheckpoint;
  dec_pending : list SolverCheckpoint;
}.

Definition child_true (cp : SolverCheckpoint) (g : Formula) (ksat : bool) : SolverCheckpoint :=
  mkCheckpoint (conj_f (cp_phi cp) g) ksat (cp_next_sym cp).

Definition child_false (cp : SolverCheckpoint) (g : Formula) (ksat : bool) : SolverCheckpoint :=
  mkCheckpoint (conj_f (cp_phi cp) (neg_f g)) ksat (cp_next_sym cp).

(** Optimized unidirectional [Arrival::decide] ([xdp/runtime.rs:42-55]):
    when [cp_known_sat = true] and [g] is [OracleUnsat], skip querying [~g]
    and emit [child_false cp g true] directly; whenever ANY needed query returns
    [OracleUnknown], explicitly emit the undecided branch(es) into [dec_pending]! *)
Definition decide_opt_step (O : SoundOracle) (cp : SolverCheckpoint) (g : Formula)
    : DecideResult :=
  match query O (conj_f (cp_phi cp) g) with
  | OracleSat =>
      match query O (conj_f (cp_phi cp) (neg_f g)) with
      | OracleSat => mkDecideResult [child_true cp g true; child_false cp g true] []
      | OracleUnsat => mkDecideResult [child_true cp g true] []
      | OracleUnknown => mkDecideResult [child_true cp g true] [child_false cp g false]
      end
  | OracleUnsat =>
      if cp_known_sat cp then
        (* Unidirectional short-circuit: parent is known SAT and [g] is UNSAT => [~g] is SAT! *)
        mkDecideResult [child_false cp g true] []
      else
        match query O (conj_f (cp_phi cp) (neg_f g)) with
        | OracleSat => mkDecideResult [child_false cp g true] []
        | OracleUnsat => mkDecideResult [] []
        | OracleUnknown => mkDecideResult [] [child_false cp g false]
        end
  | OracleUnknown =>
      match query O (conj_f (cp_phi cp) (neg_f g)) with
      | OracleSat => mkDecideResult [child_false cp g true] [child_true cp g false]
      | OracleUnsat => mkDecideResult [] [child_true cp g false]
      | OracleUnknown => mkDecideResult [] [child_true cp g false; child_false cp g false]
      end
  end.

(** Reference two-query [decide_ref_step] (always checks both [g] and [~g]). *)
Definition decide_ref_step (O : SoundOracle) (cp : SolverCheckpoint) (g : Formula)
    : DecideResult :=
  match query O (conj_f (cp_phi cp) g), query O (conj_f (cp_phi cp) (neg_f g)) with
  | OracleSat, OracleSat => mkDecideResult [child_true cp g true; child_false cp g true] []
  | OracleSat, OracleUnsat => mkDecideResult [child_true cp g true] []
  | OracleSat, OracleUnknown => mkDecideResult [child_true cp g true] [child_false cp g false]
  | OracleUnsat, OracleSat => mkDecideResult [child_false cp g true] []
  | OracleUnsat, OracleUnsat => mkDecideResult [] []
  | OracleUnsat, OracleUnknown => mkDecideResult [] [child_false cp g false]
  | OracleUnknown, OracleSat => mkDecideResult [child_false cp g true] [child_true cp g false]
  | OracleUnknown, OracleUnsat => mkDecideResult [] [child_true cp g false]
  | OracleUnknown, OracleUnknown => mkDecideResult [] [child_true cp g false; child_false cp g false]
  end.

(** Theorem 2.2 (Invariant Preservation for [decide_opt_step]):
    Every active AND every pending checkpoint emitted by [decide_opt_step]
    satisfies [CheckpointInv]. *)
Theorem decide_opt_step_preserves_inv O cp g :
  CheckpointInv cp ->
  DependsBelow (cp_next_sym cp) g ->
  (forall c, In c (dec_active (decide_opt_step O cp g)) -> CheckpointInv c) /\
  (forall c, In c (dec_pending (decide_opt_step O cp g)) -> CheckpointInv c).
Proof.
  intros [Hsat Hdep] Hg.
  assert (Hdt : DependsBelow (cp_next_sym cp) (conj_f (cp_phi cp) g))
    by (apply depends_below_conj; assumption).
  assert (Hdf : DependsBelow (cp_next_sym cp) (conj_f (cp_phi cp) (neg_f g)))
    by (apply depends_below_conj; [exact Hdep | apply depends_below_neg; exact Hg]).
  unfold decide_opt_step.
  destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1;
  try (destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2).
  - (* Sat, Sat *)
    simpl; split; intros c Hin.
    + destruct Hin as [<- | [<- | []]]; split; simpl; try assumption;
      intros _; [eapply (query_sat_sound O); exact Hq1 | eapply (query_sat_sound O); exact Hq2].
    + contradiction.
  - (* Sat, Unsat *)
    simpl; split; intros c Hin.
    + destruct Hin as [<- | []]; split; simpl; try assumption.
      intros _. eapply (query_sat_sound O); exact Hq1.
    + contradiction.
  - (* Sat, Unknown *)
    simpl; split; intros c Hin; destruct Hin as [<- | []]; split; simpl; try assumption.
    + intros _. eapply (query_sat_sound O); exact Hq1.
    + intro H; discriminate.
  - (* Unsat: short-circuit when [cp_known_sat = true] *)
    destruct (cp_known_sat cp) eqn:Hks.
    + simpl; split; intros c Hin; [|contradiction].
      destruct Hin as [<- | []]; split; simpl; try assumption.
      intros _. apply sat_and_unsat_implies_neg_sat.
      * apply Hsat; reflexivity.
      * apply (query_unsat_sound O); exact Hq1.
    + simpl; split; intros c Hin;
        try contradiction; destruct Hin as [<- | []]; split; simpl; try assumption.
      intros _. eapply (query_sat_sound O); exact Hq2.
  - (* Unsat, Unsat *)
    destruct (cp_known_sat cp) eqn:Hks.
    + simpl; split; intros c Hin; [|contradiction].
      destruct Hin as [<- | []]; split; simpl; try assumption.
      intros _. apply sat_and_unsat_implies_neg_sat.
      * apply Hsat; reflexivity.
      * apply (query_unsat_sound O); exact Hq1.
    + simpl; split; intros c Hin; contradiction.
  - (* Unsat, Unknown *)
    destruct (cp_known_sat cp) eqn:Hks.
    + simpl; split; intros c Hin; [|contradiction].
      destruct Hin as [<- | []]; split; simpl; try assumption.
      intros _. apply sat_and_unsat_implies_neg_sat.
      * apply Hsat; reflexivity.
      * apply (query_unsat_sound O); exact Hq1.
    + simpl; split; intros c Hin; [contradiction|].
      destruct Hin as [<- | []]; split; simpl; try assumption.
      intro H; discriminate.
  - (* Unknown, Sat *)
    simpl; split; intros c Hin; destruct Hin as [<- | []]; split; simpl; try assumption.
    + intros _. eapply (query_sat_sound O); exact Hq2.
    + intro H; discriminate.
  - (* Unknown, Unsat *)
    simpl; split; intros c Hin; [contradiction|].
    destruct Hin as [<- | []]; split; simpl; try assumption; intro H; discriminate.
  - (* Unknown, Unknown *)
    simpl; split; intros c Hin; [contradiction|].
    destruct Hin as [<- | [<- | []]]; split; simpl; try assumption; intro H; discriminate.
Qed.

(** Theorem 2.3 (Exact Coverage of Concrete Environments, Including [OracleUnknown]):
    For every environment [e] satisfying [cp_phi cp] and every decidable guard
    truth value [(g e \/ ~ g e)]:
    [e] is covered by either an active child checkpoint OR an emitted
    [PendingUnknown] checkpoint (zero silent loss on [OracleUnknown]!). *)
Theorem decide_opt_step_covers O cp g e :
  cp_phi cp e ->
  (g e \/ ~ g e) ->
  (exists c, In c (dec_active (decide_opt_step O cp g)) /\ cp_phi c e) \/
  (exists c, In c (dec_pending (decide_opt_step O cp g)) /\ cp_phi c e).
Proof.
  intros Hphi Hdec.
  unfold decide_opt_step.
  destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1.
  - destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2.
    + destruct Hdec as [Hg | Hng].
      * left. exists (child_true cp g true); simpl; unfold conj_f; auto.
      * left. exists (child_false cp g true); simpl; unfold conj_f, neg_f; auto.
    + destruct Hdec as [Hg | Hng].
      * left. exists (child_true cp g true); simpl; unfold conj_f; auto.
      * exfalso. exact (query_unsat_sound O _ Hq2 e (conj Hphi Hng)).
    + destruct Hdec as [Hg | Hng].
      * left. exists (child_true cp g true); simpl; unfold conj_f; auto.
      * right. exists (child_false cp g false); simpl; unfold conj_f, neg_f; auto.
  - destruct Hdec as [Hg | Hng].
    + exfalso. exact (query_unsat_sound O _ Hq1 e (conj Hphi Hg)).
    + destruct (cp_known_sat cp).
      * left. exists (child_false cp g true); simpl; unfold conj_f, neg_f; auto.
      * destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2.
        -- left. exists (child_false cp g true); simpl; unfold conj_f, neg_f; auto.
        -- exfalso. exact (query_unsat_sound O _ Hq2 e (conj Hphi Hng)).
        -- right. exists (child_false cp g false); simpl; unfold conj_f, neg_f; auto.
  - destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2.
    + destruct Hdec as [Hg | Hng].
      * right. exists (child_true cp g false); simpl; unfold conj_f; auto.
      * left. exists (child_false cp g true); simpl; unfold conj_f, neg_f; auto.
    + destruct Hdec as [Hg | Hng].
      * right. exists (child_true cp g false); simpl; unfold conj_f; auto.
      * exfalso. exact (query_unsat_sound O _ Hq2 e (conj Hphi Hng)).
    + destruct Hdec as [Hg | Hng].
      * right. exists (child_true cp g false); simpl; unfold conj_f; auto.
      * right. exists (child_false cp g false); simpl; unfold conj_f, neg_f; auto.
Qed.

(** Theorem 2.4 (Non-Empty Explicit [PendingUnknown] on Oracle Unknown):
    Whenever the oracle returns [OracleUnknown] on [g], [dec_pending] is
    guaranteed to contain [child_true cp g false]; whenever [cp_known_sat = false]
    (or [g] is not UNSAT) and the oracle returns [OracleUnknown] on [~g],
    [dec_pending] is guaranteed to contain [child_false cp g false]. *)
Theorem decide_opt_unknown_emits_pending O cp g :
  (query O (conj_f (cp_phi cp) g) = OracleUnknown ->
     In (child_true cp g false) (dec_pending (decide_opt_step O cp g))) /\
  ((query O (conj_f (cp_phi cp) g) <> OracleUnsat \/ cp_known_sat cp = false) ->
   query O (conj_f (cp_phi cp) (neg_f g)) = OracleUnknown ->
     In (child_false cp g false) (dec_pending (decide_opt_step O cp g))).
Proof.
  split.
  - intro Hq1. unfold decide_opt_step. rewrite Hq1.
    destruct (query O (conj_f (cp_phi cp) (neg_f g))); simpl; auto.
  - intros Hcond Hq2. unfold decide_opt_step.
    destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1; rewrite Hq2; simpl; auto.
    destruct (cp_known_sat cp) eqn:Hks.
    + destruct Hcond as [Hneq | Hfalse]; [contradiction | discriminate].
    + simpl; auto.
Qed.

(** Theorem 2.5 (Exact Equivalence to Two-Query Reference on Complete Oracle):
    When the oracle does not return [OracleUnknown] on [~g], [decide_opt_step]
    produces the exact same active and pending checkpoints as [decide_ref_step]. *)
Theorem decide_opt_equals_ref_complete O cp g :
  CheckpointInv cp ->
  query O (conj_f (cp_phi cp) (neg_f g)) <> OracleUnknown ->
  decide_opt_step O cp g = decide_ref_step O cp g.
Proof.
  intros [Hsat _] Hnunk.
  unfold decide_opt_step, decide_ref_step.
  destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1; [reflexivity | | reflexivity].
  destruct (cp_known_sat cp) eqn:Hks; [|reflexivity].
  destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2; [reflexivity | | contradiction].
  exfalso.
  destruct (sat_and_unsat_implies_neg_sat _ _ (Hsat eq_refl) (query_unsat_sound O _ Hq1)) as [e He].
  exact (query_unsat_sound O _ Hq2 e He).
Qed.

(** ** Multi-Decision Frontier Execution ([decide_seq]) *)

Fixpoint decide_seq (O : SoundOracle) (active pending : list SolverCheckpoint)
    (guards : list Formula) : list SolverCheckpoint * list SolverCheckpoint :=
  match guards with
  | [] => (active, pending)
  | g :: rest =>
      let results := map (fun cp => decide_opt_step O cp g) active in
      let next_active := flat_map dec_active results in
      let new_pending := flat_map dec_pending results in
      decide_seq O next_active (pending ++ new_pending) rest
  end.

(** Theorem 2.6 (Inductive Invariant Preservation Across Multi-Decision Sequences):
    Starting from any checkpoint frontier satisfying [CheckpointInv], running
    any sequence of [decide_opt_step] decisions preserves [CheckpointInv] on
    every resulting active AND pending checkpoint. *)
Theorem decide_seq_preserves_inv O guards :
  forall active pending,
    (forall cp, In cp active -> CheckpointInv cp) ->
    (forall cp, In cp pending -> CheckpointInv cp) ->
    (forall cp g, In cp active -> In g guards -> DependsBelow (cp_next_sym cp) g) ->
    let '(act', pend') := decide_seq O active pending guards in
    (forall cp, In cp act' -> CheckpointInv cp) /\
    (forall cp, In cp pend' -> CheckpointInv cp).
Proof.
  induction guards as [|g rest IH]; intros active pending Hact Hpend Hdep; simpl.
  - split; assumption.
  - apply IH.
    + intros cp Hin. apply in_flat_map in Hin as (res & Hres & Hcp).
      apply in_map_iff in Hres as (parent & <- & Hpar).
      eapply (proj1 (decide_opt_step_preserves_inv O parent g (Hact parent Hpar)
                       (Hdep parent g Hpar (or_introl eq_refl)))).
      exact Hcp.
    + intros cp Hin. apply in_app_or in Hin as [Hold | Hnew].
      * apply Hpend; exact Hold.
      * apply in_flat_map in Hnew as (res & Hres & Hcp).
        apply in_map_iff in Hres as (parent & <- & Hpar).
        eapply (proj2 (decide_opt_step_preserves_inv O parent g (Hact parent Hpar)
                         (Hdep parent g Hpar (or_introl eq_refl)))).
        exact Hcp.
    + intros cp g' Hin Hg'.
      apply in_flat_map in Hin as (res & Hres & Hcp).
      apply in_map_iff in Hres as (parent & <- & Hpar).
      assert (Hsym : cp_next_sym cp = cp_next_sym parent).
      { unfold decide_opt_step in Hcp.
        destruct (query O (conj_f (cp_phi parent) g));
          try (destruct (cp_known_sat parent));
          try (destruct (query O (conj_f (cp_phi parent) (neg_f g))));
          simpl in Hcp; repeat (destruct Hcp as [<- | Hcp]; [reflexivity|]); contradiction. }
      rewrite Hsym. apply Hdep; [exact Hpar | right; exact Hg'].
Qed.

End CheckpointedSolver.

End SolverBranch.
