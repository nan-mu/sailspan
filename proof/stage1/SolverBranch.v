(** * Concrete Local Obligation 2: Unidirectional [Arrival::decide], Checkpoints,
      SSA Freshness & Exact Rust Early-Exit [UNKNOWN] Semantics ([SolverBranch])

    Models decisions in [src/whole_model/xdp/runtime.rs:28-57] and sibling
    checkpoints in [src/whole_model/local_native.rs:856-869].
    1. Multi-decision solver checkpoints ([SolverCheckpoint]) with explicit
       [cp_known_sat : bool] and SSA symbol counter [cp_next_sym : nat];
    2. Certified [ValueEquality] makes the fresh binding exact
       ([define_const_ssa_binds_exact]). [DependsBelow] supports freshness
       in [define_const_ssa_preserves_inv];
    3. Exact Rust [Arrival::decide] control flow ([decide_opt_step]):
       - Queries [g] first:
         * [OracleUnknown] => IMMEDIATELY returns [DecUnresolved cp] (matches
           Rust's immediate [Err("unresolved XDP environment decision")] on line 55,
           making the whole parent arrival pending without querying [~g]);
         * [OracleUnsat]: if [cp_known_sat = true], short-circuits directly to
           [DecResolved [child_false cp g true]] (line 32); otherwise queries [~g]:
           [OracleSat => DecResolved [child_false cp g true]],
           [OracleUnsat | OracleUnknown => DecUnresolved cp] (line 36);
         * [OracleSat]: sets [known_sat = true] and queries [~g]:
           [OracleSat => DecResolved [child_true; child_false]] (lines 42-49),
           [OracleUnsat => DecResolved [child_true]] (line 51),
           [OracleUnknown => DecUnresolved cp] (line 52, whole arrival pending);
    4. Exact coverage ([decide_opt_step_covers]): every environment satisfying
       [cp_phi cp] is covered either by a resolved child checkpoint OR by the
       whole retained parent checkpoint [cp] on [DecUnresolved cp];
    5. Exact equivalence to the two-query reference [decide_ref_step] on
       complete oracles for satisfiable checkpoints ([decide_opt_equals_ref_complete]),
       and inductive multi-decision invariant preservation ([decide_seq_preserves_inv]).

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Module SolverBranch.

Section CheckpointedSolver.

Variable Val : Type.

Definition Env := nat -> Val.
Definition Formula := Env -> bool.

Definition Sat (phi : Formula) : Prop := exists e, phi e = true.
Definition Unsat (phi : Formula) : Prop := forall e, phi e = false.

Definition conj_f (a b : Formula) : Formula := fun e => andb (a e) (b e).
Definition neg_f (a : Formula) : Formula := fun e => negb (a e).

Lemma sat_and_unsat_implies_neg_sat (phi g : Formula) :
  Sat phi -> Unsat (conj_f phi g) -> Sat (conj_f phi (neg_f g)).
Proof.
  intros [e Hphi] Hunsat.
  exists e. unfold Unsat, conj_f, neg_f in *.
  specialize (Hunsat e). rewrite Hphi in Hunsat |- *.
  destruct (g e); [discriminate | reflexivity].
Qed.

Definition DependsBelow (bound : nat) (phi : Formula) : Prop :=
  forall e1 e2, (forall i, (i < bound)%nat -> e1 i = e2 i) -> phi e1 = phi e2.

Definition update_env (e : Env) (sym : nat) (v : Val) : Env :=
  fun i => if Nat.eqb i sym then v else e i.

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

Record SolverCheckpoint : Type := mkCheckpoint {
  cp_phi : Formula;
  cp_known_sat : bool;
  cp_next_sym : nat;
}.

Definition CheckpointInv (cp : SolverCheckpoint) : Prop :=
  (cp_known_sat cp = true -> Sat (cp_phi cp)) /\
  DependsBelow (cp_next_sym cp) (cp_phi cp).

(** Carry the reflection proof at the API boundary so even a raw SSA
    checkpoint cannot be built with a merely reflexive comparator. *)
Record ValueEquality : Type := mkValueEquality {
  val_eqb : Val -> Val -> bool;
  val_eqb_exact : forall x y, val_eqb x y = true <-> x = y;
}.

Definition define_const_ssa (eq : ValueEquality)
    (cp : SolverCheckpoint) (rhs : Env -> Val) : SolverCheckpoint :=
  let sym := cp_next_sym cp in
  mkCheckpoint
    (conj_f (cp_phi cp) (fun e => val_eqb eq (e sym) (rhs e)))
    (cp_known_sat cp)
    (S sym).

Definition ExprDependsBelow (bound : nat) (rhs : Env -> Val) : Prop :=
  forall e1 e2, (forall i, (i < bound)%nat -> e1 i = e2 i) -> rhs e1 = rhs e2.

Theorem define_const_ssa_binds_exact eq cp rhs e :
  cp_phi (define_const_ssa eq cp rhs) e = true <->
  (cp_phi cp e = true /\ e (cp_next_sym cp) = rhs e).
Proof.
  unfold define_const_ssa, conj_f; simpl.
  rewrite Bool.andb_true_iff, val_eqb_exact. reflexivity.
Qed.

Theorem define_const_ssa_preserves_inv eq cp rhs :
  CheckpointInv cp ->
  ExprDependsBelow (cp_next_sym cp) rhs ->
  CheckpointInv (define_const_ssa eq cp rhs).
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
    rewrite (Hdep _ e Hagree), Hphi.
    rewrite Nat.eqb_refl, (Hrhs _ e Hagree), (proj2 (val_eqb_exact eq _ _) eq_refl). reflexivity.
  - intros e1 e2 Hagree. unfold conj_f.
    assert (Hsub : forall i, (i < cp_next_sym cp)%nat -> e1 i = e2 i).
    { intros i Hi. apply Hagree. lia. }
    rewrite (Hdep e1 e2 Hsub), (Hrhs e1 e2 Hsub), (Hagree (cp_next_sym cp) ltac:(lia)).
    reflexivity.
Qed.

Inductive OracleRes : Type :=
| OracleSat : OracleRes
| OracleUnsat : OracleRes
| OracleUnknown : OracleRes.

Record SoundOracle : Type := mkOracle {
  query : Formula -> OracleRes;
  query_sat_sound : forall p, query p = OracleSat -> Sat p;
  query_unsat_sound : forall p, query p = OracleUnsat -> Unsat p;
}.

(** Branching result matching exact Rust [Arrival::decide] ([xdp/runtime.rs:28-57]):
    - [DecResolved branches]: tagged boolean decisions [(true, child_true)] and/or
      [(false, child_false)] (1 or 2 satisfiable branches);
    - [DecUnresolved parent]: immediate early-exit [Err] returning the WHOLE
      parent arrival checkpoint as unresolved pending (matching Rust lines 36, 52, 55). *)
Inductive DecideOutcome : Type :=
| DecResolved (branches : list (bool * SolverCheckpoint))
| DecUnresolved (parent : SolverCheckpoint).

Definition dec_active (r : DecideOutcome) : list (bool * SolverCheckpoint) :=
  match r with
  | DecResolved bs => bs
  | DecUnresolved _ => []
  end.

Definition dec_pending (r : DecideOutcome) : list SolverCheckpoint :=
  match r with
  | DecResolved _ => []
  | DecUnresolved p => [p]
  end.

Definition child_true (cp : SolverCheckpoint) (g : Formula) (ksat : bool) : SolverCheckpoint :=
  mkCheckpoint (conj_f (cp_phi cp) g) ksat (cp_next_sym cp).

Definition child_false (cp : SolverCheckpoint) (g : Formula) (ksat : bool) : SolverCheckpoint :=
  mkCheckpoint (conj_f (cp_phi cp) (neg_f g)) ksat (cp_next_sym cp).

(** Exact Rust [Arrival::decide] implementation ([src/whole_model/xdp/runtime.rs:28-57]). *)
Definition decide_opt_step (O : SoundOracle) (cp : SolverCheckpoint) (g : Formula)
    : DecideOutcome :=
  match query O (conj_f (cp_phi cp) g) with
  | OracleUnsat =>
      if cp_known_sat cp then
        DecResolved [(false, child_false cp g true)]
      else
        match query O (conj_f (cp_phi cp) (neg_f g)) with
        | OracleSat => DecResolved [(false, child_false cp g true)]
        | OracleUnsat | OracleUnknown => DecUnresolved cp
        end
  | OracleSat =>
      match query O (conj_f (cp_phi cp) (neg_f g)) with
      | OracleSat => DecResolved [(true, child_true cp g true); (false, child_false cp g true)]
      | OracleUnsat => DecResolved [(true, child_true cp g true)]
      | OracleUnknown => DecUnresolved cp
      end
  | OracleUnknown =>
      (* Immediate Err without querying [~g], matching [xdp/runtime.rs:55]. *)
      DecUnresolved cp
  end.

(** Reference two-query [decide_ref_step] with the same Rust Err-on-unresolved policy. *)
Definition decide_ref_step (O : SoundOracle) (cp : SolverCheckpoint) (g : Formula)
    : DecideOutcome :=
  match query O (conj_f (cp_phi cp) g), query O (conj_f (cp_phi cp) (neg_f g)) with
  | OracleSat, OracleSat => DecResolved [(true, child_true cp g true); (false, child_false cp g true)]
  | OracleSat, OracleUnsat => DecResolved [(true, child_true cp g true)]
  | OracleUnsat, OracleSat => DecResolved [(false, child_false cp g true)]
  | _, _ => DecUnresolved cp
  end.

(** Theorem 2.2 (Invariant Preservation & Branch-Tag Fidelity for Rust [decide_opt_step]):
    1. Every active tagged child [(b, c)] satisfies [CheckpointInv c],
       [cp_phi c e -> cp_phi cp e], AND its boolean tag [b] strictly implies
       [if b then g e else ~ g e];
    2. Every pending checkpoint [p] in [dec_pending] is [cp] itself and
       satisfies [CheckpointInv p]. *)
Theorem decide_opt_step_preserves_inv O cp g :
  CheckpointInv cp ->
  DependsBelow (cp_next_sym cp) g ->
  (forall b c, In (b, c) (dec_active (decide_opt_step O cp g)) ->
     CheckpointInv c /\
     (forall e, cp_phi c e = true -> cp_phi cp e = true /\ g e = b)) /\
  (forall p, In p (dec_pending (decide_opt_step O cp g)) ->
     p = cp /\ CheckpointInv p).
Proof.
  intros [Hsat Hdep] Hg.
  assert (Hdt : DependsBelow (cp_next_sym cp) (conj_f (cp_phi cp) g))
    by (apply depends_below_conj; assumption).
  assert (Hdf : DependsBelow (cp_next_sym cp) (conj_f (cp_phi cp) (neg_f g)))
    by (apply depends_below_conj; [exact Hdep | apply depends_below_neg; exact Hg]).
  unfold decide_opt_step.
  destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1.
  - (* OracleSat *)
    destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2; simpl; split.
    + intros b c [H | [H | []]]; injection H as <- <-; split.
      * split; [intros _; eapply (query_sat_sound O); exact Hq1 | exact Hdt].
      * intros e He. simpl in He; unfold conj_f in He. rewrite Bool.andb_true_iff in He. exact He.
      * split; [intros _; eapply (query_sat_sound O); exact Hq2 | exact Hdf].
      * intros e He. simpl in He; unfold conj_f, neg_f in He. rewrite Bool.andb_true_iff, Bool.negb_true_iff in He. exact He.
    + intros p [].
    + intros b c [H | []]; injection H as <- <-; split.
      * split; [intros _; eapply (query_sat_sound O); exact Hq1 | exact Hdt].
      * intros e He. simpl in He; unfold conj_f in He. rewrite Bool.andb_true_iff in He. exact He.
    + intros p [].
    + intros b c [].
    + intros p [<- | []]. split; [reflexivity | split; assumption].
  - (* OracleUnsat *)
    destruct (cp_known_sat cp) eqn:Hks.
    + simpl; split.
      * intros b c [H | []]; injection H as <- <-; split.
        -- split; [intros _; apply sat_and_unsat_implies_neg_sat;
                   [apply Hsat; reflexivity | apply (query_unsat_sound O); exact Hq1]
                  |exact Hdf].
        -- intros e He. simpl in He; unfold conj_f, neg_f in He. rewrite Bool.andb_true_iff, Bool.negb_true_iff in He. exact He.
      * intros p [].
    + destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2; simpl; split.
      * intros b c [H | []]; injection H as <- <-; split.
        -- split; [intros _; eapply (query_sat_sound O); exact Hq2 | exact Hdf].
        -- intros e He. simpl in He; unfold conj_f, neg_f in He. rewrite Bool.andb_true_iff, Bool.negb_true_iff in He. exact He.
      * intros p [].
      * intros b c [].
      * intros p [<- | []]. split; [reflexivity | split; [rewrite Hks; intro H; discriminate | exact Hdep]].
      * intros b c [].
      * intros p [<- | []]. split; [reflexivity | split; [rewrite Hks; intro H; discriminate | exact Hdep]].
  - (* OracleUnknown -> immediate DecUnresolved cp *)
    simpl; split.
    + intros b c [].
    + intros p [<- | []]. split; [reflexivity | split; assumption].
Qed.

(** Theorem 2.3 (Exact Coverage of Concrete Environments under Rust Early-Exit Policy):
    For every [e] satisfying [cp_phi cp e = true]:
    - either [e] is covered by a resolved tagged child [(b, c)] whose tag [b]
      equals [g e],
    - OR [decide_opt_step] returned [DecUnresolved cp] (so [cp] is in [dec_pending]
      and covers [e] directly). *)
Theorem decide_opt_step_covers O cp g e :
  cp_phi cp e = true ->
  (exists b c, In (b, c) (dec_active (decide_opt_step O cp g)) /\
               cp_phi c e = true /\ g e = b) \/
  (exists p, In p (dec_pending (decide_opt_step O cp g)) /\ cp_phi p e = true).
Proof.
  intro Hphi.
  unfold decide_opt_step.
  destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1.
  - destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2; simpl.
    + destruct (g e) eqn:Hge.
      * left. exists true, (child_true cp g true). simpl; unfold conj_f; rewrite Hphi, Hge; auto.
      * left. exists false, (child_false cp g true). simpl; unfold conj_f, neg_f; rewrite Hphi, Hge; auto.
    + destruct (g e) eqn:Hge.
      * left. exists true, (child_true cp g true). simpl; unfold conj_f; rewrite Hphi, Hge; auto.
      * exfalso. pose proof (query_unsat_sound O _ Hq2 e) as Hu.
        unfold conj_f, neg_f in Hu. rewrite Hphi, Hge in Hu. discriminate.
    + right. exists cp. split; [left; reflexivity | exact Hphi].
  - destruct (g e) eqn:Hge.
    + exfalso. pose proof (query_unsat_sound O _ Hq1 e) as Hu.
      unfold conj_f in Hu. rewrite Hphi, Hge in Hu. discriminate.
    + destruct (cp_known_sat cp); simpl.
      * left. exists false, (child_false cp g true). simpl; unfold conj_f, neg_f; rewrite Hphi, Hge; auto.
      * destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2; simpl.
        -- left. exists false, (child_false cp g true). simpl; unfold conj_f, neg_f; rewrite Hphi, Hge; auto.
        -- exfalso. pose proof (query_unsat_sound O _ Hq2 e) as Hu.
           unfold conj_f, neg_f in Hu. rewrite Hphi, Hge in Hu. discriminate.
        -- right. exists cp. split; [left; reflexivity | exact Hphi].
  - simpl. right. exists cp. split; [left; reflexivity | exact Hphi].
Qed.

(** Theorem 2.4 (Exact Rust Early-Exit [UNKNOWN] Behavior):
    1. Whenever [query O (cp /\ g) = OracleUnknown], [decide_opt_step] emits
       EXACTLY ONE pending checkpoint [[cp]] (and zero active children);
    2. Whenever [query O (cp /\ g) <> OracleUnsat] (or [cp_known_sat = false])
       and [query O (cp /\ ~g) = OracleUnknown], [decide_opt_step] ALSO emits
       EXACTLY ONE pending checkpoint [[cp]] (matching Rust lines 36, 52, 55). *)
Theorem decide_opt_unknown_emits_single_parent O cp g :
  (query O (conj_f (cp_phi cp) g) = OracleUnknown ->
     decide_opt_step O cp g = DecUnresolved cp) /\
  ((query O (conj_f (cp_phi cp) g) <> OracleUnsat \/ cp_known_sat cp = false) ->
   query O (conj_f (cp_phi cp) (neg_f g)) = OracleUnknown ->
     decide_opt_step O cp g = DecUnresolved cp).
Proof.
  split.
  - intro Hq1. unfold decide_opt_step. rewrite Hq1. reflexivity.
  - intros Hcond Hq2. unfold decide_opt_step.
    destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1; try rewrite Hq2; try reflexivity.
    destruct (cp_known_sat cp) eqn:Hks.
    + destruct Hcond as [Hneq | Hfalse]; [contradiction | discriminate].
    + reflexivity.
Qed.

(** Theorem 2.5 (Exact Equivalence to Two-Query Reference on Complete Oracle): *)
Theorem decide_opt_equals_ref_complete O cp g :
  CheckpointInv cp ->
  query O (conj_f (cp_phi cp) (neg_f g)) <> OracleUnknown ->
  decide_opt_step O cp g = decide_ref_step O cp g.
Proof.
  intros [Hsat _] Hnunk.
  unfold decide_opt_step, decide_ref_step.
  destruct (query O (conj_f (cp_phi cp) g)) eqn:Hq1; [reflexivity | | reflexivity].
  destruct (cp_known_sat cp) eqn:Hks; [|destruct (query O (conj_f (cp_phi cp) (neg_f g))); reflexivity].
  destruct (query O (conj_f (cp_phi cp) (neg_f g))) eqn:Hq2; [reflexivity | | contradiction].
  exfalso.
  destruct (sat_and_unsat_implies_neg_sat _ _ (Hsat eq_refl) (query_unsat_sound O _ Hq1)) as [e He].
  pose proof (query_unsat_sound O _ Hq2 e) as Hu.
  rewrite He in Hu. discriminate.
Qed.

(** Multi-decision frontier execution matching Rust's checkpointed exploration. *)
Fixpoint decide_seq (O : SoundOracle) (active pending : list SolverCheckpoint)
    (guards : list Formula) : list SolverCheckpoint * list SolverCheckpoint :=
  match guards with
  | [] => (active, pending)
  | g :: rest =>
      let results := map (fun cp => decide_opt_step O cp g) active in
      let next_active := flat_map (fun r => map snd (dec_active r)) results in
      let new_pending := flat_map dec_pending results in
      decide_seq O next_active (pending ++ new_pending) rest
  end.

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
      apply in_map_iff in Hcp as ([b c] & <- & Hbc); simpl.
      exact (proj1 (proj1 (decide_opt_step_preserves_inv O parent g (Hact parent Hpar)
                       (Hdep parent g Hpar (or_introl eq_refl))) b c Hbc)).
    + intros cp Hin. apply in_app_or in Hin as [Hold | Hnew].
      * apply Hpend; exact Hold.
      * apply in_flat_map in Hnew as (res & Hres & Hcp).
        apply in_map_iff in Hres as (parent & <- & Hpar).
        exact (proj2 (proj2 (decide_opt_step_preserves_inv O parent g (Hact parent Hpar)
                         (Hdep parent g Hpar (or_introl eq_refl))) cp Hcp)).
    + intros cp g' Hin Hg'.
      apply in_flat_map in Hin as (res & Hres & Hcp).
      apply in_map_iff in Hres as (parent & <- & Hpar).
      apply in_map_iff in Hcp as ([b c] & <- & Hbc); simpl.
      assert (Hsym : cp_next_sym c = cp_next_sym parent).
      { unfold decide_opt_step in Hbc.
        destruct (query O (conj_f (cp_phi parent) g));
          try (destruct (cp_known_sat parent));
          try (destruct (query O (conj_f (cp_phi parent) (neg_f g))));
          simpl in Hbc; repeat (destruct Hbc as [H | Hbc]; [injection H as _ <-; reflexivity|]); contradiction. }
      rewrite Hsym. apply Hdep; [exact Hpar | right; exact Hg'].
Qed.

End CheckpointedSolver.

Example reject_constant_true_equality :
  ~ exists cmp : ValueEquality bool, forall x y, val_eqb bool cmp x y = true.
Proof.
  intros [cmp H]. pose proof (proj1 (val_eqb_exact bool cmp true false) (H true false)).
  discriminate.
Qed.

End SolverBranch.
