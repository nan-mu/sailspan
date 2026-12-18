From Stdlib Require Import List Arith Lia.
From RuntimeBudget Require Import Machine Explorer.
Import ListNotations.

(* On one input the machine can return immediately or commit a batch and
   continue. The last effect of the slow branch depends on the input. *)
Inductive location := Start | AfterWrite | Done.
Inductive value := Fast | Slow.
Definition branch (i : nat) (s : location) : list (list nat * point location value) :=
  match s with
  | Start => [([1; 2], Halt Done Fast); ([2; 1; 2], Live AfterWrite)]
  | _ => [([i], Halt Done Slow)]
  end.
Definition unit_cost (_ : nat) (_ : location) := 0.
Definition heavy (_ : nat) (s : location) :=
  match s with AfterWrite => 2 | _ => 0 end.

Definition fast := Tick 1 [1; 2] (Halt Done Fast).
Definition write := Tick 1 [2; 1; 2] (Live AfterWrite : point location value).
Definition finish := Tick 1 [9] (Halt Done Slow).
Definition search d f := explore branch unit_cost d 9 f (Live Start).

Example zero_machine : search 3 0 = [([], Finished (Forced Start))].
Proof. reflexivity. Qed.

Example zero_verifier : search 0 2 = [([], Pending 9 Start 2)].
Proof. reflexivity. Qed.

Example cut_after_commit : search 1 2 =
  [([fast], Finished (Normal Done Fast)); ([write], Pending 9 AfterWrite 1)].
Proof. reflexivity. Qed.

Example short_machine : search 1 1 =
  [([fast], Finished (Normal Done Fast)); ([write], Finished (Forced AfterWrite))].
Proof. reflexivity. Qed.

Example exact_on_return : search 2 2 =
  [([fast], Finished (Normal Done Fast)); ([write; finish], Finished (Normal Done Slow))].
Proof. reflexivity. Qed.

Example nonzero_remainder :
  explore branch heavy 2 9 3 (Live Start) =
  [([fast], Finished (Normal Done Fast)); ([write], Finished (Forced AfterWrite))].
Proof. reflexivity. Qed.

Example exact_weighted :
  explore branch heavy 2 9 4 (Live Start) =
  [([fast], Finished (Normal Done Fast));
   ([write; Tick 3 [9] (Halt Done Slow)], Finished (Normal Done Slow))].
Proof. reflexivity. Qed.

Definition observe (h : list (tick location value nat)) (o : outcome location value) :=
  (effects h, o).
Definition possible f := behaviors observe (run branch unit_cost 9 f (Live Start)).
Definition early := ([2; 1; 2], @Forced location value AfterWrite).
Definition late := ([2; 1; 2; 9], Normal Done Slow).
Definition common := ([1; 2], Normal Done Fast).

(* Check set membership against the operational relation, independent of
   the particular order in which the verifier enumerates branches. *)
Lemma possible_iff f b :
  possible f b <-> exists h o, In (h, Finished o) (search f f) /\ observe h o = b.
Proof.
  unfold possible, behaviors, search.
  pose proof (proj2 (enough_depth branch unit_cost f 9 f (Live Start) (le_n _))) as E.
  split; intros [h [o [P B]]]; exists h, o; split; [apply E| |apply E|]; assumption.
Qed.

Theorem changed_behavior_sets :
  possible 1 common /\ possible 2 common /\
  possible 1 early /\ ~ possible 2 early /\
  possible 2 late /\ ~ possible 1 late.
Proof.
  repeat rewrite possible_iff. rewrite short_machine, exact_on_return.
  repeat split.
  - exists [fast], (Normal Done Fast). split; [now left|reflexivity].
  - exists [fast], (Normal Done Fast). split; [now left|reflexivity].
  - exists [write], (Forced AfterWrite). split; [now right; left|reflexivity].
  - intros [h [o [[D|[D|[]]] B]]]; inversion D; subst; discriminate.
  - exists [write; finish], (Normal Done Slow). split; [now right; left|reflexivity].
  - intros [h [o [[D|[D|[]]] B]]]; inversion D; subst; discriminate.
Qed.

(* A finite-return-only bound misses branches with no ordinary return. *)
Definition fork (_ : unit) (start : bool) : list (list nat * point bool unit) :=
  if start then [([], Halt false tt); ([0], Live false)] else [([0], Live false)].
Definition one (_ : unit) (_ : bool) := 0.

Lemma loop_never_returns h t v :
  ~ path fork one tt (Live false) h (Halt t v).
Proof.
  induction h as [|a h IH]; intros P; inversion P; subst.
  match goal with
  | C : In _ (choices _ _ _ _) |- _ => destruct C as [<-|[]]
  end. apply IH. assumption.
Qed.

Example finite_return_bound h o :
  unmetered fork one tt (Live true) h o -> spent h <= 1.
Proof.
  destruct o as [s v|s]; simpl; [|tauto]. intros P. inversion P; subst.
  match goal with
  | C : In _ (choices _ _ _ _) |- _ => destruct C as [<-|[<-|[]]]
  end.
  - match goal with
    | Q : path _ _ _ (target _) _ _ |- _ => simpl in Q; inversion Q; subst
    end. reflexivity.
  - exfalso. eapply loop_never_returns. eassumption.
Qed.

Example finite_return_bound_insufficient :
  run fork one tt 1 (Live true) [Tick 1 [0] (Live false)] (Forced false).
Proof.
  apply (proj1 (proj2 (enough_depth fork one 1 tt 1 (Live true) (le_n _)) _ _)).
  now right; left.
Qed.

Compute search 1 2.
Compute search 1 1.
Compute search 2 2.

Example restart_frontier :
  flat_map (extend branch unit_cost 1) (search 1 2) = search 2 2.
Proof. reflexivity. Qed.

Example normal_bound_all_branches : sufficient branch unit_cost 9 2 (Live Start).
Proof.
  apply safe_iff. intros h s F.
  apply (proj2 (enough_depth branch unit_cost 2 9 2 (Live Start) (le_n _))) in F.
  change (In (h, Finished (Forced s)) (search 2 2)) in F.
  rewrite exact_on_return in F. destruct F as [E|[E|[]]]; discriminate.
Qed.

Example same_input_must_resume :
  flat_map (extend branch unit_cost 1) (search 1 2) <>
  flat_map (extend branch unit_cost 1)
    [([fast], Finished (Normal Done Fast)); ([write], Pending 8 AfterWrite 1)].
Proof. discriminate. Qed.
