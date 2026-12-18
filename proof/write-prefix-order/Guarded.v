(** Evaluate alternative write cases under one assignment. Every
    earlier visit contributes one guarded row. The input list can be
    grouped by site even if those sites interleave in the execution. *)
From Stdlib Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
From Sailspan.WritePrefix Require Import Order.
Import ListNotations.
Set Implicit Arguments.

Section Counts.
  Context {K E : Type}.
  Variable test : K -> K -> bool.

  (** An enabled alternative describes the occurrence it denotes.
      The real occurrence is supplied by the producer for the proof. *)
  Definition hits (k : K) (alts : list (bool * K)) :=
    existsb (fun pair => fst pair && test (snd pair) k) alts.

  Definition tally (k : K) (rows : list (list (bool * K))) :=
    length (filter (hits k) rows).

  Variables (h : history K E) (x : E).

  Definition predecessors :=
    filter (fun y => moment h y <? moment h x) (events h).

  Definition faithful (row : list (bool * K)) (y : E) :=
    forall k, In (true, k) row <-> key h y = k.

  Definition represents rows :=
    exists ids, Permutation ids predecessors /\ Forall2 faithful rows ids.

  Lemma hits_exact row y k :
    faithful row y -> hits k row = test (key h y) k.
  Proof.
    intro F. apply Bool.eq_true_iff_eq. unfold hits. rewrite existsb_exists.
    split.
    - intros [[b u] [H A]]. destruct b; simpl in A; [|discriminate].
      apply F in H. now rewrite H.
    - intro H. exists (true, key h y). simpl.
      split; [now apply F|assumption].
  Qed.

  Lemma counts_exact k rows ids :
    Forall2 faithful rows ids ->
    tally k rows = length (filter (fun e => test (key h e) k) ids).
  Proof.
    intro D. unfold tally. induction D; [reflexivity|].
    simpl. rewrite (hits_exact k H). destruct (test (key h y) k); simpl; auto.
  Qed.

  Theorem guarded_exact rows :
    represents rows -> tally (key h x) rows = count test h x.
  Proof.
    intros [ids [P F]]. rewrite (counts_exact _ F).
    erewrite Permutation_length by (apply filtered_permutation; exact P).
    unfold predecessors, count, prefix, earlier.
    induction (events h) as [|y l IH]; [reflexivity|].
    simpl. destruct (moment h y <? moment h x) eqn:H;
      destruct (test (key h y) (key h x)) eqn:T; simpl;
      try rewrite T; simpl; congruence.
  Qed.

  Theorem below_width rows modulus :
    represents rows -> length rows < modulus ->
    ((tally (key h x) rows) mod modulus) = count test h x.
  Proof.
    intros R B. rewrite Nat.mod_small; [now apply guarded_exact|].
    assert (U : tally (key h x) rows <= length rows).
    { unfold tally. clear R B. induction rows; simpl; [reflexivity|].
      destruct (hits (key h x) a); simpl; lia. }
    lia.
  Qed.
End Counts.

(** Restricting these equivalences to the common legal domain is
    essential. An inactive alternative can give arbitrary data. *)
Section Solver.
  Variables (A : Type) (enabled : A -> Prop).
  Variables computed_left computed_right actual_left actual_right : A -> nat.
  Hypothesis L : forall a, enabled a -> computed_left a = actual_left a.
  Hypothesis R : forall a, enabled a -> computed_right a = actual_right a.

  Theorem query_correct :
    (exists a, enabled a /\ computed_left a <> computed_right a) <->
    (exists a, enabled a /\ actual_left a <> actual_right a).
  Proof.
    split; intros [a [E H]]; exists a; split; [exact E| |exact E|];
      now rewrite L, R in * by assumption.
  Qed.
End Solver.
