(* Lift the local certificate to bilateral history coverage. Work at one
   arbitrary legal input. The caller supplies the complete active history
   lists and a sound independence policy at that same input. *)
From Stdlib Require Import List Bool.
From Sailspan.commutation Require Import Traces Certificates Paired Refinement.
Import ListNotations.

Section Coverage.
Context {H : Type}.
Variable enabled : H -> bool.
Variable events : H -> list event.
Variable choices : H -> H -> list (list Refinement.block).
Variable env : assumptions.
Variable apart : event -> event -> bool.
Hypothesis symmetry : forall a b, apart a b = apart b a.
Hypothesis self : forall a, apart a a = false.

Definition check x y plan :=
  validate env None plan &&
  accepts event_dec apart (word true plan) (events x) &&
  accepts event_dec apart (word false plan) (events y).

Definition match_pair x y := existsb (check x y) (choices x y).

Definition certificate x y :=
  exists plan ml mr, In plan (choices x y) /\ licensed env plan /\
    verify event_dec apart ml (events x) (word true plan) = true /\
    verify event_dec apart mr (events y) (word false plan) = true /\
    effects (word true plan) = effects (word false plan).

Lemma local x y : match_pair x y = true -> certificate x y.
Proof.
  unfold match_pair, certificate. rewrite existsb_exists.
  intros (plan & I & C). unfold check in C.
  rewrite !andb_true_iff, !(accepts_iff_swaps event_dec apart symmetry self) in C.
  destruct C as [[V L] R].
  assert (P: paired apart plan (events x) (events y)).
  { rewrite paired_words, !(consume_full apart symmetry self). auto. }
  destruct (checked_plan apart symmetry self env _ _ _ V P) as
    (ml & mr & A & B & D & T).
  exists plan, ml, mr. auto.
Qed.

Definition covered l r :=
  direction enabled match_pair l r &&
  direction enabled (fun y x => match_pair x y) r l.

Theorem both_directions l r :
  covered l r = true ->
  (forall x, In x l -> enabled x = true ->
     exists y, In y r /\ enabled y = true /\ certificate x y) /\
  (forall y, In y r -> enabled y = true ->
     exists x, In x l /\ enabled x = true /\ certificate x y).
Proof.
  unfold covered. rewrite bidirectional.
  intros [F B]. split.
  - intros x I E. destruct (F x I E) as (y & Y & G & V).
    exists y. auto using local.
  - intros y I E. destruct (B y I E) as (x & X & G & V).
    exists x. auto using local.
Qed.
End Coverage.

Print Assumptions local.
Print Assumptions both_directions.
