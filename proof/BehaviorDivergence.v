From Stdlib Require Import List PeanoNat.
From Sailspan Require Import BehaviorComparison.
Import ListNotations.

Section Difference.
Context {A : Type} (eqA : forall a b : A, {a = b} + {a <> b}).

Fixpoint first_difference (xs ys : list A) : option nat :=
  match xs, ys with
  | [], [] => None
  | x :: xt, y :: yt =>
      if eqA x y then option_map S (first_difference xt yt) else Some 0
  | _, _ => Some 0
  end.

Definition first_at (xs ys : list A) (i : nat) :=
  nth_error xs i <> nth_error ys i /\
  forall j, j < i -> nth_error xs j = nth_error ys j.

Lemma first_difference_spec xs ys :
  match first_difference xs ys with
  | None => xs = ys
  | Some i => first_at xs ys i
  end.
Proof.
  revert ys. induction xs as [|x xt IH]; intros [|y yt]; simpl.
  - reflexivity.
  - split; [discriminate|intros j Hj; inversion Hj].
  - split; [discriminate|intros j Hj; inversion Hj].
  - destruct (eqA x y) as [->|Hne].
    + specialize (IH yt). destruct (first_difference xt yt) as [i|]; simpl.
      * destruct IH as [Hdiff Hpre]. split; [exact Hdiff|].
        intros [|j] Hj; [reflexivity|]. apply Hpre. now apply Nat.succ_lt_mono.
      * now rewrite IH.
    + split; [simpl; congruence|intros j Hj; inversion Hj].
Qed.
End Difference.

Section Traces.
Context {E V F : Type}.
Local Abbreviation Obs := (observation E V F).
Local Abbreviation Token := (E + ending V F)%type.

(* The final token places return/fault differences at the position just
   after the event prefix, also distinguishing stop from another event. *)
Definition tokens (o : Obs) : list Token :=
  map inl (events o) ++ [inr (last_state o)].

Lemma tokens_injective (a b : Obs) : tokens a = tokens b -> a = b.
Proof.
  destruct a as [xs v], b as [ys w]. unfold tokens. simpl. revert ys.
  induction xs as [|x xt IH]; intros [|y yt] He; simpl in He; try discriminate.
  - now injection He as ->.
  - injection He as -> Ht. specialize (IH yt Ht). now inversion IH.
Qed.

Variable eqT : forall a b : Token, {a = b} + {a <> b}.

Definition divergence (a b : Obs) := first_difference eqT (tokens a) (tokens b).

Theorem divergence_spec a b : a <> b ->
  exists i, divergence a b = Some i /\ first_at (tokens a) (tokens b) i.
Proof.
  intros Hne. unfold divergence.
  pose proof (first_difference_spec eqT (tokens a) (tokens b)) as H.
  destruct (first_difference eqT (tokens a) (tokens b)) as [i|].
  - exists i. auto.
  - now exfalso; apply Hne, tokens_injective.
Qed.

(* Under nondeterminism the first differing index can depend on the
   opposing run. Each possible opponent gets its own earliest difference. *)
Theorem witness_divergence {X} C (P Q : program X Obs) x o ys :
  witness C P Q x o ys -> forall y,
  Q x (Some y) <-> In y ys /\
    exists i, divergence o y = Some i /\ first_at (tokens o) (tokens y) i.
Proof.
  intros (_ & _ & Hmiss & _ & Hall) y. split.
  - intro Hy. split; [now apply Hall|]. apply divergence_spec. congruence.
  - intros [Hin _]. now apply Hall.
Qed.
End Traces.

Print Assumptions witness_divergence.
