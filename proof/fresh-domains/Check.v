(** A decision procedure for the hypotheses and its interpretation
    under positive and negative queries with many observable fields. *)
From Stdlib Require Import List Arith Bool.
From Sailspan.extensions Require Import Extension Slice.
Import ListNotations.
Set Implicit Arguments.

Definition inside x (xs : list name) := existsb (Nat.eqb x) xs.
Lemma inside_iff x xs : inside x xs = true <-> In x xs.
Proof.
  unfold inside. rewrite existsb_exists. split.
  - intros [i [I E]]. now apply Nat.eqb_eq in E; subst.
  - intro I. exists x. now rewrite Nat.eqb_refl.
Qed.

Section Checking.
Context {V : Type}.
Implicit Types bs : list (@binding V).

Fixpoint check (X:list name) bs :=
  match bs with
  | [] => true
  | b::tl =>
      negb (inside (lhs b) X) &&
      forallb (fun i => inside i X) (reads b) &&
      check (lhs b :: X) tl
  end.

Theorem check_spec X bs : check X bs = true <-> ordered X bs.
Proof.
  induction bs as [|b bs IH] in X |- *.
  - split; [constructor|easy].
  - simpl. rewrite !andb_true_iff, negb_true_iff, forallb_forall, IH.
    split.
    + intros [[N D] T]. constructor; [| |exact T].
      * intros I. apply inside_iff in I. congruence.
      * intros i I. apply inside_iff. exact (D i I).
    + intros O. inversion O; subst. split; [split|assumption].
      * apply not_true_is_false. now rewrite inside_iff.
      * intros i I. rewrite inside_iff. auto.
Qed.

Definition output {O : Type} (X : list name) bs (P : list V -> Prop)
    (R : list name) (k : list V -> O) (z : O) :=
  exists v, (P (map v X) /\ k (map v R) = z) /\ realizes bs v.

(** The same valuation supplies both the guard and every observation
    in a word. An unfinished status can be one component of that word. *)
Theorem output_exact {O : Type} X bs P R (k : list V -> O) z :
  check X bs = true ->
  (output X bs P R k z <-> output X (snd (slice R bs)) P R k z).
Proof.
  intro C. apply check_spec in C. unfold output.
  apply (projection_exact R C). intros v u A [H E]. split.
  - rewrite <- (agree_map (v:=v) (u:=u) (X:=X)); [exact H|].
    intros i I. apply A. apply in_or_app. now left.
  - rewrite <- (agree_map (v:=v) (u:=u) (X:=R)); [exact E|].
    intros i I. apply A. apply in_or_app. now right.
Qed.

Theorem no_match_exact {O : Type} X bs P R (k : list V -> O) z :
  check X bs = true ->
  (~ output X bs P R k z <-> ~ output X (snd (slice R bs)) P R k z).
Proof. intro C. now rewrite (output_exact X bs P R k z C). Qed.

(** If every target can choose its own independent witnesses there may
    still be no match for one fixed, jointly observed source word. *)
Definition residual {O : Type} (A B : O -> Prop) := exists z, A z /\ ~B z.

Theorem residual_exact {O : Type} X bs P R (k : list V -> O)
    Y cs Q S (l : list V -> O) :
  check X bs = true -> check Y cs = true ->
  (residual (output X bs P R k) (output Y cs Q S l) <->
   residual (output X (snd (slice R bs)) P R k) (output Y (snd (slice S cs)) Q S l)).
Proof.
  intros B C. split; intros [z [A N]]; exists z.
  - rewrite <- (output_exact X bs P R k z B), <- (output_exact Y cs Q S l z C). tauto.
  - rewrite (output_exact X bs P R k z B), (output_exact Y cs Q S l z C). tauto.
Qed.

End Checking.
