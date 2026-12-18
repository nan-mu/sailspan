(** A negative answer has a checkable witness too. A self-pair detects a
    multiplicity mismatch. A distinct pair detects unequal ordered views. *)
From Stdlib Require Import List Bool.
From Sailspan.commutation Require Import Traces.
Import ListNotations.

Section Differences.
Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}).
Variable apart : A -> A -> bool.

Fixpoint blocker (x : A) (v : list A) :=
  match v with
  | [] => x
  | y :: t => if apart x y then blocker x t else y
  end.

Fixpoint diagnose (u v : list A) : option (A * A) :=
  match u, v with
  | [], [] => None
  | [], y :: _ => Some (y,y)
  | x :: xs, _ =>
      match take dec apart x v with
      | None => Some (x, blocker x v)
      | Some ys => diagnose xs ys
      end
  end.

Definition difference u v a b :=
  apart a b = false /\ view dec a b u <> view dec a b v.

Lemma diagnose_none u v :
  diagnose u v = None <-> accepts dec apart u v = true.
Proof.
  revert v. induction u as [|x u IH]; intros v; simpl.
  - destruct v; intuition congruence.
  - destruct (take dec apart x v); [apply IH|intuition congruence].
Qed.

Hypothesis self : forall x, apart x x = false.
Lemma blocked x u v : take dec apart x v = None ->
  difference (x :: u) v x (blocker x v).
Proof.
  induction v as [|y v IH]; simpl; intro T.
  - unfold difference, view. split; [apply self|].
    simpl. rewrite keep_left. discriminate.
  - destruct (dec x y) as [->|N]; [discriminate|].
    destruct (apart x y) eqn:D.
    + destruct (take dec apart x v); [discriminate|].
      destruct (IH eq_refl) as [B V]. split; [exact B|].
      assert (K : keep dec x (blocker x v) y = false).
      { destruct (keep dec x (blocker x v) y) eqn:E; auto.
        apply kept in E. destruct E; congruence. }
      unfold view in *. simpl in *. now rewrite K.
    + unfold difference, view. split; auto. simpl.
      rewrite keep_left, keep_right. congruence.
Qed.

Hypothesis symmetric : forall x y, apart x y = apart y x.

Theorem diagnose_sound u v a b :
  diagnose u v = Some (a,b) -> difference u v a b.
Proof.
  revert v. induction u as [|x u IH]; intros v H; simpl in H.
  - destruct v as [|y v]; inversion H; subst. split; [apply self|].
    unfold view. simpl. rewrite keep_left. discriminate.
  - destruct (take dec apart x v) as [r|] eqn:T.
    + destruct (IH r H) as [D V]. split; [exact D|].
      pose proof (swaps_ordered dec apart symmetric self _ _
                    (take_swap dec apart _ _ _ T) a b D) as E.
      rewrite <- E. unfold view in *. simpl. destruct (keep dec a b x); congruence.
    + inversion H; subst. now apply blocked.
Qed.

Theorem reject_iff_difference u v : accepts dec apart u v = false <->
  exists a b, difference u v a b.
Proof.
  split.
  - intros R. destruct (diagnose u v) as [[a b]|] eqn:H.
    + exists a, b. now apply diagnose_sound.
    + apply diagnose_none in H. congruence.
  - intros [a [b [D N]]]. destruct (accepts dec apart u v) eqn:C; auto.
    apply (proj1 (accepts_iff_ordered dec apart symmetric self _ _)) in C.
    now apply C in D.
Qed.
End Differences.
