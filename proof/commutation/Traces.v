(** A trace is a word over whole events, including values. The independence
    test is symmetric and irreflexive. No total order on events is needed. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Section Words.
Context {A : Type} (dec : forall x y : A, {x = y} + {x <> y}).
Variable apart : A -> A -> bool.
Hypothesis symmetric : forall x y, apart x y = apart y x.
Hypothesis self : forall x, apart x x = false.

Inductive swaps : list A -> list A -> Prop :=
| unchanged w : swaps w w
| under x u v : swaps u v -> swaps (x :: u) (x :: v)
| cross x y w : apart x y = true -> swaps (x :: y :: w) (y :: x :: w)
| chain u v w : swaps u v -> swaps v w -> swaps u w.

Lemma swaps_sym u v : swaps u v -> swaps v u.
Proof.
  induction 1; auto using unchanged, under.
  - apply cross. now rewrite symmetric.
  - eapply chain; eauto.
Qed.

Definition keep (x y z : A) :=
  if dec z x then true else if dec z y then true else false.
Definition view x y := filter (keep x y).
Definition ordered (u v : list A) :=
  forall x y, apart x y = false -> view x y u = view x y v.

Lemma kept x y z : keep x y z = true <-> z = x \/ z = y.
Proof. unfold keep. destruct (dec z x), (dec z y); intuition congruence. Qed.

Lemma swaps_ordered u v : swaps u v -> ordered u v.
Proof.
  induction 1 as [w|z u v _ IH|a b w Hab|u v w _ I _ J];
    intros x y D; unfold ordered, view in *; simpl.
  - reflexivity.
  - now rewrite IH by assumption.
  - destruct (keep x y a) eqn:Ka, (keep x y b) eqn:Kb; try reflexivity.
    apply kept in Ka. apply kept in Kb.
    destruct Ka as [->| ->], Kb as [->| ->];
      try rewrite self in Hab; congruence.
  - now rewrite I, J by assumption.
Qed.

(** Remove the first matching occurrence only if every event crossed
    by the move is independent. A dependent blocker stops the search. *)
Fixpoint take (x : A) (w : list A) : option (list A) :=
  match w with
  | [] => None
  | y :: ys =>
      if dec x y then Some ys else
      if apart x y then option_map (cons y) (take x ys) else None
  end.

Fixpoint accepts (u v : list A) : bool :=
  match u with
  | [] => match v with [] => true | _ => false end
  | x :: xs => match take x v with
               | Some ys => accepts xs ys
               | None => false
               end
  end.

Lemma take_swap x v rest : take x v = Some rest -> swaps (x :: rest) v.
Proof.
  revert rest. induction v as [|y v IH]; simpl; intros rest E; [discriminate|].
  destruct (dec x y) as [->|N].
  - inversion E. apply unchanged.
  - destruct (apart x y) eqn:D; [|discriminate].
    destruct (take x v) as [r|]; inversion E; subst.
    eapply chain; [apply cross, D|]. apply under, IH. reflexivity.
Qed.

Theorem accepts_sound u v : accepts u v = true -> swaps u v.
Proof.
  revert v. induction u as [|x u IH]; intros v H.
  - destruct v; [apply unchanged|discriminate].
  - simpl in H. destruct (take x v) as [w|] eqn:T; [|discriminate].
    eapply chain; [apply under, IH, H | apply take_swap, T].
Qed.

Lemma keep_left x y : keep x y x = true.
Proof. apply kept. now left. Qed.
Lemma keep_right x y : keep x y y = true.
Proof. apply kept. now right. Qed.

Lemma head_not_blocked x u v :
  (forall y, apart x y = false -> view x y (x :: u) = view x y v) ->
  exists rest, take x v = Some rest.
Proof.
  induction v as [|a v IH]; intros H.
  - specialize (H x (self x)). unfold view in H. simpl in H.
    rewrite keep_left in H. discriminate.
  - simpl. destruct (dec x a) as [->|N]; [eauto|].
    destruct (apart x a) eqn:D.
    + destruct IH as [r R].
      * intros y Dy. specialize (H y Dy). unfold view in *. simpl in *.
        assert (K : keep x y a = false).
        { destruct (keep x y a) eqn:K; auto.
          apply kept in K. destruct K as [->| ->]; congruence. }
        now rewrite K in H.
      * rewrite R. eexists. reflexivity.
    + specialize (H a D). unfold view in H. simpl in H.
      rewrite keep_left, keep_right in H. congruence.
Qed.

Theorem accepts_complete u v : ordered u v -> accepts u v = true.
Proof.
  revert v. induction u as [|x u IH]; intros v H.
  - destruct v as [|a v]; auto.
    specialize (H a a (self a)). unfold view in H. simpl in H.
    rewrite keep_left in H. discriminate.
  - destruct (head_not_blocked x u v (H x)) as [r R].
    simpl. rewrite R. apply IH.
    pose proof (swaps_ordered _ _ (take_swap _ _ _ R)) as P.
    intros a b D. specialize (H a b D). specialize (P a b D).
    rewrite <- P in H. unfold view in *. simpl in H.
    destruct (keep a b x); congruence.
Qed.

Theorem accepts_iff_ordered u v : accepts u v = true <-> ordered u v.
Proof. split; auto using accepts_complete, accepts_sound, swaps_ordered. Qed.

Theorem accepts_iff_swaps u v : accepts u v = true <-> swaps u v.
Proof. split; auto using accepts_sound, accepts_complete, swaps_ordered. Qed.

Theorem swaps_count u v : swaps u v ->
  forall x, count_occ dec u x = count_occ dec v x.
Proof.
  induction 1 as [w|a u v _ IH|a b w _|u v w _ I _ J]; intro x; simpl.
  - reflexivity.
  - now rewrite IH.
  - destruct (dec a x), (dec b x); reflexivity.
  - now rewrite I, J.
Qed.
End Words.
