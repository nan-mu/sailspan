From Stdlib Require Import Arith List Lia Bool.
Import ListNotations.
Set Implicit Arguments.

(* The monotone predicate is existence below a bound. Membership
   itself may be non-monotone and have arbitrarily many holes. *)
Fixpoint locate (below : nat -> bool) (fuel l h : nat) : nat :=
  match fuel with
  | 0 => l
  | S m =>
      if l <? h then
        let i := (l + h) / 2 in
        if below i then locate below m l i
        else locate below m (S i) h
      else l
  end.

Definition threshold (P : nat -> Prop) (test : nat -> bool) :=
  forall j, test j = true <-> exists i, P i /\ i <= j.

Theorem locate_min (P : nat -> Prop) test fuel l h :
  threshold P test ->
  h - l <= fuel ->
  (forall i, P i -> l <= i) ->
  (exists i, P i /\ i <= h) ->
  let r := locate test fuel l h in P r /\ forall i, P i -> r <= i.
Proof.
  intro T. induction fuel as [|n IH] in l,h |- *;
    intros B L (k & H & K); pose proof (L k H) as A.
  - replace l with k by lia. cbn [locate]. split; auto.
    intros i I. specialize (L i I). lia.
  - cbn [locate]. destruct (l <? h) eqn:Y.
    + apply Nat.ltb_lt in Y. set (i:=(l+h)/2).
      assert (M : l <= i < h).
      { unfold i. pose proof (Nat.div_mod (l+h) 2 ltac:(lia)).
        pose proof (Nat.mod_upper_bound (l+h) 2 ltac:(lia)). lia. }
      destruct (test i) eqn:R.
      * apply IH; [lia|exact L|]. now apply T.
      * apply IH; [lia| |now exists k]. intros j J.
        destruct (Nat.le_gt_cases j i) as [E|E]; [|lia].
        assert (test i = true) by (apply T; now exists j). congruence.
    + apply Nat.ltb_ge in Y. replace l with k by lia. split; auto.
      intros i I. specialize (L i I). lia.
Qed.

Record interval := Range { first : nat; last : nat }.
Definition inside (i : nat) (h : interval) := first h <= i <= last h.
Definition exact_hull (P : nat -> Prop) (h : interval) :=
  P (first h) /\ P (last h) /\ forall i, P i -> inside i h.

Definition hull (minimum cap example : nat) (below above : nat -> bool) :=
  Range (locate below (example - minimum) minimum example)
        (cap - locate (fun j => above (cap-j)) (cap-example) 0 (cap-example)).

Theorem hull_exact (P : nat -> Prop) minimum cap example below above :
  (forall i, P i -> minimum <= i <= cap) -> P example ->
  threshold P below ->
  (forall j, above j = true <-> exists i, P i /\ j <= i) ->
  exact_hull P (hull minimum cap example below above).
Proof.
  intros bounds E L U.
  assert (small : forall i, P i -> minimum <= i) by
    (intros i H; specialize (bounds i H); lia).
  assert (has : exists i, P i /\ i <= example) by (now exists example).
  pose proof (locate_min L (Nat.le_refl _) small has) as [A B].
  set (mirror := fun i => exists j, P j /\ i = cap-j).
  assert (rev : threshold mirror (fun i => above (cap-i))).
  { intro i. rewrite U. split.
    - intros (j & H & C). exists (cap-j). split; [now exists j|lia].
    - intros (d & (j & H & R) & C). exists j; split; auto. lia. }
  assert (base : forall i, mirror i -> 0 <= i) by (intros;lia).
  assert (top : exists i, mirror i /\ i <= cap-example).
  { exists (cap-example). split; [now exists example|auto]. }
  pose proof (locate_min rev (Nat.le_refl _) base top) as [(k & K & V) W].
  rewrite Nat.sub_0_r in V, W.
  unfold exact_hull, hull, inside. cbn [first last].
  pose proof (bounds k K) as BK.
  split; [exact A|]. split.
  - rewrite V. replace (cap-(cap-k)) with k by lia. exact K.
  - intros j J. split; [now apply B|].
    assert (mirror (cap-j)) by (now exists j).
    specialize (W (cap-j) H). specialize (bounds j J). lia.
Qed.

Lemma unique_hull P a b :
  exact_hull P a -> exact_hull P b -> a = b.
Proof.
  destruct a as [l h], b as [u v].
  unfold exact_hull, inside; simpl. intros [L [H S]] [U [V T]].
  pose proof (S _ U). pose proof (S _ V).
  pose proof (T _ L). pose proof (T _ H). f_equal; lia.
Qed.
