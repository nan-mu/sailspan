(** Proof that the second index preserves the entire refinement relation.
    The counterexample for a group uses one input and one source history. *)
From Stdlib Require Import List PArith.
From TreeRefinement Require Import Model Locations Postings.
Set Implicit Arguments.

Section Selection.
Context {I V A H B K : Type}.
Variables (L : forest I positive V A H) (R : forest I positive V B K).
Variable key : positive -> V -> positive.
Variables (la : A -> option positive) (lb : B -> option positive).
Hypothesis left_cert : certified L key la.
Hypothesis right_cert : certified R key lb.

Theorem coordinate_obstruction a :
  (exists k, la a = Some k) ->
  exists i h v,
    valid L i h = true /\ cell L i h a = Some v /\
    forall b, kind L a = kind R b -> ~compatible (la a) (lb b) ->
      forall g, valid R i g = true -> cell R i g b <> Some v.
Proof.
  intros [s E]. destruct (@left_cert a s E) as [[i [h [P [v [Q X]]]]] _].
  exists i, h, v. split; [assumption|]. split; [assumption|].
  intros b C N g W T. rewrite E in N.
  destruct (lb b) as [t|] eqn:F; [|now apply N].
  destruct (@right_cert b t F) as [_ M]. apply N. simpl.
  apply (M i g). split; [assumption|]. exists v. now rewrite <- C.
Qed.

Theorem refinement_compatible a b :
  refines L R a b -> compatible (la a) (lb b).
Proof.
  intros [C M]. destruct (la a) as [s|] eqn:E; [|exact Logic.I].
  destruct (lb b) as [t|] eqn:F; [|exact Logic.I].
  destruct (@left_cert a s E) as [[i [h [P [v [Q X]]]]] _].
  destruct (@right_cert b t F) as [_ Z].
  destruct (M i (Some v) (ex_intro _ h (conj P Q))) as [g [V0 W]].
  apply (Z i g). split; [assumption|]. exists v. now rewrite <- C.
Qed.

Variables (xs : enumeration A) (ys : enumeration B).
Definition pairs := listed xs ys (kind L) (kind R) la lb.
Definition retained a b := In (a,b) pairs /\ refines L R a b.
Definition equivalent a b := refines L R a b /\ refines R L b a.
Definition both a b := In (a,b) pairs /\ equivalent a b.

Lemma forward_iff a b : retained a b <-> refines L R a b.
Proof.
  unfold retained. split; [tauto|]. intro E. split; [|exact E].
  apply listed_iff. split; [exact (proj1 E)|now apply refinement_compatible].
Qed.

Lemma both_iff a b : both a b <-> equivalent a b.
Proof.
  unfold both, equivalent. pose proof (forward_iff a b) as W.
  unfold retained in W. tauto.
Qed.

Lemma endpoints_iff {X Y : Type} (E F : X -> Y -> Prop)
  (same : forall x y, E x y <-> F x y) :
  pointwise E <-> pointwise F.
Proof.
  unfold pointwise. unfold unique. setoid_rewrite same. reflexivity.
Qed.

Theorem same_unique : pointwise both <-> pointwise equivalent.
Proof. apply endpoints_iff. exact both_iff. Qed.

Theorem same_joint : joint L R both <-> joint L R equivalent.
Proof.
  unfold joint, row_match. setoid_rewrite both_iff. reflexivity.
Qed.

Theorem same_reverse :
  joint R L (fun b a => both a b) <-> joint R L (fun b a => equivalent a b).
Proof.
  unfold joint, row_match. setoid_rewrite both_iff. reflexivity.
Qed.

Theorem all_refutations a :
  (forall b, In (a,b) pairs -> ~refines L R a b) <-> forall b, ~refines L R a b.
Proof.
  split; [|auto]. intros W b E. apply (W b); [|exact E].
  now apply forward_iff in E as [D _].
Qed.

Theorem answer_unchanged :
  (pointwise both /\ joint L R both /\ joint R L (fun b a => both a b)) <->
  (pointwise equivalent /\ joint L R equivalent /\ joint R L (fun b a => equivalent a b)).
Proof. rewrite same_unique, same_joint, same_reverse. reflexivity. Qed.
End Selection.
