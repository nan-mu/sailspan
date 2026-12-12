From Stdlib Require Import List Bool PArith.
From TreeRefinement Require Import Model Index Matching.
Set Implicit Arguments.

Definition equality (X : Type) := forall x y : X, {x = y} + {x <> y}.
Definition equal {X} (d : equality X) x y := if d x y then true else false.

Lemma equal_spec {X} (d : equality X) x y : equal d x y = true <-> x = y.
Proof. unfold equal. destruct (d x y); easy. Qed.

Definition option_dec {X} (d : equality X) : equality (option X).
Proof. unfold equality in *. decide equality. Defined.

Section Finite.
Context {I C V A B H K : Type}.
Variables (inputs : enumeration I) (hs : enumeration H) (ks : enumeration K).
Variables (dc : equality C) (dv : equality V).
Variables (L : forest I C V A H) (R : forest I C V B K).

Definition refinesb a b :=
  equal dc (kind L a) (kind R b) &&
  every inputs (fun i =>
    every hs (fun h => implb (valid L i h)
      (some ks (fun k => valid R i k &&
         equal (option_dec dv) (cell L i h a) (cell R i k b))))).

Theorem refinesb_spec a b : refinesb a b = true <-> refines L R a b.
Proof.
  unfold refinesb. rewrite andb_true_iff, equal_spec, every_spec.
  split; intros [E M]; split; [exact E| |exact E|].
  - intros i v (h & Hv & <-). specialize (M i).
    rewrite every_spec in M. specialize (M h).
    rewrite implb_true_iff in M. specialize (M Hv).
    apply some_spec in M as [k W]. rewrite andb_true_iff, equal_spec in W.
    exists k. intuition.
  - intro i. apply every_spec. intro h. rewrite implb_true_iff, some_spec.
    intro Hv. destruct (M i _ (ex_intro _ h (conj Hv eq_refl))) as (k & Vk & Eq).
    exists k. rewrite andb_true_iff, equal_spec. auto.
Qed.

Variables (xs : enumeration A) (ys : enumeration B).
Variables (left : A -> positive) (right : B -> positive).

Definition edges :=
  filter (fun p => refinesb (fst p) (snd p)) (candidates xs ys left right).

Lemma edges_spec (coverage : covers xs ys left right (refines L R)) a b :
  In (a,b) edges <-> refines L R a b.
Proof.
  unfold edges. rewrite filter_In, refinesb_spec. split; [apply proj2|].
  intro E. split; [apply coverage|]; exact E.
Qed.

Theorem local_spec (coverage : covers xs ys left right (refines L R)) :
  degrees xs ys edges = true <-> graph (refines L R).
Proof.
  rewrite <- (pointwise_iff_graph _ xs). apply degrees_spec.
  - apply NoDup_filter, candidates_once.
  - apply edges_spec, coverage.
Qed.

(* The existential is OUTSIDE the universal quantification over edges. *)
Definition synchronized (es : list (A * B)) :=
  every inputs (fun i =>
    every hs (fun h => implb (valid L i h)
      (some ks (fun k => valid R i k &&
        forallb (fun p => equal (option_dec dv)
          (cell L i h (fst p)) (cell R i k (snd p))) es)))).

Theorem synchronized_spec (coverage : covers xs ys left right (refines L R)) :
  synchronized edges = true <-> joint L R (refines L R).
Proof.
  unfold synchronized, joint. rewrite every_spec. split.
  - intros M i h Hv. specialize (M i). rewrite every_spec in M.
    specialize (M h). rewrite implb_true_iff in M. specialize (M Hv).
    apply some_spec in M as [k W]. rewrite andb_true_iff, forallb_forall in W.
    destruct W as [Vk P]. exists k. split; [exact Vk|]. intros a b E.
    apply (proj1 (equal_spec (option_dec dv) _ _)).
    apply (P (a,b)). now apply edges_spec.
  - intros M i. apply every_spec. intro h. rewrite implb_true_iff, some_spec.
    intro Hv. destruct (M i h Hv) as (k & Vk & W).
    exists k. rewrite andb_true_iff, forallb_forall. split; [exact Vk|].
    intros [a b] E. apply equal_spec, W. now apply edges_spec.
Qed.

Variable classify : C -> positive.
Definition aligned := factors xs L left classify && factors ys R right classify.

Definition check :=
  if aligned then
    let es := edges in
    if degrees xs ys es then synchronized es else false
  else false.

Theorem check_spec :
  check = true <->
  aligned = true /\ graph (refines L R) /\ joint L R (refines L R).
Proof.
  unfold check. destruct aligned eqn:E; [|easy].
  unfold aligned in E. apply andb_true_iff in E as [X Y].
  pose proof (factor_coverage xs ys left right classify X Y) as cov.
  rewrite <- (local_spec cov), <- (synchronized_spec cov).
  destruct (degrees xs ys edges); easy.
Qed.

Corollary check_sound : check = true ->
  exists f, bijective f /\ (forall a b, refines L R a b <-> f a = b) /\
    forall i r, behavior L (fun a => a) i r -> behavior R f i r.
Proof.
  rewrite check_spec. intros [_ [G J]].
  eapply (refinement_sound (L := L) (R := R) xs (edge := refines L R)); [|auto|exact J].
  now apply (pointwise_iff_graph _ xs).
Qed.
End Finite.
