From Stdlib Require Import List Bool PArith FMapPositive PeanoNat.
From TreeRefinement Require Import Model.
Import ListNotations.
Set Implicit Arguments.

Definition every {A} (xs : enumeration A) (p : A -> bool) := forallb p (items xs).
Definition some {A} (xs : enumeration A) (p : A -> bool) := existsb p (items xs).

Lemma every_spec {A} (xs : enumeration A) p :
  every xs p = true <-> forall x, p x = true.
Proof.
  unfold every. rewrite forallb_forall. split; [intro H; intro x; apply H, complete|auto].
Qed.

Lemma some_spec {A} (xs : enumeration A) p :
  some xs p = true <-> exists x, p x = true.
Proof.
  unfold some. rewrite existsb_exists. split.
  - intros (x & _ & H). now exists x.
  - intros [x H]. exists x. split; [apply complete|assumption].
Qed.

(* Families are supplied by the observer. Factoring both assignments
   through one classification of kinds is sufficient, not required. *)
Definition factors {I C V A H} (xs : enumeration A) (F : forest I C V A H)
  (tag : A -> positive) (classify : C -> positive) :=
  every xs (fun a => Pos.eqb (tag a) (classify (kind F a))).

Section Buckets.
Context {B : Type}.
Variable tag : B -> positive.

Definition bucket (m : PositiveMap.t (list B)) k :=
  match PositiveMap.find k m with Some ys => ys | None => [] end.

Fixpoint build (ys : list B) : PositiveMap.t (list B) :=
  match ys with
  | [] => PositiveMap.empty _
  | y :: rest =>
      let m := build rest in
      PositiveMap.add (tag y) (y :: bucket m (tag y)) m
  end.

Lemma lookup_build ys k :
  bucket (build ys) k = filter (fun b => Pos.eqb k (tag b)) ys.
Proof.
  induction ys as [|y ys IH].
  - unfold bucket. simpl. now rewrite PositiveMap.gempty.
  - cbn [build filter]. destruct (Pos.eqb_spec k (tag y)) as [->|N].
    + unfold bucket at 1. rewrite PositiveMap.gss. now rewrite IH.
    + unfold bucket at 1. rewrite PositiveMap.gso by assumption. exact IH.
Qed.
End Buckets.

Section Index.
Context {A B : Type}.
Variables (xs : enumeration A) (ys : enumeration B).
Variables (left : A -> positive) (right : B -> positive).

Definition candidates :=
  let index := build right (items ys) in
  flat_map (fun a => map (pair a) (bucket index (left a))) (items xs).

Lemma candidate_iff a b : In (a,b) candidates <-> left a = right b.
Proof.
  unfold candidates. rewrite in_flat_map. split.
  - intros (x & _ & H). apply in_map_iff in H as (y & E & H).
    inversion E; subst. rewrite lookup_build, filter_In in H.
    now apply Pos.eqb_eq, H.
  - intro E. exists a. split; [apply complete|]. apply in_map.
    rewrite lookup_build, filter_In, Pos.eqb_eq. split; [apply complete|exact E].
Qed.

Lemma candidates_once : NoDup candidates.
Proof.
  unfold candidates.
  induction (distinct xs) as [|x l N _ IH]; [constructor|].
  cbn [flat_map]. apply NoDup_app; [|assumption|].
  - rewrite lookup_build. apply NoDup_map_NoDup_ForallPairs.
    + intros a b _ _ Eq. now inversion Eq.
    + apply NoDup_filter, distinct.
  - intros p H1 H2. apply in_map_iff in H1 as (b & <- & _).
    apply in_flat_map in H2 as (a & AIn & H2).
    apply in_map_iff in H2 as (y & E & _). inversion E; subst. contradiction.
Qed.

Lemma candidate_count :
  length candidates =
    list_sum (map (fun a => length (bucket (build right (items ys)) (left a))) (items xs)).
Proof.
  unfold candidates. rewrite length_flat_map. f_equal. apply map_ext.
  intro a. apply length_map.
Qed.

Theorem strictly_fewer a b : left a <> right b ->
  length candidates < length (items xs) * length (items ys).
Proof.
  intro N. rewrite <- length_prod. apply Nat.lt_nge. intro ge.
  apply N, candidate_iff.
  apply (NoDup_length_incl candidates_once ge).
  - intros [x y] _. apply in_prod_iff. split; apply complete.
  - apply in_prod_iff. split; apply complete.
Qed.

Definition covers (edge : A -> B -> Prop) :=
  forall a b, edge a b -> In (a,b) candidates.

Theorem factor_coverage {I C V H K} (L : forest I C V A H) (R : forest I C V B K)
  (classify : C -> positive) :
  factors xs L left classify = true -> factors ys R right classify = true ->
  covers (refines L R).
Proof.
  unfold factors. rewrite !every_spec. intros X Y a b [Eq _].
  apply candidate_iff. rewrite (proj1 (Pos.eqb_eq _ _) (X a)), Eq.
  symmetry. now apply Pos.eqb_eq.
Qed.
End Index.
