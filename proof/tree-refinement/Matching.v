From Stdlib Require Import List Bool PeanoNat PArith.
From TreeRefinement Require Import Model Index.
Import ListNotations.
Set Implicit Arguments.

Section Degrees.
Context {A B : Type}.
Variable xs : enumeration A.

Fixpoint neighbors (es : list (A * B)) a :=
  match es with
  | [] => []
  | (x,b) :: rest =>
      if decide xs a x then b :: neighbors rest a else neighbors rest a
  end.

Lemma neighbor_iff es a b : In b (neighbors es a) <-> In (a,b) es.
Proof.
  induction es as [|[x y] es IH]; [reflexivity|].
  cbn. destruct (decide xs a x) as [->|N]; cbn; rewrite IH.
  - split; intros [E|E]; [left; now subst|auto|inversion E; auto|auto].
  - split; [auto|]. intros [E|E]; [congruence|auto].
Qed.

Lemma neighbors_once es a : NoDup es -> NoDup (neighbors es a).
Proof.
  induction 1 as [|[x y] es N _ IH]; [constructor|].
  cbn. destruct (decide xs a x) as [->|N']; [|exact IH].
  constructor; [now rewrite neighbor_iff|exact IH].
Qed.

Lemma degree_one es a (nd : NoDup es) (P : B -> Prop)
  (spec : forall b, In (a,b) es <-> P b) :
  (length (neighbors es a) =? 1) = true <-> exists! b, P b.
Proof.
  rewrite Nat.eqb_eq.
  assert (M : forall b, In b (neighbors es a) <-> P b).
  { intro b. now rewrite neighbor_iff. }
  pose proof (neighbors_once a nd) as D.
  destruct (neighbors es a) as [|x [|y l]]; cbn in *.
  - split; [discriminate|]. intros (b & H & _). now apply M in H.
  - split; [|auto]. intros _. exists x. split; [apply M; auto|].
    intros b H. apply M in H. tauto.
  - split; [discriminate|]. intros (b & _ & U).
    inversion D as [|? ? N _]; subst. apply False_ind, N.
    left. transitivity b; [symmetry|]; apply U; apply M; auto.
Qed.
End Degrees.

Definition prod_swap {A B} (p : A * B) := (snd p, fst p).

Definition degrees {A B} (xs : enumeration A) (ys : enumeration B) (es : list (A * B)) :=
  let rev := map (@prod_swap A B) es in
  every xs (fun a => length (neighbors xs es a) =? 1) &&
  every ys (fun b => length (neighbors ys rev b) =? 1).

Lemma degrees_spec {A B} (xs : enumeration A) (ys : enumeration B)
  (es : list (A * B)) (nd : NoDup es) (E : A -> B -> Prop)
  (spec : forall a b, In (a,b) es <-> E a b) :
  degrees xs ys es = true <-> pointwise E.
Proof.
  unfold degrees, pointwise. rewrite andb_true_iff, !every_spec.
  assert (rev_nd : NoDup (map (@prod_swap A B) es)).
  { apply NoDup_map_NoDup_ForallPairs; [|assumption].
    intros [x y] [x' y'] _ _ Eq. now inversion Eq. }
  assert (rev : forall b a, In (b,a) (map (@prod_swap A B) es) <-> E a b).
  { intros b a. rewrite <- spec, in_map_iff. split.
    - intros ([x y] & Eq & H). now inversion Eq; subst.
    - intro H. now exists (a,b). }
  split; intros [l r]; split; intro x.
  - apply (proj1 (degree_one xs x nd _ (spec x))), l.
  - apply (proj1 (degree_one ys x rev_nd _ (rev x))), r.
  - apply (proj2 (degree_one xs x nd _ (spec x))), l.
  - apply (proj2 (degree_one ys x rev_nd _ (rev x))), r.
Qed.

(* Evidence about the semantic edge, never a program verdict. *)
Inductive answer := Yes | No | Open.
Definition lower q := match q with Yes => true | _ => false end.
Definition upper q := match q with No => false | _ => true end.

Definition included {A B} (P Q : A -> B -> Prop) :=
  forall a b, P a b -> Q a b.

Lemma sandwiched {A B} (P E Q : A -> B -> Prop) :
  included P E -> included E Q -> pointwise P -> pointwise Q -> pointwise E.
Proof.
  intros PE EQ [Pl Pr] [Ql Qr]. split.
  - intro a. destruct (Pl a) as (b & H & _), (Ql a) as (z & _ & U).
    exists b. split; [auto|]. intros c F.
    rewrite <- (U b (EQ _ _ (PE _ _ H))). auto.
  - intro b. destruct (Pr b) as (a & H & _), (Qr b) as (z & _ & U).
    exists a. split; [auto|]. intros c F.
    rewrite <- (U a (EQ _ _ (PE _ _ H))). auto.
Qed.

Section Evidence.
Context {A B : Type}.
Variables (xs : enumeration A) (ys : enumeration B).
Variables (left : A -> positive) (right : B -> positive).
Variable query : A -> B -> answer.

Definition table :=
  map (fun p => (p, query (fst p) (snd p))) (candidates xs ys left right).

Definition select (test : answer -> bool) (rows : list ((A * B) * answer)) :=
  map fst (filter (fun r => test (snd r)) rows).

Lemma select_filter test :
  select test table =
  filter (fun p => test (query (fst p) (snd p))) (candidates xs ys left right).
Proof.
  unfold select, table. induction (candidates xs ys left right) as [|[x y] l IH].
  - reflexivity.
  - cbn. destruct (test (query x y)); cbn; now rewrite IH.
Qed.

Definition bound (test : answer -> bool) a b :=
  In (a,b) (candidates xs ys left right) /\ test (query a b) = true.

Lemma bound_degrees test :
  degrees xs ys (select test table) = true <-> pointwise (bound test).
Proof.
  rewrite select_filter. apply degrees_spec.
  - apply NoDup_filter, candidates_once.
  - intros a b. now rewrite filter_In.
Qed.

Definition completion E := included (bound lower) E /\ included E (bound upper).

Lemma lower_upper : included (bound lower) (bound upper).
Proof.
  intros a b [C H]. split; [assumption|]. destruct (query a b); easy.
Qed.

(* Evaluate the edge test once per candidate in the shared table.
   Lower and upper are the two extreme completions. *)
Definition certified :=
  let rows := table in
  degrees xs ys (select lower rows) && degrees xs ys (select upper rows).

Theorem certified_iff :
  certified = true <-> forall E, completion E -> pointwise E.
Proof.
  unfold certified. rewrite andb_true_iff, !bound_degrees.
  split.
  - intros [P Q] E [PE EQ]. eapply sandwiched; eauto.
  - intros all. split; apply all; split; try apply lower_upper;
      unfold included; auto.
Qed.

Theorem open_blocks a b :
  In (a,b) (candidates xs ys left right) -> query a b = Open -> certified = false.
Proof.
  intros C O. apply not_true_iff_false. unfold certified.
  rewrite andb_true_iff, !bound_degrees. intros [[Pl _] [Ql _]].
  destruct (Pl a) as (x & P & _), (Ql a) as (y & _ & U).
  assert (x = b).
  { rewrite <- (U x (lower_upper P)). apply U. split; [auto|now rewrite O]. }
  subst x. destruct P as [_ P]. now rewrite O in P.
Qed.

(* One-sided answers may be incomplete. A No must refute the edge. *)
Definition accurate (E : A -> B -> Prop) :=
  forall a b, In (a,b) (candidates xs ys left right) ->
    match query a b with Yes => E a b | No => ~ E a b | Open => True end.

Theorem true_completion E :
  covers xs ys left right E -> accurate E -> completion E.
Proof.
  intros cover ok. split.
  - intros a b [C H]. specialize (ok a b C). destruct (query a b); easy.
  - intros a b H. split; [auto|]. specialize (ok a b (cover a b H)).
    destruct (query a b); easy.
Qed.

Theorem exact_iff E (cover : covers xs ys left right E) (ok : accurate E)
  (closed : forall a b, In (a,b) (candidates xs ys left right) -> query a b <> Open) :
  certified = true <-> graph E.
Proof.
  rewrite <- (pointwise_iff_graph E xs), certified_iff.
  destruct (true_completion cover ok) as [L U]. split.
  - intro H. now apply H.
  - intros P F [LF FU].
    assert (UL : included (bound upper) (bound lower)).
    { intros a b [C H]. split; [assumption|]. specialize (closed a b C).
      destruct (query a b); easy. }
    apply (@sandwiched A B E F E); try assumption.
    + intros a b H. apply LF, UL, U, H.
    + intros a b H. apply L, UL, FU, H.
Qed.
End Evidence.

Theorem same_family_queries {A B} (xs : enumeration A) (ys : enumeration B)
  left right q q' (agree : forall a b, left a = right b -> q a b = q' a b) :
  table xs ys left right q = table xs ys left right q'.
Proof.
  unfold table. apply map_ext_in. intros [a b] H. cbn.
  apply candidate_iff in H. now rewrite (agree a b H).
Qed.

(* Use on either endpoint, with neighbors of the lower and upper
   tables respectively. Pending describes LOCAL possibilities only. *)
Inductive status := Missing | Forced | Multiple | Pending.

Section Diagnosis.
Context {X : Type}.

Definition diagnose (lo hi : list X) :=
  match lo, hi with
  | _, [] => Missing
  | [_], [_] => Forced
  | _ :: _ :: _, _ => Multiple
  | _, _ => Pending
  end.

Definition between (lo hi : list X) (P : X -> Prop) :=
  (forall x, In x lo -> P x) /\ (forall x, P x -> In x hi).

Lemma many x y l (P : X -> Prop) :
  NoDup (x :: y :: l) -> (forall z, In z (x :: y :: l) -> P z) ->
  exists u v, P u /\ P v /\ u <> v.
Proof.
  intros D H. inversion D as [|? ? N _]; subst.
  exists x, y. repeat split; [apply H|apply H|intro E; apply N]; simpl; auto.
Qed.

Theorem diagnose_spec (lo hi : list X)
  (L : NoDup lo) (H : NoDup hi) (sub : incl lo hi) :
  match diagnose lo hi with
  | Missing => forall P, between lo hi P -> forall x, ~ P x
  | Forced => forall P, between lo hi P -> exists! x, P x
  | Multiple => forall P, between lo hi P -> exists x y, P x /\ P y /\ x <> y
  | Pending =>
      (exists P, between lo hi P /\ exists! x, P x) /\
      (exists P, between lo hi P /\ ~ (exists! x, P x))
  end.
Proof.
  destruct hi as [|y r].
  - destruct lo as [|x [|z l]]; intros P [_ U] a Ha; exact (U a Ha).
  - destruct lo as [|x [|z l]].
    + split.
      * exists (eq y). split.
        -- split; [intros a F; contradiction|intros a <-; now left].
        -- exists y. now split.
      * exists (fun _ => False). split; [split; easy|intros (a & F & _); easy].
    + destruct r as [|z l].
      * intros P [D U]. exists x. split; [apply D; now left|].
        intros a Ha. specialize (sub x (or_introl eq_refl)).
        specialize (U a Ha). simpl in *. intuition congruence.
      * split.
        -- exists (eq x). split.
           ++ split; [simpl; tauto|intros a <-; apply sub; now left].
           ++ exists x. now split.
        -- exists (fun a => In a (y :: z :: l)). split; [split; auto|].
           intros (a & _ & U). inversion H as [|? ? N _]; subst.
           apply N. left. transitivity a; [symmetry|]; apply U; simpl; auto.
    + intros P [D _]. exact (many P L D).
Qed.
End Diagnosis.

Lemma evidence_neighbors {A B} (xs : enumeration A) (ys : enumeration B)
  left right query E (c : completion xs ys left right query E) a :
  let rows := table xs ys left right query in
  let lo := neighbors xs (select lower rows) a in
  let hi := neighbors xs (select upper rows) a in
  NoDup lo /\ NoDup hi /\ incl lo hi /\ between lo hi (E a).
Proof.
  cbn zeta. rewrite !select_filter. destruct c as [L U].
  split; [apply neighbors_once, NoDup_filter, candidates_once|].
  split; [apply neighbors_once, NoDup_filter, candidates_once|].
  split.
  - intros b. rewrite !neighbor_iff, !filter_In. intro H. apply U, L, H.
  - split; intro b; rewrite neighbor_iff, filter_In; [apply L|apply U].
Qed.
