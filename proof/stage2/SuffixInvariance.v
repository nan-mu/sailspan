(* A local test fixes all roles it uses, including candidates and order
   anchors. An event retains its original occurrence, guard and fields.
   Logical bytes include the resource and, for maps, the map ID and key. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

(* A native transfer has an exclusive end. The conservative suffix interval
   uses an inclusive last byte, even when that is the last machine address. *)
Theorem byte_intersection start width first last : 0 < width -> first <= last ->
  (start <= last /\ first < start + width <->
   exists b, start <= b < start + width /\ first <= b <= last).
Proof.
  intros W L. split.
  - intro H. exists (Nat.max start first). lia.
  - intros (b & A & B). lia.
Qed.

Section Suffix.
Context {Event Site Byte Verdict : Type}.
Variable site : Event -> Site.
Variable selected : Site -> bool.
Variable accesses writes : Event -> list Byte.
Variable byte_eq : Byte -> Byte -> bool.
Hypothesis byte_eq_spec : forall a b, byte_eq a b = true <-> a = b.
Variable ordered : list Event -> list Event -> bool.

Record summary := {
  may_visit : list Site;
  may_write : list Byte;
  preserves_order : bool
}.

Definition target e := selected (site e).
Definition footprint p := flat_map accesses (filter target p).
Definition touches p b := existsb (byte_eq b) (footprint p).
Definition relevant p e := target e || existsb (touches p) (writes e).
Definition view p w := filter (relevant p) w.

(* These are obligations on the producer for every feasible continuation
   at the given input. No claim follows from an observed sample alone. *)
Definition bounds p s tail :=
  incl (map site tail) (may_visit s) /\
  incl (flat_map writes tail) (may_write s) /\
  (preserves_order s = true -> ordered p tail = true).

Definition safe p s :=
  preserves_order s &&
  negb (existsb selected (may_visit s)) &&
  negb (existsb (touches p) (may_write s)).

Lemma touches_exact p b : touches p b = true <-> In b (footprint p).
Proof.
  unfold touches. rewrite existsb_exists. split.
  - intros (c & C & E). apply byte_eq_spec in E. now subst.
  - intro B. exists b. split; [exact B | now apply byte_eq_spec].
Qed.

Theorem safe_exact p s : safe p s = true <->
  preserves_order s = true /\
  (forall k, In k (may_visit s) -> selected k = false) /\
  (forall b, In b (may_write s) -> ~ In b (footprint p)).
Proof.
  unfold safe. rewrite !andb_true_iff, !negb_true_iff.
  setoid_rewrite <- Bool.not_true_iff_false.
  rewrite !existsb_exists. setoid_rewrite <- touches_exact.
  firstorder.
Qed.

Lemma suffix_disjoint p s tail : safe p s = true -> bounds p s tail ->
  ordered p tail = true /\
  forall e, In e tail -> target e = false /\
    forall b, In b (writes e) -> ~ In b (footprint p).
Proof.
  intros S (V & W & O). apply safe_exact in S as (P & N & D).
  split; [now apply O|]. intros e E. split.
  - apply N, V. now apply in_map.
  - intros b B. apply D, W. apply in_flat_map. now exists e.
Qed.

Lemma unchanged_filter (test : Event -> bool) p tail :
  (forall e, In e tail -> test e = false) ->
  filter test (p ++ tail) = filter test p.
Proof.
  intros H. rewrite filter_app.
  assert (F : filter test tail = []).
  { induction tail as [|e t IH]; [reflexivity|].
    simpl. rewrite H by now left. apply IH. intros a A. apply H. now right. }
  now rewrite F, app_nil_r.
Qed.

(* Word equality retains visit counts, payloads and relative order, even
   for multiple occurrences of a role or an empty word at this input. *)
Theorem visits_unchanged p s tail : safe p s = true -> bounds p s tail ->
  filter target (p ++ tail) = filter target p.
Proof.
  intros S B. apply unchanged_filter. intros e E.
  exact (proj1 (proj2 (suffix_disjoint p s tail S B) e E)).
Qed.

Theorem view_unchanged p s tail : safe p s = true -> bounds p s tail ->
  ordered p tail = true /\ view p (p ++ tail) = view p p.
Proof.
  intros S B. destruct (suffix_disjoint p s tail S B) as [O D].
  split; [exact O|]. apply unchanged_filter. intros e E.
  destruct (D e E) as [T W]. unfold relevant. rewrite T. simpl.
  apply Bool.not_true_iff_false. rewrite existsb_exists.
  intros (b & I & H). apply (W b I). now apply touches_exact.
Qed.

Variable judge : list Event -> Verdict.
Definition check p s :=
  if safe p s then Some (judge (view p p)) else None.
Definition completed p tail :=
  if ordered p tail then Some (judge (view p (p ++ tail))) else None.

Theorem local_invariant p s v : check p s = Some v ->
  forall tail, bounds p s tail -> completed p tail = Some v.
Proof.
  unfold check, completed. destruct (safe p s) eqn:S; [|discriminate].
  intros H tail B. destruct (view_unchanged p s tail S B) as [O E].
  now rewrite O, E.
Qed.

Theorem paired_invariant (compare : list Event -> list Event -> Verdict)
    l r sl sr tl tr :
  safe l sl = true -> safe r sr = true ->
  bounds l sl tl -> bounds r sr tr ->
  compare (view l (l ++ tl)) (view r (r ++ tr)) = compare (view l l) (view r r).
Proof.
  intros L R BL BR.
  now rewrite (proj2 (view_unchanged _ _ _ L BL)), (proj2 (view_unchanged _ _ _ R BR)).
Qed.

(* Review is conservative. An over-approximation may block even when the
   offending event never occurs on an actual continuation. *)
Theorem review_exact p s : check p s = None <->
  preserves_order s = false \/
  (exists k, In k (may_visit s) /\ selected k = true) \/
  (exists b, In b (may_write s) /\ In b (footprint p)).
Proof.
  assert (B : check p s = None <-> safe p s = false).
  { unfold check. destruct (safe p s); split; congruence. }
  rewrite B. unfold safe. rewrite !andb_false_iff, !negb_false_iff,
    !existsb_exists. setoid_rewrite touches_exact. tauto.
Qed.

Theorem changed_blocks p s tail : bounds p s tail ->
  completed p tail <> Some (judge (view p p)) -> check p s = None.
Proof.
  intros B H. unfold check. destruct (safe p s) eqn:S; auto.
  exfalso. apply H. destruct (view_unchanged p s tail S B) as [O E].
  unfold completed. now rewrite O, E.
Qed.
End Suffix.

Print Assumptions byte_intersection.
Print Assumptions touches_exact.
Print Assumptions safe_exact.
Print Assumptions suffix_disjoint.
Print Assumptions visits_unchanged.
Print Assumptions view_unchanged.
Print Assumptions local_invariant.
Print Assumptions paired_invariant.
Print Assumptions review_exact.
Print Assumptions changed_blocks.
