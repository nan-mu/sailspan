(* Counting uses one side's original directory, even if a role has no
   visits on the current contract. A union of supported edges is used
   only to answer existential questions about individual endpoints. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Section Support.
Context {Role Edge : Type}.
Variable incident : Role -> Edge -> Prop.
Variable valid : (Edge -> bool) -> Prop.
Definition supported e := exists m, valid m /\ m e = true.
Definition positive r := exists e, incident r e /\ supported e.

Lemma one_witness r :
  positive r <-> exists m e, valid m /\ incident r e /\ m e = true.
Proof. unfold positive, supported. firstorder. Qed.

(* The anchor is mandatory only for relations covering its endpoint.
   This argument cannot attribute a conflict between two mandatory
   edges to either individual tree. *)
Lemma forced_exclusion r anchor rejected :
  (forall m, valid m -> exists e, incident r e /\ m e = true) ->
  (forall e, incident r e -> e = anchor) ->
  (forall m, valid m -> m anchor = true -> m rejected = true -> False) ->
  ~supported rejected.
Proof.
  intros C U F (m & V & R). destruct (C m V) as (e & E & T).
  rewrite (U e E) in T. exact (F m V T R).
Qed.

Lemma relaxation (test : (Edge -> bool) -> Prop) :
  (forall m, valid m -> test m) ->
  (forall m, ~test m) -> forall m, ~valid m.
Proof. firstorder. Qed.

Variable matches differs : Role -> bool.
Definition unknown r := negb (matches r || differs r).
Definition tally (p:Role->bool) directory := length (filter p directory).

Hypothesis sound_match : forall r, matches r = true <-> positive r.
Hypothesis sound_difference : forall r, differs r = true -> ~positive r.

Lemma partitions d :
  tally matches d + tally differs d + tally unknown d = length d.
Proof.
  unfold tally. induction d as [|r d IH]; [reflexivity|].
  simpl. unfold unknown at 1.
  destruct (matches r) eqn:M, (differs r) eqn:D; simpl; try lia.
  exfalso. apply (sound_difference r D). now apply sound_match.
Qed.

Variable eqr : forall a b : Role, {a=b}+{a<>b}.
Lemma counted_once d r : NoDup d -> In r d -> positive r ->
  count_occ eqr (filter matches d) r = 1.
Proof.
  intros D I P. apply (proj1 (NoDup_count_occ' eqr _)).
  - now apply NoDup_filter.
  - apply filter_In. split; [assumption|now apply sound_match].
Qed.
End Support.

(* Ratios are exact integer pairs here. Conversion to floating point
   belongs to the UI. *)
Definition allowed total unresolved :=
  negb (total =? 0) && (unresolved =? 0).
Definition publish l r u v :=
  if allowed l u && allowed r v then Some (l,r) else None.
Lemma publish_exact l r u v : publish l r u v = Some (l,r) <->
  l>0 /\ r>0 /\ u=0 /\ v=0.
Proof.
  unfold publish, allowed.
  destruct (l =? 0) eqn:A, (u =? 0) eqn:B, (r =? 0) eqn:C, (v =? 0) eqn:D;
    simpl; rewrite ?Nat.eqb_eq, ?Nat.eqb_neq in *; split; try discriminate; try lia; auto.
Qed.

Print Assumptions one_witness.
Print Assumptions forced_exclusion.
Print Assumptions relaxation.
Print Assumptions partitions.
Print Assumptions counted_once.
Print Assumptions publish_exact.
