(* A selected read needs support for every earlier request and lookup.
   Those occurrences cannot share an endpoint or cross the read. This
   argument concerns the strict proof policy, not semantic inequality. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Finite.
Variable edge : nat -> nat -> Prop.

(* Choose a peer for each occurrence in a finite prefix without an
   axiom of choice. The inverse need not be specified in advance. *)
Lemma injective_cover xs ys :
  NoDup xs ->
  (forall x, In x xs -> exists y, In y ys /\ edge x y) ->
  (forall x z y, In x xs -> In z xs -> edge x y -> edge z y -> x=z) ->
  length xs <= length ys.
Proof.
  intros D C I.
  enough (exists image, NoDup image /\ incl image ys /\
      length image = length xs /\
      (forall y, In y image -> exists x, In x xs /\ edge x y)) as H.
  { destruct H as (im & U & S & E & _).
    rewrite <- E. now apply NoDup_incl_length. }
  induction D as [|x xs N D IH].
  - exists []. repeat split; auto using NoDup_nil; intros ? H; inversion H.
  - destruct (C x (or_introl eq_refl)) as (y & Y & XY).
    destruct IH as (im & U & S & E & M).
    + intros z Z. apply C. now right.
    + intros z z' q Z Z'. apply I; now right.
    + exists (y::im). split.
      * constructor; auto. intros A. destruct (M y A) as (z & Z & ZY).
        assert (x=z) by (eapply I; [now left|now right; exact Z|exact XY|exact ZY]).
        congruence.
      * split; [now apply incl_cons|]. split; [simpl; congruence|].
        intros q [<-|H].
        -- exists x. split; [now left|assumption].
        -- destruct (M q H) as (z & Z & ZQ). exists z. split; [now right|assumption].
Qed.
End Finite.

Definition earlier (mark : nat -> bool) n := filter mark (seq 0 n).
Lemma earlier_spec mark i x :
  In x (earlier mark i) <-> x < i /\ mark x = true.
Proof. unfold earlier. rewrite filter_In, in_seq. intuition lia. Qed.

(* The links below are the links for one class of immovable events.
   The four clauses come from the support and endpoint checks, catalog,
   exclusion of inversions, and exclusion of shared helper endpoints. *)
Definition directed (mark peer : nat -> bool) i j (links : nat -> nat -> Prop) :=
  (forall x, x<i -> mark x=true -> exists y, links x y) /\
  (forall x y, links x y -> mark x=true -> peer y=true) /\
  (forall x y, links x y -> x<i -> y<j) /\
  (forall x z y, links x y -> links z y -> x=z).
Lemma before_bound mark peer i j links :
  directed mark peer i j links ->
  length (earlier mark i) <= length (earlier peer j).
Proof.
  intros (C & K & B & U). apply (injective_cover links).
  - apply NoDup_filter, seq_NoDup.
  - intros x X. apply earlier_spec in X as [L M].
    destruct (C x L M) as [y Y]. exists y. split; [|assumption].
    apply earlier_spec. split; eauto.
  - intros x z y _ _. apply U.
Qed.

Definition paired_prefix mark peer i j :=
  exists links, directed mark peer i j links /\
    directed peer mark j i (fun x y => links y x).
Theorem prefix_count mark peer i j :
  paired_prefix mark peer i j ->
  length (earlier mark i) = length (earlier peer j).
Proof.
  intros [links [X Y]]. apply Nat.le_antisymm; eapply before_bound; eauto.
Qed.

Section Sequences.
Context {Payload : Type}.
Variables reqL reqR hitL hitR : nat -> bool.
Variables fieldsL fieldsR : nat -> Payload.

Definition stamp (req hit : nat -> bool) (fields : nat -> Payload) i :=
  (length (earlier req i), length (earlier hit i), fields i).
Definition visit i j :=
  paired_prefix reqL reqR i j /\ paired_prefix hitL hitR i j /\
  fieldsL i = fieldsR j.

(* Keep the two counts and the payload together at each visit. This
   includes matching two empty sequences and repeated visits. *)
Theorem observations_necessary xs ys :
  Forall2 visit xs ys ->
  map (stamp reqL hitL fieldsL) xs = map (stamp reqR hitR fieldsR) ys.
Proof.
  induction 1 as [|i j xs ys [A [B F]] _ IH]; [reflexivity|].
  cbn [map]. unfold stamp at 1 3. rewrite (prefix_count _ _ _ _ A),
    (prefix_count _ _ _ _ B), F, IH. reflexivity.
Qed.
End Sequences.

(* The same position in two alternative histories need not have the
   same field, or even the same kind of event. Fix the input only. *)
Section Alternatives.
Context {Payload : Type}.
Record history := {
  request : nat -> bool;
  lookup : nat -> bool;
  fields : nat -> Payload;
  positions : list nat
}.
Definition signature h :=
  map (stamp (request h) (lookup h) (fields h)) (positions h).
Definition supported_read x y :=
  Forall2 (visit (request x) (request y) (lookup x) (lookup y) (fields x) (fields y))
    (positions x) (positions y).
Theorem no_supported_peer x (active : history -> Prop) :
  (forall y, active y -> signature x <> signature y) ->
  ~ exists y, active y /\ supported_read x y.
Proof.
  intros gap (y & A & links). apply (gap y A). now apply observations_necessary.
Qed.
End Alternatives.

Print Assumptions injective_cover.
Print Assumptions prefix_count.
Print Assumptions observations_necessary.
Print Assumptions no_supported_peer.
