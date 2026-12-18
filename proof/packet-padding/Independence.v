From Stdlib Require Import List Bool Setoid.
Open Scope bool_scope.
From Sailspan.Lengths Require Import Coverage Packets.
From Sailspan.Padding Require Import Layout.
Set Implicit Arguments.

Section Independence.
Context {F B K : Type} (c : rules F B).
Local Abbreviation X := (packet F B).
Variable R : classes X K.

(* Equal logical inputs may have many legal storage completions. *)
Definition independent :=
  forall x y, legal c x -> legal c y -> erase x = erase y ->
    forall k, R x k -> R y k.

Definition into_normal :=
  forall x, legal c x -> forall k, R x k -> R (normalize c x) k.
Definition from_normal :=
  forall x, legal c x -> forall k, R (normalize c x) k -> R x k.

Theorem two_inclusions :
  independent <-> into_normal /\ from_normal.
Proof.
  split.
  - intros I. split; intros x H.
    + apply I; auto using legal_normalize. now rewrite erase_normalize.
    + apply I; auto using legal_normalize. apply erase_normalize.
  - intros [P Q] x y L M E k A.
    apply Q; auto. unfold normalize. rewrite <- E. now apply P.
Qed.

(* For a completed deterministic classification, forward inclusion
   suffices. Uniqueness is needed only at the chosen completion. *)
Theorem one_inclusion
  (present : forall x, legal c x -> exists k, R x k)
  (unique : forall x, legal c x -> forall k j, R (normalize c x) k ->
              R (normalize c x) j -> k = j) :
  independent <-> into_normal.
Proof.
  rewrite two_inclusions. split; [tauto|].
  intros P. split; [exact P|]. intros x H k E.
  destruct (present x H) as [j J].
  rewrite (unique x H k j E (P x H j J)). exact J.
Qed.

Definition gap x k := legal c x /\ R x k /\ ~ R (normalize c x) k.

Theorem gap_spec :
  (forall x k, R (normalize c x) k \/ ~ R (normalize c x) k) ->
  (~ exists x k, gap x k) <-> into_normal.
Proof.
  intros decide. split.
  - intros no x H k A. destruct (decide x k) as [Y|N]; [exact Y|].
    exfalso. apply no. exists x, k. unfold gap. auto.
  - intros P (x & k & H & A & N). exact (N (P x H k A)).
Qed.

Theorem gap_concrete x k :
  gap x k -> exists y, legal c y /\ erase x = erase y /\ R x k /\ ~ R y k.
Proof.
  intros (L & E & N). exists (normalize c x).
  split; [now apply legal_normalize|]. rewrite erase_normalize. auto.
Qed.

End Independence.

(* Rows denote complete native prefixes. An observation class can hide
   the branch identity. Its operands are a single joint value in K. *)
Section Rows.
Context {F B K D : Type} (c : rules F B).
Local Abbreviation X := (packet F B).
Variable rows : list D.
Variable enabled : D -> X -> bool.
Variable label : D -> X -> K.
Variable equal : K -> K -> bool.
Hypothesis equal_spec : forall a b, equal a b = true <-> a = b.

Definition outcomes (x : X) (k : K) :=
  exists r, In r rows /\ enabled r x = true /\ label r x = k.

Definition found (x : X) k :=
  existsb (fun r => enabled r x && equal (label r x) k) rows.

Lemma found_spec x k : found x k = true <-> outcomes x k.
Proof.
  unfold found, outcomes. rewrite existsb_exists.
  setoid_rewrite Bool.andb_true_iff. now setoid_rewrite equal_spec.
Qed.

Definition counter (x : X) :=
  existsb (fun r => enabled r x &&
    negb (found (normalize c x) (label r x))) rows.

Theorem counter_spec x :
  counter x = true <->
  exists k, outcomes x k /\ ~ outcomes (normalize c x) k.
Proof.
  unfold counter. rewrite existsb_exists. split.
  - intros (r & I & E). apply Bool.andb_true_iff in E as [E N].
    exists (label r x). split.
    + exists r. auto.
    + rewrite <- found_spec. now apply Bool.negb_true_iff in N; rewrite N.
  - intros (k & (r & I & H & <-) & N).
    exists r. split; [exact I|]. apply Bool.andb_true_iff. split; [exact H|].
    rewrite <- found_spec in N. apply Bool.negb_true_iff.
    destruct (found _ _); congruence.
Qed.

(* Both requirements follow from a total, disjoint prefix partition.
   Disjoint rows with identical outcomes are also allowed. *)
Theorem deterministic_check
  (total : forall x, legal c x -> exists r, In r rows /\ enabled r x = true)
  (agree : forall x, legal c x -> forall r s, In r rows -> In s rows ->
       enabled r x = true -> enabled s x = true -> label r x = label s x) :
  independent c outcomes <-> forall x, legal c x -> counter x = false.
Proof.
  assert (present : forall x, legal c x -> exists k, outcomes x k).
  { intros x L. destruct (total x L) as (r & I & H).
    exists (label r x), r. auto. }
  assert (unique : forall x, legal c x -> forall k j,
     outcomes (normalize c x) k -> outcomes (normalize c x) j -> k = j).
  { intros x L k j (r & I & H & <-) (s & J & G & <-).
    now apply agree; auto using legal_normalize. }
  rewrite (one_inclusion outcomes present unique).
  split.
  - intros P x L. destruct (counter x) eqn:E; [|reflexivity].
    apply counter_spec in E as (k & A & N).
    exact (False_ind _ (N (P x L k A))).
  - intros no x L k A. rewrite <- found_spec.
    destruct (found _ _) eqn:E; [reflexivity|].
    exfalso. assert (counter x = true).
    { apply counter_spec. exists k. split; [exact A|].
      rewrite <- found_spec, E. discriminate. }
    now rewrite no in H by assumption.
Qed.

End Rows.
