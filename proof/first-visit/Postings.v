(** A shared kind index and a second index with two disjoint lookups.
    None as a label means unrestricted. None in a forest cell means absent. *)
From Stdlib Require Import List PArith PeanoNat.
From TreeRefinement Require Import Model Index.
Import ListNotations.
Set Implicit Arguments.

Definition label_code (x : option positive) :=
  match x with None => xH | Some k => xO k end.

Definition compatible (x y : option positive) : Prop :=
  match x, y with Some k, Some l => k = l | _,_ => True end.

Lemma symmetric x y : compatible x y <-> compatible y x.
Proof. destruct x, y; simpl; intuition congruence. Qed.

Section Posting.
Context {B : Type}.
Variable key : B -> option positive.

Definition posting (bs : list B) label :=
  let m := build (fun b => label_code (key b)) bs in
  match label with
  | None => bs
  | Some k => bucket m (xO k) ++ bucket m xH
  end.

Lemma posting_iff bs label b :
  In b (posting bs label) <-> In b bs /\ compatible label (key b).
Proof.
  unfold posting. destruct label as [k|]; [|simpl; tauto].
  rewrite in_app_iff, !lookup_build, !filter_In, !Pos.eqb_eq.
  destruct (key b); simpl; intuition congruence.
Qed.

Lemma posting_once bs label : NoDup bs -> NoDup (posting bs label).
Proof.
  intro D. unfold posting. destruct label as [k|]; [|exact D].
  rewrite !lookup_build.
  apply NoDup_app; [now apply NoDup_filter|now apply NoDup_filter|].
  intros b A E. apply filter_In in A as [_ A]. apply filter_In in E as [_ E].
  apply Pos.eqb_eq in A, E. congruence.
Qed.
End Posting.

Section Pairs.
Context {A B : Type}.
Variables (xs : enumeration A) (ys : enumeration B).
Variables (ka : A -> positive) (kb : B -> positive).
Variables (la : A -> option positive) (lb : B -> option positive).

Definition kind_group a := bucket (build kb (items ys)) (ka a).
Definition peers a := posting lb (kind_group a) (la a).
Definition listed := flat_map (fun a => map (pair a) (peers a)) (items xs).

Lemma peers_iff a b :
  In b (peers a) <-> ka a = kb b /\ compatible (la a) (lb b).
Proof.
  unfold peers, kind_group. rewrite posting_iff, lookup_build, filter_In, Pos.eqb_eq.
  split; [tauto|]. intros [K C]. auto using complete.
Qed.

Lemma listed_iff a b :
  In (a,b) listed <-> ka a = kb b /\ compatible (la a) (lb b).
Proof.
  unfold listed. rewrite in_flat_map. split.
  - intros [x [_ I]]. apply in_map_iff in I as [y [E H]].
    inversion E; subst. now apply peers_iff.
  - intro H. exists a. split; [apply complete|]. apply in_map. now apply peers_iff.
Qed.

Theorem listed_once : NoDup listed.
Proof.
  unfold listed. induction (distinct xs) as [|x l N _ IH]; [constructor|].
  cbn [flat_map]. apply NoDup_app; [|assumption|].
  - apply NoDup_map_NoDup_ForallPairs.
    + intros a b _ _ E. now inversion E.
    + unfold peers, kind_group. apply posting_once.
      rewrite lookup_build. apply NoDup_filter, distinct.
  - intros p H I. apply in_map_iff in H as [b [<- _]].
    apply in_flat_map in I as [a [Ia P]].
    apply in_map_iff in P as [c [E _]]. inversion E; subst. contradiction.
Qed.

Lemma same_kind_subset : incl listed (candidates xs ys ka kb).
Proof.
  intros [a b] I. apply candidate_iff. apply listed_iff in I. exact (proj1 I).
Qed.

Theorem reduction a b :
  ka a = kb b -> ~compatible (la a) (lb b) ->
  length listed < length (candidates xs ys ka kb).
Proof.
  intros S N. apply Nat.lt_nge. intro W.
  assert (H : incl (candidates xs ys ka kb) listed).
  { apply NoDup_length_incl; [apply listed_once|exact W|apply same_kind_subset]. }
  apply N. apply (proj1 (listed_iff a b)).
  apply H, candidate_iff. assumption.
Qed.
End Pairs.
