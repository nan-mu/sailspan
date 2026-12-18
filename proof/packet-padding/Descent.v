From Stdlib Require Import List Arith.
From Sailspan.Lengths Require Import Coverage Packets.
From Sailspan.Padding Require Import Layout Independence.
Import ListNotations.
Set Implicit Arguments.

Section Descent.
Context {F B K : Type} (c : rules F B).
Local Abbreviation X := (packet F B).
Local Abbreviation V := (logical F B).
Variable R : classes X K.
Hypothesis scoped : forall x k, R x k -> legal c x.
Hypothesis stable : independent c R.

(* One choice of bytes suffices, even for a relation with many outcomes,
   once both inclusions have been established. *)
Definition logical_classes (v : V) (k : K) :=
  allowed c v /\ R (pad c v) k.

Theorem at_packet x k :
  R x k <-> legal c x /\ logical_classes (erase x) k.
Proof.
  split.
  - intro H. pose proof (scoped H) as L.
    split; [exact L|]. split; [now apply erase_allowed|].
    apply (proj1 (proj1 (two_inclusions c R) stable) x L k H).
  - intros [L [_ H]].
    apply (proj2 (proj1 (two_inclusions c R) stable) x L k H).
Qed.

Theorem completion_exists v k :
  logical_classes v k <-> exists x, erase x = v /\ R x k.
Proof.
  split.
  - intros [_ T]. exists (pad c v). split; [apply erase_pad|exact T].
  - intros (x & <- & T). now apply at_packet in T as [_ T].
Qed.

Theorem every_completion v k :
  logical_classes v k <->
  allowed c v /\ forall x, legal c x -> erase x = v -> R x k.
Proof.
  split.
  - intros T. split; [exact (proj1 T)|]. intros x L <-.
    apply at_packet. auto.
  - intros [A P]. split; [auto|]. apply P.
    + now apply pad_legal.
    + apply erase_pad.
Qed.

Theorem representatives d x k :
  represents size compatible d R x k <->
  represents count (shared c) d logical_classes (erase x) k.
Proof.
  split.
  - intros (y & I & C & H). exists (erase y).
    rewrite count_erase, compatibility. apply at_packet in H. tauto.
  - intros (v & I & C & H). apply completion_exists in H as (y & <- & H).
    rewrite count_erase in I. apply compatibility in C.
    exists y. auto.
Qed.

(* Exact for each length, so disconnected supports, their endpoints and
   failure of any proposed set of representatives all descend. *)
Corollary support_at n x k :
  (exists y, size y = n /\ compatible x y /\ R y k) <->
  (exists v, count v = n /\ shared c (erase x) v /\ logical_classes v k).
Proof.
  pose proof (representatives [n] x k) as H.
  unfold represents in H. cbn in H. split.
  - intros (y & E & C & T).
    destruct (proj1 H (ex_intro _ y (conj (or_introl (eq_sym E)) (conj C T))))
      as (v & [Q|Q] & S & U); [exists v; auto|contradiction].
  - intros (v & E & S & T).
    destruct (proj2 H (ex_intro _ v (conj (or_introl (eq_sym E)) (conj S T))))
      as (y & [Q|Q] & C & U); [exists y; auto|contradiction].
Qed.

Theorem cover_iff d :
  covers size compatible d R R <->
  covers count (shared c) d logical_classes logical_classes.
Proof.
  split.
  - intros A v k H. apply completion_exists in H as (x & <- & H).
    apply representatives. now apply A.
  - intros A x k H. apply representatives. apply A.
    now apply at_packet in H as [_ H].
Qed.

Theorem gap_iff d :
  residual size compatible d R R <->
  residual count (shared c) d logical_classes logical_classes.
Proof.
  split.
  - intros (x & k & A & N). exists (erase x), k.
    apply at_packet in A as [_ A]. unfold missing.
    now rewrite <- representatives.
  - intros (v & k & A & N). apply completion_exists in A as (x & <- & A).
    exists x, k. unfold missing. now rewrite representatives.
Qed.

Definition minimum (P : list nat -> Prop) d :=
  P d /\ forall t, P t ->
      length (nodup Nat.eq_dec d) <= length (nodup Nat.eq_dec t).

Corollary minimum_iff d :
  minimum (fun t => covers size compatible t R R) d <->
  minimum (fun t => covers count (shared c) t logical_classes logical_classes) d.
Proof.
  unfold minimum. split; intros [P L]; split.
  - now apply cover_iff.
  - intros t H. apply L. now apply cover_iff.
  - now apply cover_iff.
  - intros t H. apply L. now apply cover_iff.
Qed.

End Descent.
