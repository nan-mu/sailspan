From Stdlib Require Import List.
Import ListNotations.
Set Implicit Arguments.

(* An input includes its length. A class can contain an entire ordered
   tuple. The relation is empty outside the legal domain. *)
Definition classes (X K : Type) := X -> K -> Prop.

Section Coverage.
Context {X K : Type} (len : X -> nat) (keep : X -> X -> Prop).
Variable lengths : list nat.

Definition represents (T : classes X K) (x : X) (k : K) :=
  exists y, In (len y) lengths /\ keep x y /\ T y k.

Definition covers (S T : classes X K) :=
  forall x k, S x k -> represents T x k.

Definition missing (S T : classes X K) (x : X) (k : K) :=
  S x k /\ ~ represents T x k.

Definition residual (S T : classes X K) :=
  exists x k, missing S T x k.

Lemma refutation (S T : classes X K) :
  residual S T -> ~ covers S T.
Proof.
  intros (x & k & H & N) F. apply N. now apply F.
Qed.

(* The reverse direction uses pointwise representative decidability.
   Negating a negative query alone only gives a double negation. *)
Theorem residual_exact (S T : classes X K)
  (decide : forall x k, represents T x k \/ ~ represents T x k) :
  ~ residual S T <-> covers S T.
Proof.
  split.
  - intros N x k H. destruct (decide x k) as [R|R]; auto.
    exfalso. apply N. exists x,k. split; assumption.
  - intros H N. exact (refutation N H).
Qed.

Definition sub (A B : classes X K) := forall x k, A x k -> B x k.

Lemma weaken (A B C D : classes X K) :
  sub C A -> sub B D -> covers A B -> covers C D.
Proof.
  intros ca bd F x k H.
  destruct (F x k (ca x k H)) as (y & I & L & T).
  exists y. auto.
Qed.

Theorem upper_to_lower (R lo hi : classes X K) :
  sub lo R -> sub R hi -> covers hi lo -> covers R R.
Proof. intros LR RH. exact (weaken RH LR). Qed.

Theorem lower_against_upper (R lo hi : classes X K) :
  sub lo R -> sub R hi -> residual lo hi -> ~ covers R R.
Proof.
  intros LR RH Gap F. exact (refutation Gap (weaken LR RH F)).
Qed.

Definition coarsen {J : Type} (project : K -> J) (R : classes X K)
    : classes X J := fun x j => exists k, R x k /\ project k = j.

End Coverage.

Lemma coarser_classes {X K J} len keep lengths (project : K -> J)
    (S T : classes X K) :
  covers len keep lengths S T ->
  covers len keep lengths (coarsen project S) (coarsen project T).
Proof.
  intros H x j (k & A & <-).
  destruct (H x k A) as (y & I & L & R).
  exists y. repeat split; auto. exists k; auto.
Qed.

Lemma more_lengths {X K} len keep l m (S T : classes X K) :
  incl l m -> covers len keep l S T -> covers len keep m S T.
Proof.
  intros extends H x k R. destruct (H x k R) as (y & I & L & T0).
  exists y. repeat split; auto.
Qed.

(* A separate obligation for transferring a comparison. No path
   classification or ISA-level agreement is built into this theorem. *)
Definition transfers {X : Type} (len : X -> nat) keep lengths (diff : X -> Prop) :=
  forall x, diff x -> exists y,
    In (len y) lengths /\ keep x y /\ diff y.

Lemma extend_agreement {X : Type} (len : X -> nat) keep lengths diff :
  transfers len keep lengths diff ->
  (forall y, In (len y) lengths -> ~ diff y) ->
  forall x, ~ diff x.
Proof.
  intros H local x D. destruct (H x D) as (y & I & _ & E).
  exact (local y I E).
Qed.

Lemma transfer_by_class {X K} len keep lengths (R : classes X K)
    (diff : X -> Prop) :
  covers len keep lengths R R ->
  (forall x, diff x -> exists k, R x k /\
     forall y, keep x y -> R y k -> diff y) ->
  transfers len keep lengths diff.
Proof.
  intros F stable x D. destruct (stable x D) as (k & O & valid).
  destruct (F x k O) as (y & I & L & T).
  exists y. auto.
Qed.
