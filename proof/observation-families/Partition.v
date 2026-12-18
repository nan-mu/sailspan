From Stdlib Require Import List Bool Arith.PeanoNat.
From Families Require Import Families Bytes.
Import ListNotations.
Set Implicit Arguments.

(* Compute one common partition for a finite universe of possible
   operations. Each conditional joins the target's class to its guard's.
   Evaluate once on the union of all candidate paths, including both sides. *)
Definition gate (a : op) :=
  match cmd a with Conditional g _ _ => g | _ => key a end.

Definition covers (f : nat -> nat) (xs : list op) :=
  forall a, In a xs -> f (key a) = f (gate a).

Definition merge (f : nat -> nat) (a : op) (k : nat) :=
  if Nat.eqb (f k) (f (gate a)) then f (key a) else f k.

Fixpoint partition (xs : list op) : nat -> nat :=
  match xs with
  | [] => fun k => k
  | a :: rest => merge (partition rest) a
  end.

Lemma merge_preserves f a j k :
  f j = f k -> merge f a j = merge f a k.
Proof. intros E. unfold merge. now rewrite E. Qed.

Lemma partition_covers xs : covers (partition xs) xs.
Proof.
  induction xs as [|a xs IH]; intros b H; [inversion H|].
  cbn [partition]. destruct H as [<-|H].
  - unfold merge. rewrite Nat.eqb_refl. now destruct (Nat.eqb _ _).
  - apply merge_preserves, IH, H.
Qed.

(* Any safe coarsening must at least make these identifications. *)
Theorem finest xs f :
  covers f xs -> forall j k, partition xs j = partition xs k -> f j = f k.
Proof.
  induction xs as [|a xs IH]; intros H j k E.
  - now change (j = k) in E; subst.
  - assert (Tail : covers f xs) by (intros b Hb; apply H; now right).
    specialize (IH Tail). specialize (H a (or_introl eq_refl)).
    cbn [partition] in E. unfold merge in E.
    destruct (Nat.eqb (partition xs j) (partition xs (gate a))) eqn:J,
             (Nat.eqb (partition xs k) (partition xs (gate a))) eqn:K;
      try apply Nat.eqb_eq in J; try apply Nat.eqb_eq in K.
    + now rewrite (IH _ _ J), (IH _ _ K).
    + now rewrite (IH _ _ J), <- H, (IH _ _ E).
    + now rewrite (IH _ _ K), <- H, (IH _ _ E).
    + now apply IH.
Qed.

Definition family f (a : op) : nat := f (key a).

Theorem covers_iff f xs :
  covers f xs <->
  grouped (fun a c => reads a c || writes a c) (family f) f xs.
Proof.
  unfold covers, grouped, family. split.
  - intros H a Ha c C. specialize (H a Ha). unfold reads, writes in C.
    destruct (Nat.eqb (key a) c) eqn:E.
    + now apply Nat.eqb_eq in E; subst.
    + unfold gate in H. destruct (cmd a); try discriminate.
      rewrite orb_false_r in C. cbn in C. now apply Nat.eqb_eq in C; subst.
  - intros G a Ha. symmetry. apply G; auto. unfold reads, writes, gate.
    destruct (cmd a); rewrite Nat.eqb_refl; now rewrite ?orb_true_r.
Qed.

Theorem classified universe xs e :
  incl xs universe ->
  Forall (local_step (transfer e) (family (partition universe)) (partition universe)) xs.
Proof.
  intros I. apply (local_from_footprints (@byte_footprints e)), covers_iff.
  intros a Ha. apply partition_covers, I, Ha.
Qed.
