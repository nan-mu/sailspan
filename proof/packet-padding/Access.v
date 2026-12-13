From Stdlib Require Import List Arith Lia.
From Sailspan.Lengths Require Import Coverage Packets.
From Sailspan.Padding Require Import Layout Independence Descent.
Import ListNotations.
Set Implicit Arguments.

(* A finite computation with addresses and future choices determined by
   earlier reads. No operation receives the padded buffer. An external
   payload may include the whole environment transition and dependencies.
   External nondeterminism can branch before or after an access. *)
Section Access.
Context {F B E A : Type}.
Local Abbreviation X := (packet F B).
Local Abbreviation V := (logical F B).

Inductive command : Type :=
| Return (value : A)
| Emit (e : E) (rest : command)
| Load (i : nat) (resume : B -> command)
| Store (i : nat) (b : B) (rest : command)
| Choice (a b : command).

Inductive event : Type :=
| Report (e : E)
| Read (i : nat) (b : B)
| Written (i : nat) (b : B).

Inductive stop : Type :=
| Done (value : A)
| ReadFault (i : nat)
| WriteFault (i : nat).

Definition store (x : X) (i : nat) (b : B) : X :=
  Packet (params x) (size x) (fun j => if Nat.eq_dec j i then b else cells x j).

Lemma erase_store x y i b : erase x = erase y ->
  erase (store x i b) = erase (store y i b).
Proof.
  intros H. apply erase_iff in H as [S [P C]].
  apply erase_iff. split; [exact S|].
  split; [exact P|]. intros j J. cbn.
  destruct (Nat.eq_dec j i); [reflexivity|now apply C].
Qed.

(* The word includes the entire successful prefix, including on faults.
   The final visible packet is part of every result. *)
Inductive run : command -> X -> list event -> stop -> V -> Prop :=
| Returned a x : run (Return a) x [] (Done a) (erase x)
| Emitted e p x w s v :
    run p x w s v -> run (Emit e p) x (Report e :: w) s v
| Loaded i k x w s v :
    i < size x -> run (k (cells x i)) x w s v ->
    run (Load i k) x (Read i (cells x i) :: w) s v
| DeniedLoad i k x :
    size x <= i -> run (Load i k) x [] (ReadFault i) (erase x)
| Stored i b p x w s v :
    i < size x -> run p (store x i b) w s v ->
    run (Store i b p) x (Written i b :: w) s v
| DeniedStore i b p x :
    size x <= i -> run (Store i b p) x [] (WriteFault i) (erase x)
| PickLeft p q x w s v :
    run p x w s v -> run (Choice p q) x w s v
| PickRight p q x w s v :
    run q x w s v -> run (Choice p q) x w s v.

Lemma transport p x w s v :
  run p x w s v -> forall y, erase x = erase y -> run p y w s v.
Proof.
  induction 1; intros y Y.
  - rewrite Y. constructor.
  - constructor. now apply IHrun.
  - pose proof Y as Hxy. apply erase_iff in Hxy as [L [_ C]].
    assert (Veq : cells x i = cells y i) by (apply C; lia).
    rewrite Veq. apply Loaded; [lia|]. rewrite <- Veq. now apply IHrun.
  - rewrite Y. apply DeniedLoad. apply erase_iff in Y as [L _]. lia.
  - apply Stored.
    + apply erase_iff in Y as [L _]. lia.
    + apply IHrun. now apply erase_store.
  - rewrite Y. apply DeniedStore. apply erase_iff in Y as [L _]. lia.
  - apply PickLeft. now apply IHrun.
  - apply PickRight. now apply IHrun.
Qed.

Theorem runs_iff x y (H : erase x = erase y) p w s v :
  run p x w s v <-> run p y w s v.
Proof.
  split; intro R; eapply transport; [exact R|exact H|exact R|symmetry; exact H].
Qed.

Lemma some_run p x : exists w s v, run p x w s v.
Proof.
  revert x. induction p as [a | e p IH | i k IH | i b p IH | p IH q IHq]; intro x.
  - exists [], (Done a), (erase x). constructor.
  - destruct (IH x) as (w & s & v & H).
    exists (Report e :: w),s,v. now constructor.
  - destruct (Nat.lt_ge_cases i (size x)) as [L|L].
    + destruct (IH (cells x i) x) as (w & s & v & H).
      exists (Read i (cells x i) :: w),s,v. now constructor.
    + exists [],(ReadFault i),(erase x). now constructor.
  - destruct (Nat.lt_ge_cases i (size x)) as [L|L].
    + destruct (IH (store x i b)) as (w & s & v & H).
      exists (Written i b :: w),s,v. now constructor.
    + exists [],(WriteFault i),(erase x). now constructor.
  - destruct (IH x) as (w & s & v & H). exists w,s,v. now apply PickLeft.
Qed.

Context {K : Type} (c : rules F B).
Variable start : F -> nat -> command.
Variable classify : list event -> stop -> V -> K.

Definition selected (x : X) (k : K) :=
  legal c x /\ exists w s v,
    run (start (params x) (size x)) x w s v /\ classify w s v = k.

Theorem selected_total x : legal c x -> exists k, selected x k.
Proof.
  intro L. destruct (some_run (start (params x) (size x)) x) as (w & s & v & H).
  exists (classify w s v). split; [exact L|]. exists w,s,v. auto.
Qed.

Theorem checked_access : independent c selected.
Proof.
  intros x y _ Ly Y k [_ (w & s & v & H & C)].
  split; [exact Ly|]. exists w,s,v. split; [|exact C].
  pose proof Y as T. apply erase_iff in T as [S [P _]].
  rewrite <- P, <- S. eapply transport; [exact H|exact Y].
Qed.

Theorem checked_coverage d :
  covers size compatible d selected selected <->
  covers count (shared c) d (logical_classes c selected) (logical_classes c selected).
Proof.
  apply cover_iff; [intros x k H; exact (proj1 H)|exact checked_access].
Qed.

End Access.
