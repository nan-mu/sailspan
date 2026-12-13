From Stdlib Require Import Arith List Lia.
From Sailspan.Lengths Require Import Coverage.
Import ListNotations.
Set Implicit Arguments.

(* A fixed-capacity array is represented by its first capacity cells.
   No functional extensionality is needed. F includes every non-packet
   parameter, including the input environment. *)
Record packet (F B : Type) := Packet {
  params : F;
  size : nat;
  cells : nat -> B
}.
Arguments size {F B} _.
Arguments Packet {F B} _ _ _.

Section Packets.
Context {F B : Type}.
Local Abbreviation X := (packet F B).

Definition compatible (x y : X) :=
  params x = params y /\
  forall i, i < Nat.min (size x) (size y) -> cells x i = cells y i.

Lemma compatible_self (x : X) : compatible x x.
Proof. split; auto. Qed.

Lemma compatible_sym (x y : X) : compatible x y -> compatible y x.
Proof.
  intros [H G]. split; [symmetry; assumption|].
  intros i L. symmetry. apply G. lia.
Qed.

Definition same_buffer (x y : X) :=
  params x = params y /\ forall i, cells x i = cells y i.

Lemma buffer_sufficient {K : Type} lengths (R : classes X K) :
  covers size same_buffer lengths R R -> covers size compatible lengths R R.
Proof.
  intros H x k S. destruct (H x k S) as (y & I & [P A] & Y).
  exists y. repeat split; auto.
Qed.

Variable cap : nat.

Definition same_array (x y : X) :=
  params x = params y /\ size x = size y /\
  forall i, i < cap -> cells x i = cells y i.

Definition fill := list (nat * B).
Fixpoint read (xs : fill) (old : nat -> B) (i : nat) : B :=
  match xs with
  | [] => old i
  | (j,b)::tail => if Nat.eq_dec i j then b else read tail old i
  end.

Definition apply_fill (x : X) n xs :=
  Packet (params x) n (read xs (cells x)).

Definition outside (x : X) n (xs : fill) :=
  forall i b, In (i,b) xs -> Nat.min (size x) n <= i.

Lemma untouched xs old i :
  (forall b, ~ In (i,b) xs) -> read xs old i = old i.
Proof.
  induction xs as [|[j a] xs IH]; simpl; [auto|].
  intros H. destruct (Nat.eq_dec i j) as [->|D].
  - exfalso. apply (H a). now left.
  - apply IH. firstorder.
Qed.

Theorem fill_preserves x n xs :
  outside x n xs -> compatible x (apply_fill x n xs).
Proof.
  intros H. split; [reflexivity|]. cbn.
  intros i I. symmetry. apply untouched. intros b J.
  specialize (H i b J). lia.
Qed.

Definition patches (x y : X) : fill :=
  let common := Nat.min (size x) (size y) in
  map (fun i => (i, cells y i)) (seq common (cap - common)).

Lemma patches_spec (x y : X) i b :
  In (i,b) (patches x y) <->
  Nat.min (size x) (size y) <= i < cap /\ b = cells y i.
Proof.
  unfold patches. rewrite in_map_iff. split.
  - intros (j & E & I). inversion E; subst. apply in_seq in I. split; auto. lia.
  - intros [[L U] ->]. exists i. split; [auto|]. apply in_seq. lia.
Qed.

Lemma reads_mapped indices old target i :
  In i indices ->
  read (map (fun j => (j,target j)) indices) old i = target i.
Proof.
  induction indices as [|j tail IH]; simpl; [contradiction|].
  destruct (Nat.eq_dec i j) as [->|D]; [auto|].
  intros [E|I]; [congruence|auto].
Qed.

Theorem patches_complete (x y : X) :
  compatible x y ->
  outside x (size y) (patches x y) /\
  same_array (apply_fill x (size y) (patches x y)) y.
Proof.
  intros [P C]. split.
  - intros i b I. apply patches_spec in I. lia.
  - split; [exact P|]. split; [reflexivity|].
    intros i I. cbn. destruct (Nat.lt_ge_cases i (Nat.min (size x) (size y))).
    + rewrite untouched; [apply C; lia|].
      intros b J. apply patches_spec in J. lia.
    + unfold patches. apply reads_mapped. apply in_seq. lia.
Qed.

(* Pins constrain even unused cells. Such pins, layout and ownership
   conditions are included in the target relation. *)
Theorem finite_fills_exact {K : Type} (T : classes X K)
    (stable : forall a b k, same_array a b -> T b k -> T a k)
    lengths x k :
  represents size compatible lengths T x k <->
  exists n xs, In n lengths /\ outside x n xs /\ T (apply_fill x n xs) k.
Proof.
  split.
  - intros (y & I & H & A).
    destruct (patches_complete H) as [U V].
    exists (size y),(patches x y). repeat split; auto.
    exact (stable _ _ _ V A).
  - intros (n & xs & I & U & T0).
    exists (apply_fill x n xs). split; [exact I|].
    split; [now apply fill_preserves|exact T0].
Qed.

End Packets.
