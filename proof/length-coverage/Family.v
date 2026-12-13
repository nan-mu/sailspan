From Stdlib Require Import Arith Lia List.
From Sailspan.Lengths Require Import Coverage Extrema Packing.
Import ListNotations.
Set Implicit Arguments.

Section Programs.
Context {I X K : Type}.
Variable len : X -> nat.
Variable keep : I -> X -> X -> Prop.
Variable R : I -> classes X K.

Definition size_of (p : I*X) := len (snd p).
Definition within (p q : I*X) :=
  fst p = fst q /\ keep (fst p) (snd p) (snd q).
Definition tagged (p : I*X) := R (fst p) (snd p).

(* Different programs can have different classes. A common list of
   lengths does not require the same control flow or target input. *)
Theorem family_iff ls :
  covers size_of within ls tagged tagged <->
  forall i, covers len (keep i) ls (R i) (R i).
Proof.
  split.
  - intros F i x k H.
    destruct (F (i,x) k H) as ([j y] & Y & [E K0] & S).
    cbn [fst] in E. subst j. exists y; auto.
  - intros F [i x] k H.
    destruct (F i x k H) as (y & Y & E & S).
    exists (i,y). split; [exact Y|]. split; [split; auto|exact S].
Qed.

Lemma lift_required i h :
  required len (keep i) (R i) (R i) h ->
  required size_of within tagged tagged h.
Proof.
  intros (x & k & P & (l & L & C & A) & (u & U & D & B) & H).
  exists (i,x),k. split; [exact P|].
  split; [exists (i,l); repeat split; auto|].
  split; [exists (i,u); repeat split; auto|].
  intros n ([j y] & Y & [E F] & S).
  cbn [fst] in E. subst j. apply H. exists y. auto.
Qed.

Theorem family_minimum xs ls :
  (forall h, In h xs -> exists i, required len (keep i) (R i) (R i) h) ->
  well_formed xs -> length (pick 0 xs) = length ls ->
  (forall i, covers len (keep i) ls (R i) (R i)) ->
  forall ns, (forall i, covers len (keep i) ns (R i) (R i)) ->
    length ls <= length ns.
Proof.
  intros J F P C ns N. apply family_iff in C. apply family_iff in N.
  assert (H : forall h, In h xs -> required size_of within tagged tagged h).
  { intros h V. destruct (J _ V) as [i A]. eapply lift_required; eauto. }
  exact (proj2 (minimum_lengths H F P C) ns N).
Qed.

End Programs.
