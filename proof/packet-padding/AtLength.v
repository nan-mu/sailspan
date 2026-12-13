From Stdlib Require Import List Arith Lia.
From Sailspan.Lengths Require Import Coverage Packets.
From Sailspan.Padding Require Import Layout Independence Descent Access.
Set Implicit Arguments.

(* A range computation and a fixed-capacity computation can be related
   only when the program has no other way to observe the capacity. *)
Section AtLength.
Context {F B E A K : Type}.
Local Abbreviation V := (logical F B).
Variable start : F -> nat -> @command B E A.
Variable classify : list (@event B E) -> @stop A -> V -> K.

Definition view (c : rules F B) :=
  logical_classes c (selected c start classify).

Theorem change_layout (c d : rules F B) v :
  allowed c v -> allowed d v ->
  forall k, view c v k -> view d v k.
Proof.
  intros _ H k [_ [_ (w & s & t & R & O)]].
  split; [exact H|]. split; [now apply pad_legal|].
  exists w,s,t. split; [|exact O].
  change (run (start (fst v) (count v)) (pad d v) w s t).
  eapply transport; [exact R|now rewrite !erase_pad].
Qed.

Variable c : rules F B.

Definition restrict n :=
  Rules n (fun i => if i <? n then pin c i else None) (default_byte c)
    (fun v => count v = n /\ permitted c v).

Theorem same_inputs n v (L : n <= capacity c) :
  allowed (restrict n) v <-> count v = n /\ allowed c v.
Proof.
  unfold allowed, restrict. cbn [capacity pin default_byte permitted]. split.
  - intros (_ & [S P] & H). split; [exact S|].
    split; [lia|]. split; [exact P|].
    intros i b I E0. apply H; [exact I|].
    rewrite (proj2 (Nat.ltb_lt i n)) by lia. exact E0.
  - intros [S [_ [P H]]]. split; [lia|]. split; [auto|].
    intros i b I E0. rewrite (proj2 (Nat.ltb_lt i n)) in E0 by lia.
    now apply H.
Qed.

Theorem slice n (L : n <= capacity c) v k :
  view (restrict n) v k <-> count v = n /\ view c v k.
Proof.
  split.
  - intro H. pose proof (proj1 H) as T.
    apply (proj1 (same_inputs v L)) in T as [S P].
    split; [exact S|]. eapply change_layout; [exact (proj1 H)|exact P|exact H].
  - intros [S H]. pose proof (proj2 (same_inputs v L) (conj S (proj1 H))) as T.
    eapply change_layout; [exact (proj1 H)|exact T|exact H].
Qed.

Theorem all_lengths v k :
  view c v k <-> exists n, n <= capacity c /\ view (restrict n) v k.
Proof.
  split.
  - intro H. pose proof (proj1 (proj1 H)) as L. exists (count v).
    split; [exact L|]. now apply (proj2 (slice L v k)).
  - intros (n & L & H). apply (proj1 (slice L v k)) in H. tauto.
Qed.

End AtLength.
