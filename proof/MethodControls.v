From Stdlib Require Import List NArith ZArith PeanoNat Lia.
From Sailspan Require Import BlockSummary AddChain WeakestPre FirstWrite CompactLoop CutpointProduct.
Import ListNotations.

Definition xadd := @expr nat add 8 (entry 0%nat) (literal 1).
Definition add_again := @expr nat add 8 (temp 0%nat) (literal 2).
Example combined_consumer :
  fold_add [xadd] add_again = expr add 8 (entry 0%nat) (literal 3).
Proof. reflexivity. Qed.
Example shared_temp_after_wrap :
  eval_nodes (fun _ : nat => 255%N) [] [xadd;fold_add [xadd] add_again] =
  Some [0%N;2%N].
Proof. reflexivity. Qed.

Definition inc_byte := @assign nat 0%nat add (read 0%nat) (imm 1).
Definition is_zero := @equal nat (slot 0%nat) (number 0).
Definition checked_increment := [assign_slot inc_byte;require is_zero].
Example substitution_wrap :
  holds (fun _ => 255%N) (wp Nat.eq_dec (fun _ => 8%N) checked_increment is_zero (truth false)) = true.
Proof. reflexivity. Qed.
Example fault_keeps_increment :
  holds (fun _ => 0%N) (wp Nat.eq_dec (fun _ => 8%N) checked_increment
    (truth false) (equal (slot 0%nat) (number 1))) = true.
Proof. reflexivity. Qed.

(* A changes the value on every visit. Its branch at five is the first
   write; the body leaves the value unchanged. *)
Definition A (x : Z) : outcome Z unit := ok ((x+1) mod 256)%Z.
Definition id_block (x : Z) : outcome Z unit := ok x.
Definition more (x : Z) := negb (Z.eqb x 5).
Definition emit (p x : Z) : outcome Z unit := ok (p+x)%Z.
Lemma cycle_local j t :
  back A id_block id_block more (additive 256 2 1 j) t ->
  t = ((additive 256 2 1 j + 1) mod 256)%Z.
Proof. intros (a & c & Ha & Hc & _ & Hb). inversion Ha; subst. inversion Hc; subst. now inversion Hb. Qed.
Example exact_first_write :
  first_after A id_block id_block more (fun x => x) emit 2 2%Z 5%Z 10%Z.
Proof.
  apply (proj2 (compact_first_write_from A id_block id_block more (fun x => x) emit
    (fun x => x) 256 2 1 cycle_local ltac:(lia) 0 2 5%Z 10%Z)).
  split.
  - intros j Hj. destruct j as [|[|j]]; try lia;
      do 2 eexists; repeat split; reflexivity.
  - do 2 eexists; repeat split; reflexivity.
Qed.
Example misses_header_if_A_is_skipped :
  ~ first_after A id_block id_block more (fun x => x) emit 1 2%Z 5%Z 10%Z.
Proof.
  intro H. apply (proj1 (compact_first_write_from A id_block id_block more (fun x => x) emit
    (fun x => x) 256 2 1 cycle_local ltac:(lia) 0 1 5%Z 10%Z)) in H.
  destruct H as [_ (a & c & Ha & Hc & Hg & _)]. inversion Ha; subst. inversion Hc; subst. discriminate.
Qed.

Definition tick (n : nat) (e : edge nat nat) : Prop :=
  e = match n with O => done_ 7%nat | S m => next m end.
Definition aligned (l r : nat) := r = 2*l \/ r = 2*l+1.
Lemma tick_pair : simulation tick tick aligned (fun _ r => r).
Proof.
  constructor.
  - intros [|l] r o Hr He; simpl in He; inversion He; subst.
    destruct Hr as [H|H]; subst r.
    + constructor. reflexivity.
    + econstructor 2; [reflexivity|constructor; reflexivity].
  - intros [|l] r t Hr He; unfold tick in He; inversion He; subst t.
    destruct Hr as [Hr|Hr]; subst r.
    + right; left. exists (2*l+1). split; [replace (2*S l) with (S (2*l+1)) by lia; reflexivity|right; lia].
    + right; right. exists (2*S l). split; [replace (2*S l+1) with (S (2*S l)) by lia; reflexivity|].
      split; [left; reflexivity|lia].
Qed.
Example two_right_ticks_per_left l o :
  reaches tick l o -> reaches tick (2*l+1)%nat o.
Proof. apply (product_inclusion _ _ _ _ tick_pair); right; reflexivity. Qed.
