From Stdlib Require Import NArith List PeanoNat.
From SailStdpp Require Import Base.
Require Import ebpf_xdp_types ebpf_xdp.
From Sailspan Require Import BlockSummary AddChain WeakestPre.
From Sailspan.production Require Import Ebpf.
Import ListNotations.

(* Folding the second ADD keeps the first result available to other outputs.
   The expected values here come from the generated ISA operation. *)
Theorem generated_add_chain (a b c : mword 64) :
  let first := @expr nat add 64 (entry 0%nat) (literal (mword_to_N b)) in
  let next := @expr nat add 64 (temp 0%nat) (literal (mword_to_N c)) in
  eval_nodes (fun _ => mword_to_N a) [] [first;fold_add [first] next] =
  Some [mword_to_N (alu64_add a b);mword_to_N (alu64_add (alu64_add a b) c)].
Proof. rewrite upstream_add64_composed,upstream_add64. reflexivity. Qed.

Theorem generated_add_preimage (a b : mword 64) guard post fail :
  let input := fun _ : nat => mword_to_N a in
  let output := put Nat.eq_dec input 0%nat (mword_to_N (alu64_add a b)) in
  let instruction := assign 0%nat add (read 0%nat) (imm (mword_to_N b)) in
  holds input (wp Nat.eq_dec (fun _ => 64%N) [assign_slot instruction;require guard] post fail) =
  (if holds output guard then holds output post else holds output fail).
Proof.
  intros input output instruction. rewrite wp_exact.
  unfold output. rewrite upstream_add64. cbn [run].
  set (next := put Nat.eq_dec input 0%nat (calc add 64 (mword_to_N a) (mword_to_N b))).
  change (source_step Nat.eq_dec (fun _ => 64%N) instruction input) with next.
  destruct (holds next guard); reflexivity.
Qed.
Print Assumptions generated_add_chain.
Print Assumptions generated_add_preimage.
