From Stdlib Require Import List NArith Arith.
From Sailspan Require Import BlockSummary.
Import ListNotations.

Section Candidate.
Context {slot : Type} (same_slot : forall a b : slot, {a=b}+{a<>b}).
Variable bits : slot -> N.

Definition ref_dec (x y : @ref slot) : {x=y}+{x<>y}.
Proof. decide equality; auto using N.eq_dec, Nat.eq_dec. Defined.
Definition operator_dec (x y : operator) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition expression_dec (x y : @expression slot) : {x=y}+{x<>y}.
Proof. decide equality; auto using ref_dec, operator_dec, N.eq_dec. Defined.

(* Validate a candidate DAG and the named projection of its exit state.
   Returning true licenses precisely the requested outputs. An entire state
   needs either total slot coverage or a separately checked frame rule. *)
Definition check_outputs (code : list (@assignment slot)) (candidate : list (@expression slot))
    (outputs : list (slot * @ref slot)) :=
  let '(m,ns) := compile_block same_slot bits code in
  if list_eq_dec expression_dec ns candidate then
    forallb (fun '(q,r) => if ref_dec (m q) r then true else false) outputs
  else false.

Theorem checked_outputs_sound code ns outputs :
  check_outputs code ns outputs = true ->
  forall s, exists vs, eval_nodes s [] ns = Some vs /\
    forall q r, In (q,r) outputs ->
      lookup s vs r = Some (source_block same_slot bits code s q).
Proof.
  unfold check_outputs. pose proof (block_correct same_slot bits code) as H.
  destruct (compile_block same_slot bits code) as [m dag] eqn:Hd.
  destruct (list_eq_dec expression_dec dag ns) as [->|]; [|discriminate].
  intros Hall s. specialize (H s).
  destruct H as [vs [He Hm]]. exists vs. split; [assumption|].
  intros q r Hin. apply forallb_forall with (x:=(q,r)) in Hall; auto.
  simpl in Hall. destruct (ref_dec (m q) r) as [<-|]; [apply Hm|discriminate].
Qed.
End Candidate.

Definition copy_input := [assign 1 move (read 0) (imm 0%N)].
Definition copy_node := [expr move 8%N (entry 0) (literal 0%N)].
Example accepts_copy :
  check_outputs Nat.eq_dec (fun _ => 8%N) copy_input copy_node [(1,temp 0)] = true.
Proof. reflexivity. Qed.
Example rejects_wrong_width :
  check_outputs Nat.eq_dec (fun _ => 16%N) copy_input copy_node [(1,temp 0)] = false.
Proof. reflexivity. Qed.
Example rejects_wrong_binding :
  check_outputs Nat.eq_dec (fun _ => 8%N) copy_input copy_node [(1,entry 1)] = false.
Proof. reflexivity. Qed.

Print Assumptions checked_outputs_sound.
