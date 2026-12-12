From Stdlib Require Import NArith Arith List Bool.
From Sailspan Require Import BlockSummary Dependencies FirstWrite.
Import ListNotations.

(* Slot 1 saves the intermediate result. After the second addition the
   two slots differ, including when the first addition wraps. *)
Definition inc (q : nat) := assign q add (read q) (imm 1%N).
Definition save := assign 1 move (read 0) (imm 0%N).
Definition byte_width (_ : nat) := 8%N.
Definition increments := [inc 0; save; inc 0].
Example wrapped_intermediate :
  let s := source_block Nat.eq_dec byte_width increments (fun _ => 255%N) in
  (s 0,s 1) = (1%N,0%N).
Proof. reflexivity. Qed.
Example bad_forward_reference :
  @eval_nodes nat (fun _ => 0%N) []
    [expr add 8%N (temp 0) (literal 1%N)] = None.
Proof. reflexivity. Qed.

(* t (slot 0) is incremented before y (slot 1) is set to 2t.
   The guard counter (slot 2) alone cannot justify a constant write of y. *)
Definition indirect := [inc 0; assign 1 add (read 0) (read 0); inc 2].
Example live_argument :
  match close Nat.eq_dec (dependencies Nat.eq_dec indirect) 1 [1;2] with
  | Some ls => if in_dec Nat.eq_dec 0 ls then true else false
  | None => false end = true.
Proof. reflexivity. Qed.
Example budget_preserves_obligation :
  close Nat.eq_dec (dependencies Nat.eq_dec indirect) 0 [1;2] = None.
Proof. reflexivity. Qed.
Example guard_only_misses_write :
  let a := fun _ : nat => 0%N in
  let b := put Nat.eq_dec a 0 1%N in
  a 2 = b 2 /\ source_block Nat.eq_dec byte_width indirect a 1 <>
                source_block Nat.eq_dec byte_width indirect b 1.
Proof. split; [reflexivity|discriminate]. Qed.

(* The first coordinate counts remaining backedges. A changes the observed
   quantity on every visit, and the write also changes the successor. *)
Definition frame := (nat * nat)%type.
Definition enter (s : frame) : outcome frame unit := ok (fst s,S (snd s)).
Definition unchanged (s : frame) : outcome frame unit := ok s.
Definition more (s : frame) := negb (Nat.eqb (fst s) 0).
Definition body (s : frame) : outcome frame unit := ok (Nat.pred (fst s),snd s).
Definition store_write (p : nat) (s : frame) : outcome frame unit := ok (fst s,10+p).
Definition run := execute enter unchanged body more snd store_write.
Example zero_backedges : run 1 (0,4) = Some (0,delivered 5 (0,15)).
Proof. reflexivity. Qed.
Example two_backedges : run 3 (2,4) = Some (2,delivered 7 (0,17)).
Proof. reflexivity. Qed.
Example insufficient_fuel : run 2 (2,4) = None.
Proof. reflexivity. Qed.
Example constant_unreachable fuel :
  execute unchanged unchanged unchanged (fun _ => true) (fun _ => 7)
    store_write fuel (0,0) = None.
Proof. induction fuel; simpl; auto. now rewrite IHfuel. Qed.
