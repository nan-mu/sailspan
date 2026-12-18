(** Synthetic register-free examples. Use a logical byte index, not a host
    pointer. Tag 0 denotes a store and tag 1 denotes a return. *)
From Stdlib Require Import List Arith.
From Sailspan.reuse Require Import Repeat Origin.
Import ListNotations.
Set Implicit Arguments.

Definition D := Semantics
  (fun k args => if Nat.eqb k 0 then (S (hd 0 args)) mod 256 else 2)
  (fun k args => Nat.eqb k (hd 0 args))
  (fun action args => (action,hd 0 args)).
Definition entry x : @env nat := fun i => if Nat.eqb i 0 then x else 0.
Definition post t := [Define t 0 [0]; Emit 0 [t]; Define (S t) 1 []; Emit 1 [S t]].
Definition saved := post 1.
Definition fresh_copy := post 80.
Definition X := [0].
Definition output x := [(0,(S x) mod 256);(1,2)].

Example copied : check (diagonal X) saved fresh_copy =
    Some [(2,81);(1,80);(0,0)].
Proof. reflexivity. Qed.
Example overflow : fst (run D fresh_copy (entry 255)) = [(0,0);(1,2)].
Proof. reflexivity. Qed.
Example write_then_return x : fst (run D saved (entry x)) = output x.
Proof. reflexivity. Qed.
Example every_prefix x n :
  fst (run D (firstn n saved) (entry x)) = fst (run D (firstn n fresh_copy) (entry x)).
Proof.
  eapply checked_prefix; [exact copied|]. apply paired_diag. red; easy.
Qed.
Example one_occurrence_per_visit :
  fst (run D (saved ++ fresh_copy) (entry 7)) =
    [(0,8);(1,2);(0,8);(1,2)].
Proof. reflexivity. Qed.

Definition passed t := [Define t 0 [0]; Emit 0 [t]; Guard 8 [t]; Emit 1 [0]].
Example repeated_filter x :
  enabled D (passed 3 ++ passed 4 ++ passed 5) (entry x) <->
  enabled D (passed 3) (entry x).
Proof.
  apply (no_new_filter D (X:=X) (p:=passed 3) (qs:=[passed 4;passed 5])).
  repeat constructor; eexists; reflexivity.
Qed.
Example stopped_after_write :
  run D (passed 4) (entry 8) = ([(0,9)],None).
Proof. reflexivity. Qed.
Example rejects_capture :
  check (diagonal X) saved (post 0) = None.
Proof. reflexivity. Qed.
Example replacing_a_free_operand :
  check (diagonal [0;1]) [Guard 0 [0]] [Guard 0 [1]] = None /\
  snd (run D [Guard 0 [0]] (entry 1)) = None /\
  snd (run D [Guard 0 [1]] (entry 1)) = Some (entry 1).
Proof. repeat split; reflexivity. Qed.
Example repeated_guard_can_change_domain :
  enabled D [Guard 1 [0]] (entry 1) /\
  ~ enabled D [Guard 1 [0]; Guard 2 [0]] (entry 1).
Proof.
  split; [eexists; eexists; reflexivity|]. intros [w [u H]]. discriminate.
Qed.
Example changed_state_breaks_reuse :
  check (diagonal X) saved fresh_copy <> None /\
  fst (run D saved (entry 0)) <> fst (run D fresh_copy (entry 1)).
Proof. split; discriminate. Qed.
Example independent_choice_is_not_a_definition :
  (exists x y : nat, In x [0;1] /\ In y [0;1] /\ x <> y) /\
  ~ (exists x : nat, In x [0;1] /\ x <> x).
Proof.
  split.
  - exists 0,1. repeat split; simpl; auto.
  - intros [x [_ N]]. contradiction.
Qed.

Definition written k (e : nat * nat) :=
  if Nat.eqb (fst e) k then Some (snd e) else None.
Definition short := [(0,7)].
Definition long := [(0,7);(0,7)].

Example same_value_different_origin :
  latest written 0 short = Some (0,7) /\ latest written 0 long = Some (1,7).
Proof. split; reflexivity. Qed.
Example keep_both_pasts :
  rebase written 0 short [(1,2)] = Some (0,7) /\
  rebase written 0 long [(1,2)] = Some (1,7).
Proof. split; reflexivity. Qed.
Example shift_new_write :
  rebase written 0 short (output 6) = Some (1,7) /\
  rebase written 0 long (output 6) = Some (2,7).
Proof. split; reflexivity. Qed.

Example read_at_each_cut x past n :
  latest written 0 (past ++ fst (run D (firstn n fresh_copy) (entry x))) =
  rebase written 0 past (fst (run D (firstn n saved) (entry x))).
Proof.
  eapply source_on_each_visit; [eapply check_sound; exact copied|].
  apply paired_diag. red; easy.
Qed.
