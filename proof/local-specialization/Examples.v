From Stdlib Require Import List Bool ZArith PeanoNat.
From Sailspan.Local Require Import Expressions Machine LocalCompiler
  Prefixes Hybrid GuardPartition Support.
Import ListNotations.
Set Implicit Arguments.

(* Giving the same fresh choice to two directions invents a partition. *)
Definition bipolar : list (bool -> bool) := [fun b => b; negb].

Example correlated_pass b : bad (map (fun g => g b) bipolar) = false.
Proof. now destruct b. Qed.

Example independent_hole : votes bipolar [false; true] = [false; false].
Proof. reflexivity. Qed.

Example independent_overlap : votes bipolar [true; false] = [true; true].
Proof. reflexivity. Qed.

Example correlated_not_independent : ~ independent bipolar.
Proof. intro H. specialize (H [false;true] eq_refl). discriminate. Qed.

Example stale_operand_passes_when_aliased (u v : bool) :
  let same := Bool.eqb u v in bad [same; negb same] = false.
Proof. destruct u, v; reflexivity. Qed.

Example wrong_slot_can_overlap :
  bad [Bool.eqb false false; negb (Bool.eqb false true)] = true.
Proof. reflexivity. Qed.

Example wrong_slot_can_miss :
  bad [Bool.eqb false true; negb (Bool.eqb false false)] = true.
Proof. reflexivity. Qed.

Module Word.
  Local Abbreviation C := (command nat Z Z (transfer_to nat Z nat)).
  Local Abbreviation D := (direction nat Z Z (transfer_to nat Z nat)).
  Local Abbreviation O := (outcome nat Z Z (transfer_to nat Z nat)).
  Local Abbreviation S0 := (nat -> Z).
  Local Abbreviation Log := (list (nat * O) * S0 * ending nat Z nat)%type.
  Local Abbreviation T := (term nat Z).

  Definition wrap (x : Z) := (x mod 4294967296)%Z.
  Definition add32 (x y : T Z) : T Z :=
    Apply (Apply (Literal (fun a b => wrap (a + b))) x) y.
  Definition jump (pc : nat) : C := Finish (Literal (Next pc)).
  Definition zero : S0 := fun _ => 0%Z.
  Definition begin (x : Z) : S0 := write Nat.eq_dec zero 1 x.
  Definition free : nat -> option Z := fun _ => None.
  Definition pin (k : nat) (v : Z) := write Nat.eq_dec free k (Some v).

  (* a0 and a1 are 0 and 1. The loop bound is stored in location 2.
     The lexical sites are local program points, independent of a layout. *)
  Definition code (pc : nat) : option C :=
    match pc with
    | 0 => Some (Assign 2 (Literal 3%Z) (jump 1))
    | 1 => Some (Assign 0 (Literal 0%Z) (jump 2))
    | 2 => Some (Assign 0 (add32 (Read 0) (Literal 1%Z)) (jump 3))
    | 3 => Some (Decide (Apply (Apply (Literal Z.ltb) (Read 0)) (Read 2))
                    (jump 2) (jump 4))
    | 4 => Some (Assign 0 (add32 (Read 0) (Read 1)) (jump 5))
    | 5 => Some (Observe (Read 0) (Finish (Apply (Literal (@Return nat Z nat)) (Read 0))))
    | _ => None
    end.

  Definition plan (pc : nat) : option (nat -> option Z) :=
    match pc with
    | 2 => Some (pin 0 0%Z)
    | 5 => None
    | _ => Some free
    end.

  Definition run n x :=
    histories code (hybrid Nat.eq_dec Z.eq_dec plan) n 0 (begin x).

  Definition status (r : Log) := snd r.
  Definition outputs (r : Log) := flat_map (fun pair => events (snd pair)) (fst (fst r)).
  Definition visits (r : Log) := map fst (fst (fst r)).

  Example ordered_visits x :
    map visits (run 10 x) = [[0;1;2;3;2;3;2;3;4;5]].
  Proof. reflexivity. Qed.

  Example boundary_visits :
    map (fun r => map (fun m => after (snd m) 0) (fst (fst r)))
      (run 10 0%Z) = [[0;0;1;1;2;2;3;3;3;3]]%Z.
  Proof. reflexivity. Qed.

  Example result_for_every_parameter x :
    map status (run 10 x) = [Success (wrap (3 + x))].
  Proof. reflexivity. Qed.

  Example joint_word x :
    map outputs (run 10 x) = [[wrap (3 + x)]].
  Proof. reflexivity. Qed.

  Example wraparound : map status (run 10 4294967295%Z) = [Success 2%Z].
  Proof. reflexivity. Qed.

  Example cutoff_before_return x : map status (run 9 x) = [Cutoff 5].
  Proof. reflexivity. Qed.

  (* Skipping the read precondition reuses a0 = 0 at every visit. *)
  Definition blind (pc : nat) (c : C) (s : S0) :=
    match plan pc with
    | None => [execute Nat.eq_dec c s]
    | Some p => interpret Nat.eq_dec s s (prepare Nat.eq_dec c p)
    end.

  Example stale_visit x :
    map status (histories code blind 10 0 (begin x)) = [Cutoff 2].
  Proof. reflexivity. Qed.

  (* Coverage alone cannot validate the updates or the termination value. *)
  Definition broken : list D := [Arm (Literal true) [] [] (Literal (Return 0%Z))].

  Example broken_partition : bad (map (enabled zero) broken) = false.
  Proof. reflexivity. Qed.

  Example broken_behavior :
    map (fun o : O => destination o) (interpret Nat.eq_dec zero zero broken) <>
    [destination (execute Nat.eq_dec (jump 4) zero)].
  Proof. discriminate. Qed.

  (* Two writes use the same source. The compiled second expression
     already incorporates the first update. *)
  Definition twice : C :=
    let e := add32 (Read 0) (Literal 1%Z) in
    Assign 0 e (Assign 0 e (jump 1)).

  Fixpoint drift (ws : list (nat * T Z)) (s : S0) : S0 :=
    match ws with
    | [] => s
    | (k,e) :: tail => drift tail (write Nat.eq_dec s k (eval s e))
    end.

  Example original_operands :
    map (fun d => commit Nat.eq_dec zero zero (changes d) 0)
        (prepare Nat.eq_dec twice free) = [2%Z].
  Proof. reflexivity. Qed.

  Example repeated_substitution :
    map (fun d => drift (changes d) zero 0) (prepare Nat.eq_dec twice free) = [3%Z].
  Proof. reflexivity. Qed.

  Definition clobber : C :=
    Assign 0 (Literal 7%Z) (Observe (Read 0) (jump 2)).

  Example overwritten_is_free :
    accepts Z.eq_dec (pin 0 15%Z) zero (reads Nat.eq_dec clobber) = true /\
    map (fun o : O => events o) (interpret Nat.eq_dec zero zero (prepare Nat.eq_dec clobber (pin 0 15%Z)))
      = [[7%Z]].
  Proof. split; reflexivity. Qed.

  Definition request : C :=
    Observe (Read 1)
      (Assign 1 (Literal 9%Z)
        (Decide (Apply (Apply (Literal Z.eqb) (Read 0)) (Literal 0%Z))
           (Finish (Literal (Fault 4))) (jump 3))).

  Example request_before_fault :
    occurrence Nat.eq_dec request 0 (begin 41%Z) = Some (begin 41%Z, 41%Z) /\
    destination (execute Nat.eq_dec request (begin 41%Z)) = Fault 4 /\
    after (execute Nat.eq_dec request (begin 41%Z)) 1 = 9%Z.
  Proof. repeat split. Qed.

  Example later_guard_not_needed :
    accepts Z.eq_dec (pin 0 1%Z) zero (reads Nat.eq_dec (cut request 0)) = true /\
    accepts Z.eq_dec (pin 0 1%Z) zero (reads Nat.eq_dec request) = false.
  Proof. split; reflexivity. Qed.

  Example missing_event :
    map (answer 1)
        (interpret Nat.eq_dec zero zero (prepare Nat.eq_dec (cut request 1) free))
    = [None].
  Proof. reflexivity. Qed.

  Definition equal_store : C := Assign 0 (Literal 0%Z) (jump 1).

  Example unchanged_does_not_imply_unwritten :
    after (execute Nat.eq_dec equal_store zero) 0 = zero 0 /\
    locations zero (prepare Nat.eq_dec equal_store free) = [[0]] /\
    locations zero (prepare Nat.eq_dec (jump 1) free) = [[]].
  Proof. repeat split. Qed.

  Example two_versions :
    locations zero (prepare Nat.eq_dec twice free) = [[0;0]].
  Proof. reflexivity. Qed.

  Example same_segment_different_continuation :
    observations Nat.eq_dec clobber (begin 8%Z) =
    observations Nat.eq_dec clobber (begin 9%Z) /\
    occurrence Nat.eq_dec request 0 (after (execute Nat.eq_dec clobber (begin 8%Z))) <>
    occurrence Nat.eq_dec request 0 (after (execute Nat.eq_dec clobber (begin 9%Z))).
  Proof. split; [reflexivity|discriminate]. Qed.

  Definition spin (_ : nat) : option C := Some (jump 0).
  Definition never (_ : nat) := Some free.

  Example every_depth_unresolved :
    unbounded spin (hybrid Nat.eq_dec Z.eq_dec never) 0 zero.
  Proof.
    apply unbounded_exact. intro fuel. induction fuel as [|n [l [t [q H]]]].
    - exists [],zero,0. now left.
    - exists ((0,execute Nat.eq_dec (jump 0) zero)::l),t,q.
      cbn [histories live spin flat_map].
      apply in_or_app. left. apply in_map_iff. exists (l,t,Cutoff q).
      split; [reflexivity|exact H].
  Qed.

  Example eventual_success_despite_cutoff :
    map status (run 9 7%Z) = [Cutoff 5] /\
    map status (run 10 7%Z) = [Success 10%Z].
  Proof. split; reflexivity. Qed.

  Example unmapped_has_no_success :
    map status (histories code (hybrid Nat.eq_dec Z.eq_dec plan) 1 11 zero) =
      [Unresolved 11].
  Proof. reflexivity. Qed.
End Word.
