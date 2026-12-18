(** Both slots store key 37. The two validity bits are independent.
    An absent slot is allowed to keep a stale copy of a live key. *)
From Stdlib Require Import List Bool ZArith Lia.
From Sailspan.membership Require Import Bits Table.
From Sailspan.Queries Require Import Domain Visit Candidate Finite.
Import ListNotations.
Open Scope nat_scope.

Definition flags := (bool * bool)%type.
Definition slots (a : flags) :=
  [Cell 0 (fst a) 37 0; Cell 1 (snd a) 37 0].
Definition both (a : flags) := fst a && snd a.
Definition stale (a : flags) := fst a && negb (snd a).
Definition all_flags : list flags :=
  [(true,true); (true,false); (false,true); (false,false)].
Definition always (_ : flags) := true.
Definition word_for (condition : flags -> bool) (a : flags) :=
  [7; if condition a then 2 else 1].
Definition plain (_ : flags) := [7;1].
Definition at_rank (w : flags -> list nat) k a :=
  match nth_error (w a) k with None => [] | Some n => [n] end.
Definition same (_ : nat) (_ : flags) (x y : nat) := Some (Nat.eqb x y).
Definition missing (_ : nat) (_ : flags) (_ _ : nat) : option bool := None.
Definition search condition :=
  enumerate (fun a => a) slots always always
    (at_rank (word_for condition)) (at_rank plain) same all_flags.

Lemma all_layout : allocated (fun a => a) slots.
Proof.
  intro a. unfold layout, slots, valid, word, slot. cbn.
  split.
  - apply Forall_forall. intros c [<-|[<-|[]]]; cbn; lia.
  - constructor; [cbn; intuition congruence|]. constructor; [cbn; tauto|constructor].
Qed.

Lemma all_cover : covers all_flags.
Proof. intros [[] []]; cbn; tauto. Qed.

Lemma examples_checked condition :
  reliable (meaning (fun a => a) slots (fun a => always a = true)
            (fun a => always a = true)
            (at_rank (word_for condition)) (at_rank plain) same)
           (search condition).
Proof. apply enumerated_queries; [exact all_layout|exact all_cover]. Qed.

Lemma visit_semantics w k a :
  describes (at_rank w k a) (nth_error (w a) k).
Proof.
  intros y. unfold at_rank. destruct (nth_error _ _); simpl; intuition congruence.
Qed.

Lemma established condition :
  obligations (fun a => a) slots (fun a => always a = true)
    (fun a => always a = true) (word_for condition) plain
    (at_rank (word_for condition)) (at_rank plain) same 2.
Proof.
  constructor.
  - intros x _. now exists x.
  - intros x _. split; reflexivity.
  - intros. apply visit_semantics.
  - intros. apply visit_semantics.
  - intros k a _ _ x y _ _. unfold same.
    destruct (Nat.eqb_spec x y); assumption.
Qed.

Example violating_models_are_not_witnesses :
  search both (Wide 1) = Witness (true,true) /\
  search both (Full 1) = Excluded /\
  compare 2 (search both) true = Excluded.
Proof. vm_compute. auto. Qed.

Example legal_witness_survives :
  compare 2 (search stale) true = Witness (1,(true,false)) /\
  compare 2 (search stale) false = Witness (1,(true,false)).
Proof. vm_compute. auto. Qed.

Example equal_in_the_presence_of_stale_keys :
  all_equal slots (fun a => always a = true) (word_for both) plain.
Proof.
  apply (proj2 (compare_clear _ _ _ _ _ _ _ _ _ _ (established both)
    _ true (examples_checked both) (proj2 (proj2 violating_models_are_not_witnesses)))).
Qed.

Example first_discrepancy :
  intended slots (fun a => always a = true) (true,false) /\
  word_for stale (true,false) <> plain (true,false) /\
  forall a, intended slots (fun x => always x = true) a ->
    nth_error (word_for stale a) 0 = nth_error (plain a) 0.
Proof.
  pose proof (compare_witness _ _ _ _ _ _ _ _ _ _ (established stale)
    _ true (examples_checked stale) _ _ (proj1 legal_witness_survives))
    as [V [M [F _]]].
  split; [assumption|]. split; [intro E; apply M; now rewrite E|].
  intros a H. exact (F 0 a (Nat.lt_0_succ _) H).
Qed.

Example duplicate_only_is_empty :
  let ask := enumerate (fun a => a) slots always both
             (at_rank plain) (at_rank plain) same all_flags in
  compare 2 ask true = Inconclusive.
Proof. vm_compute. reflexivity. Qed.

Example unsupported_payload_is_not_equality :
  let ask := enumerate (fun a => a) slots always always
             (at_rank plain) (at_rank plain) missing all_flags in
  compare 2 ask true = Inconclusive.
Proof. vm_compute. reflexivity. Qed.

Example one_absent_visit_is_a_discrepancy :
  let ask := enumerate (fun a => a) slots always always
             (at_rank plain) (at_rank (fun _ => [7])) same all_flags in
  compare 2 ask true = Witness (1,(true,false)).
Proof. vm_compute. reflexivity. Qed.

Example a_different_guard_partition_can_preserve_the_word :
  let duplicate k a := at_rank plain k a ++ at_rank plain k a in
  let ask := enumerate (fun a => a) slots always always
             (at_rank plain) duplicate same all_flags in
  compare 2 ask true = Excluded.
Proof. vm_compute. reflexivity. Qed.

(** A failed wide query stops this strategy. Disabling the optimization
    permits an independently certified precise result. *)
Definition times_out q :=
  match q with Wide 1 => Inconclusive | _ => search stale q end.

Example unresolved_exclusion :
  compare 2 times_out true = Inconclusive /\
  compare 2 times_out false = Witness (1,(true,false)).
Proof. vm_compute. auto. Qed.

Example omitting_a_legal_assignment_can_hide_a_difference :
  let incomplete := [(false,false);(false,true)] in
  let ask := enumerate (fun a => a) slots always always
             (at_rank (word_for stale)) (at_rank plain) same incomplete in
  ~ covers incomplete /\ compare 2 ask true = Excluded /\
  compare 2 (search stale) true = Witness (1,(true,false)).
Proof.
  split.
  - intro H. specialize (H (true,false)). simpl in H. intuition congruence.
  - vm_compute. auto.
Qed.

Example a_short_bound_can_hide_a_difference :
  compare 1 (search stale) true = Excluded /\
  compare 2 (search stale) true = Witness (1,(true,false)).
Proof. vm_compute. auto. Qed.
