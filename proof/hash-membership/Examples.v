(** Boundary and negative controls for the finite lookup. *)
From Stdlib Require Import ZArith List Bool.
From Sailspan.membership Require Import Bits Table Scan Layout Updates Owner.
Import ListNotations.
Open Scope Z_scope.

Definition holes := [Cell 0 false 42 3; Cell 1 false 42 4; Cell 255 true 42 9].
Definition zero := [Cell 0 true 0 5].
Definition repeated := [Cell 1 true 42 3; Cell 2 true 42 4; Cell 3 true 7 5].
Definition other := [Cell 8 true 42 9; Cell 1 false 42 4].

Example stale_keys_are_unconstrained :
  keys holes = [42] /\ map tag holes = [0;1;4294967338] /\
  scan holes 42 = (true,255) /\ read 4096 holes 42 = Some 9.
Proof. vm_compute. repeat split. Qed.

Example slot_zero_is_not_a_miss :
  scan zero 0 = (true,0) /\ scan zero 1 = (false,0) /\
  pointer 4096 zero 0 = 4096 /\ pointer 4096 zero 1 = 0.
Proof. vm_compute. repeat split. Qed.

Example high_bit_and_last_word :
  let t := [Cell 3 true 2147483648 6; Cell 255 true 4294967295 4] in
  read 4096 t 0 = None /\ read 4096 t 2147483648 = Some 6 /\
  read 4096 t 4294967295 = Some 4 /\ pointer 4294965248 t 4294967295 = 4294967288.
Proof. vm_compute. repeat split. Qed.

Example aliases_keep_an_updated_value :
  let t := commit 4096 holes 42 (fun v => v+1) in
  read 4096 t 42 = Some 10 /\ read 4096 t 9 = None /\ pointer 4096 t 42 = 6136.
Proof. vm_compute. repeat split. Qed.

Example layouts_need_not_match :
  pointer 4096 holes 42 <> pointer 8192 other 42 /\
  read 4096 holes 42 = read 8192 other 42.
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.

Example duplicate_live_keys_are_illegal : ~ legal repeated.
Proof.
  intro H. apply cons_legal in H as [_ F]. apply (F eq_refl). now left.
Qed.

(** OR of indices 1 and 2 incorrectly selects position 3, which carries
    a different key. The lookup theorem must keep the legal-domain premise. *)
Example duplicate_live_keys_select_a_third_cell :
  observed repeated 42 = Some 3 /\ read 4096 repeated 42 = Some 5.
Proof. vm_compute. split; reflexivity. Qed.

Example truncated_slots_are_unsound : scan [Cell 256 true 42 8] 42 = (true,0).
Proof. vm_compute. reflexivity. Qed.

Example unallocated_null_base_is_unsound :
  pointer 0 zero 0 = pointer 0 zero 1 /\ read 0 zero 1 = Some 5.
Proof. vm_compute. split; reflexivity. Qed.

(** Quantifier trap. A bad choice for the private assignment is not a
    witness that the legal domain is empty or that the target cannot match. *)
Example independent_owners_cannot_be_negated_as_free_inputs :
  (exists f, finite_owner f /\ owns zero f) /\
  (exists g, finite_owner g /\ ~owns zero g).
Proof.
  split.
  - exists (fun _ => 0). split; [intros; split; easy|].
    intros c [<-|[]] _. easy.
  - exists (fun _ => 1). split; [intros; split; easy|].
    intros H. specialize (H _ (or_introl eq_refl) eq_refl). discriminate.
Qed.
