From Stdlib Require Import List PeanoNat Bool.
From Sailspan.frontier Require Import Frontier Machine.
From Sailspan.directory Require Import Closure Roles Prefixes Directory Composition.
Import ListNotations.

Module TwoInstructions.
Definition pc (n : nat) := n.
Definition emit (n : nat) := if n =? 1 then [93] else [].
Definition graph2 := graph (fun p => match p with
                | 0 => Some [1] | 1 => Some [] | _ => None end) [0;1] emit [93].
Definition successors (n : nat) := if n =? 0 then Some [1] else None.
Definition collect fuel := schedule successors (fun _ => 2) fuel 0 [job 2 [] 0].

Example stopped_after_first :
  collect 1 = [Open (job 1 [0] 1)] /\
  directory graph2 pc emit (collect 1) = [93] /\
  flat_map (observed emit) (collect 1) = [].
Proof. repeat split. Qed.

Example before_the_return : pending_only graph2 pc emit (collect 1) 93.
Proof.
  split.
  - exists (job 1 [0] 1). split; now left.
  - intro H. inversion H.
Qed.

Example confirmed_after_second :
  collect 2 = [Known [0;1] 2] /\
  directory graph2 pc emit (collect 2) = [93] /\
  confirmed emit (collect 2) 93 /\ ~ pending_only graph2 pc emit (collect 2) 93.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  assert (H : confirmed emit (collect 2) 93) by now left.
  split; [exact H|now apply row_disjoint].
Qed.

Example two_jobs_one_site :
  let es : list (@Evidence nat nat) := [Open (job 1 [0] 1); Open (job 4 [7;0] 1)] in
  directory graph2 pc emit es = [93] /\ flat_map (observed emit) es = [].
Proof. split; reflexivity. Qed.

Example repeated_visits_one_site :
  let es : list (@Evidence nat nat) := [Known [0;1;1;1] 2] in
  directory graph2 pc emit es = [93] /\ flat_map (observed emit) es = [93;93;93].
Proof. split; reflexivity. Qed.

Example empty_cutoff_does_not_imply_absence :
  flat_map (observed emit) (collect 0) = [] /\
  confirmed emit (collect 2) 93 /\
  In 93 (directory graph2 pc emit (collect 0)).
Proof. split; [reflexivity|]. split; now left. Qed.

Example closed_back_edge :
  let cycle := graph (fun _ => Some [0;1]) [0;1] emit [93] in
  future cycle 0 = [93] /\ unclassified cycle 0 = false.
Proof. split; reflexivity. Qed.

Example closed_direction_omits_the_other_static_position :
  let other := graph (fun _ => Some [0]) [0;1] emit [93] in
  future other 0 = [] /\ unclassified other 0 = false.
Proof. split; reflexivity. Qed.

Example missing_decode_keeps_open_obligation :
  let es : list (@Evidence nat nat) := [Open (job 1 [] 27)] in
  directory graph2 pc emit es = [93] /\ existsb (remainder graph2 pc) es = true /\
  ~ In 99 (declared graph2).
Proof. repeat split. simpl. intuition discriminate. Qed.

Example drop_only_after_exclusion :
  let es : list (@Evidence nat nat) := [Open (job 1 [0] 1); Open (job 2 [2] 1)] in
  directory graph2 pc emit (filter (admissible (fun j => remaining j =? 1)) es) = [93] /\
  directory graph2 pc emit (filter (admissible (fun _ => false)) es) = [].
Proof. split; reflexivity. Qed.
(** A live cutoff outside the vocabulary cannot name the following
    observation individually. The stronger conclusion without the
    open-graph disjunct is false even for a one-state machine. *)
Example no_vocabulary :
  let g := graph (fun _ => None) [] (fun _ => []) [] in
  let relation := fun _ _ _ _ : nat => False in
  let es := schedule (fun _ : nat => None) (fun _ => 2) 0 0 [job 1 [] 1] in
  Exec (fun _ => false) pc pc relation (fun _ => 2) 1 [1] 2 /\
  In 93 (flat_map emit [1]) /\
  ~ In 93 (directory g pc emit es) /\ existsb (remainder g pc) es = true.
Proof.
  cbv zeta. split.
  { exact (@Machine.done nat nat (fun _ => false) pc pc (fun _ _ _ _ => False)
              (fun _ => 2) 1 eq_refl). }
  split; [now left|]. split; [easy|reflexivity].
Qed.

(** A static direction can be impossible for this particular input.
    Turning a possible role into an occurrence would invent a result. *)
Example dead_arm :
  let es := schedule (fun _ : nat => None) (fun _ => 2) 0 0 [job 1 [] 0] in
  In 93 (directory graph2 pc emit es) /\
  ~ exists w a, Exec (fun _ => false) pc pc (fun _ _ _ _ => False)
                         (fun _ => 2) 0 w a /\ In 93 (flat_map emit w).
Proof.
  split; [now left|].
  intros [w [a [E I]]]. inversion E; subst; [inversion I|discriminate].
Qed.
End TwoInstructions.
