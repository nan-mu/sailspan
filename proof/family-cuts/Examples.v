From Stdlib Require Import Arith List Bool Lia.
From Sailspan.commutation Require Import Traces Occurrences Visits Closure Cuts Families Spans.
Import ListNotations.

(** 0 and 1 are two writes on the left, 2 is an intervening read.
    3 and 4 are candidate peers. A separate pair is unaffected. *)
Definition access_graph := [(0,2);(2,1);(0,3);(1,4);(5,6)].
Example transitive_influence :
  component access_graph 3 = component access_graph 4 /\
  component access_graph 3 <> component access_graph 5 /\
  component access_graph 5 = component access_graph 6 /\
  component access_graph 7 <> component access_graph 0.
Proof. vm_compute. intuition discriminate. Qed.

Example edge_direction_irrelevant :
  component [(0,2);(1,2)] 0 = component [(0,2);(1,2)] 1.
Proof. reflexivity. Qed.

Example split_in_one_component :
  component [(0,1);(0,2)] 1 = component [(0,1);(0,2)] 2 /\
  ~ agree [0] [1;2].
Proof. split; [reflexivity|intro H; specialize (H 0); discriminate]. Qed.

Example exchanged_pair :
  select 2 (exact_ranges [0;1] [1;0]) = [0;2].
Proof. reflexivity. Qed.

Example moved_second_visit :
  select 5 (exact_ranges [0;1;0;1;0] [0;1;1;0;0]) = [0;1;2;4;5].
Proof. reflexivity. Qed.

Example wrong_middle_cut :
  ~ cut [0;1;0;1;0] [0;1;1;0;0] 3 /\
  changed [0;1;0;1;0] [0;1;1;0;0] (0,1) (1,1).
Proof.
  split; [intro H; specialize (H 0); discriminate|vm_compute; lia].
Qed.

(** Equal prefix sets alone do not certify an exchange. *)
Example endpoints_do_not_discharge :
  cut [0;1] [1;0] 2 /\
  ~ local_check (fun _ _ => false) [0;1] [1;0] [0;2].
Proof.
  split.
  - intros [|[|i]]; reflexivity.
  - intro H. assert (F : false = true).
    { apply (H (0,0) (1,0)); vm_compute; intuition lia. }
    discriminate.
Qed.

Example short_execution :
  cut [0] [0] 17.
Proof. intro i. reflexivity. Qed.

Example conservative_alternatives :
  admissible [(0,0); (1,1)] 1 = true /\
  admissible [(0,1)] 1 = false /\
  admissible [(0,1)] 2 = true.
Proof. repeat split; reflexivity. Qed.

Example all_starts_matter : latest 3 [(0,4); (0,1); (1,2)] = 4.
Proof. reflexivity. Qed.

Example ranks_survive_projection :
  let tags i := i mod 2 in
  project tags 0 [1;2;1;0;2] = [2;0;2] /\
  pos (project tags 0 [1;2;1;0;2]) (2,1) = 2 /\
  pos [1;2;1;0;2] (2,1) = 4.
Proof. repeat split; reflexivity. Qed.

(** Each projected order is unchanged. The cross-family order is not.
    For two conflicting labels an independent check per family would
    wrongly certify this input. *)
Example missing_cross_check :
  (forall b, project (fun i => i) b [0;1] = project (fun i => i) b [1;0]) /\
  ~ between (fun i => i) (fun _ _ => false) [0;1] [1;0].
Proof.
  split.
  - intros [|[|b]]; reflexivity.
  - intro H. assert (F : false = true).
    { apply (H (0,0) (1,0)); vm_compute; intuition lia. }
    discriminate.
Qed.

(** Taking a fresh private choice independently for each family fabricates
    a joint word that no execution supports. *)
Definition diagonal (x : bool) := (x,x).
Example mixed_histories :
  (exists x, fst (diagonal x) = true) /\ (exists y, snd (diagonal y) = false) /\
  ~ (exists z, diagonal z = (true,false)).
Proof. split; [exists true; trivial|]. split; [exists false; trivial|intros [[] H]; discriminate]. Qed.
