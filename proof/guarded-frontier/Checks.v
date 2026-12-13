(** Small executable checks and failures of tempting relaxations. *)
From Stdlib Require Import List Bool Arith Lia.
From Sailspan.frontier Require Import Runs Dispatch Picker Frontier Progress Resources Machine.
Import ListNotations.
Set Implicit Arguments.

Example sparse_with_duplicates :
  pack 2 [8;0;2;2;6;8] = [(8,8);(0,2);(2,2);(6,8)].
Proof. reflexivity. Qed.

Example jumping_over_a_hole :
  contains 4 (0,8) /\ ~inside 4 (pack 2 [0;2;6;8]).
Proof.
  split; [unfold contains; simpl; lia|]. intro E. apply Exists_exists in E as [[x y] [I C]].
  simpl in I. destruct I as [I|[I|[]]]; inversion I; subst; unfold contains in C; simpl in C; lia.
Qed.

Example missing_mask :
  inside 1 (pack 2 [0;2]) /\ ~In 1 [0;2].
Proof.
  split; [left; unfold contains; simpl; lia|]. simpl. intuition discriminate.
Qed.

Definition feasible_pair d := (d =? 2) || (d =? 6).
Example exact_slot_count :
  selected [6;0;2;6;4] feasible_pair 2 = [2;6] /\
  selected [6;0;2;6;4] feasible_pair 1 = [].
Proof. auto. Qed.

Definition either (b : bool) := if b then 6 else 2.
Definition always {X : Type} (_ : X) := true.
Definition never {X : Type} (_ : X) := false.
Definition yes {X : Type} (_ : X) := True.

Example no_solver_answer :
  let s := scan (fun _ => None) never 12 [] in
  pending yes either never always s true /\
  pending yes either never always s false.
Proof. simpl. unfold pending, residual, yes, never. simpl. intuition. Qed.

Example false_close_loses_target :
  ~pending yes either always always [2] true /\
  ~(exists d, ready yes either always [2] d true).
Proof.
  unfold pending, ready, guard, always, either. simpl.
  split; [intuition discriminate|].
  intros [d [[E|[]] [_ [_ F]]]]. congruence.
Qed.

Example closing_only_the_directory_is_wrong :
  finished [2] always [2] = true /\ residual yes either [2] true.
Proof. split; [reflexivity|]. unfold residual, yes, either. simpl. intuition discriminate. Qed.

Definition read_cpu (_ : bool) (_ cpu y : nat) := y = cpu.
Example assigning_both_pcs_can_fabricate :
  emitted yes either always read_cpu [2] false 2 /\
  ~native yes either (fun _ => 4) read_cpu false 2.
Proof.
  split; [exists 2; repeat split; simpl; auto|].
  intros [_ E]. discriminate.
Qed.

(** 0 branches to 1 and 2. 1 forks again, 2 continues to 5.
    The results at 3 and 5 are terminal. 4 requires one more step. *)
Definition edges (n : nat) :=
  match n with
  | 0 => Some [1;2]
  | 1 => Some [3;4]
  | 2 => Some [5]
  | 4 => Some [6]
  | _ => None
  end.

Example one_slot_still_allows_linear_work :
  schedule edges id 2 0 [job 1 [] 2] = [Known [2;5] 5].
Proof. reflexivity. Qed.

Example refusal_keeps_sibling_and_terminal :
  schedule edges id 8 1 [job 3 [] 0] =
  [Known [0;1;3] 3; Open (job 1 [0;1] 4); Known [0;2;5] 5].
Proof. reflexivity. Qed.

Example unvisited_is_reachable :
  Run edges id 0 [0;1;4;6] 6 /\
  ~ In (Known [0;1;4;6] 6) (schedule edges id 8 1 [job 3 [] 0]).
Proof.
  split.
  - eapply more with (c:=1); [reflexivity|now left|].
    eapply more with (c:=4); [reflexivity|now right; left|].
    eapply more with (c:=6); [reflexivity|now left|]. exact (@stop nat nat edges id 6 eq_refl).
  - simpl. intuition discriminate.
Qed.

Example enough_work_and_slots :
  Resources.cost edges false 3 0 = 7 /\ Resources.cost edges true 3 0 = 2 /\
  schedule edges id 7 2 [job 3 [] 0] =
  [Known [0;1;3] 3; Known [0;2;5] 5; Known [0;1;4;6] 6].
Proof. repeat split. Qed.

Example still_open_at_depth_zero :
  schedule edges id 10 2 [job 2 [] 0] =
  [Known [0;1;3] 3; Open (job 0 [0;1] 4); Known [0;2;5] 5].
Proof. reflexivity. Qed.

Example enough_steps_insufficient_queue_work :
  schedule edges id 1 2 [job 3 [] 0] =
  [Open (job 2 [0] 1);Open (job 2 [0] 2)].
Proof. reflexivity. Qed.

Example terminal_refusal_can_close :
  schedule (fun n => if n =? 0 then Some [1;2] else None) id
    1 0 [job 1 [] 0] = [Known [0;1] 1;Known [0;2] 2].
Proof. reflexivity. Qed.

Example blocked_is_open :
  schedule (fun _ => Some []) id 20 20 [job 20 [] 0] = [Open (job 20 [] 0)].
Proof. reflexivity. Qed.

Example cycle_never_certified d fuel spare :
  ~complete (schedule (fun n => Some [n]) id fuel spare [job d [] 0]).
Proof.
  intro C.
  assert (bounded (fun n => Some [n]) d 0) as B.
  { exact (closed_progress _ _ _ _ _ C _ (or_introl eq_refl)). }
  clear C. induction d; [exact B|]. apply IHd. now apply B; left.
Qed.

(** An independent relational machine with two feasible destinations. *)
Definition live n := n <? 8.
Definition raw (_ pc cpu c : nat) :=
  cpu = pc /\ ((pc = 0 /\ (c = 2 \/ c = 6)) \/ (pc <> 0 /\ c = 8 + pc)).
Definition successors (_ d : nat) := if d =? 0 then [2;6] else [8+d].
Definition directory slots (_ : nat) := selected [0;2;6;6] always slots.
Definition accept (_ _ : nat) := true.
Definition drive slots := schedule
  (next live id (directory slots) accept successors) id 5 1 [job 2 [] 0].

Example fork_exact :
  complete (drive 3) /\ (exists w a, In (Known w a) (drive 3)) /\
  forall w a, In (Known w a) (drive 3) <-> Exec live id id raw id 0 w a.
Proof.
  refine (@resolved_complete nat nat live id id raw id (directory 3) accept
           successors _ _ 0 2 5 1 _ _ _).
  - reflexivity.
  - intros n d _ _ _ c. unfold successors, raw.
    destruct (Nat.eqb_spec d 0); simpl; intuition lia.
  - cbn [resolved]. split; [reflexivity|]. split.
    + exists 2. unfold raw, id. intuition.
    + intros c C. unfold raw, id in C. assert (c=2 \/ c=6) as D by intuition.
      destruct D as [-> | ->]; cbn [resolved]; split; try reflexivity; split.
      * exists 10. unfold raw, id. intuition lia.
      * intros x X. unfold raw, id in X. assert (x = 10) by intuition lia.
        now subst x.
      * exists 14. unfold raw, id. intuition lia.
      * intros x X. unfold raw, id in X. assert (x = 14) by intuition lia.
        now subst x.
  - now compute.
  - now compute.
Qed.

Example fork_results :
  drive 3 = [Known [0;2;10] 10; Known [0;6;14] 14].
Proof. reflexivity. Qed.

Example incomplete_address_partition :
  drive 2 = [Open (job 1 [0] 2);Open (job 1 [0] 6)].
Proof. reflexivity. Qed.
