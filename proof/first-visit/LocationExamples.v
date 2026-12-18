From Stdlib Require Import List Bool PArith.
From TreeRefinement Require Import Model Index Locations Postings Selection.
Import ListNotations.
Open Scope positive_scope.
Set Implicit Arguments.

Definition at_slot (n : positive) :=
  if Pos.eqb n 3 then None else Some n.

Example same_and_unrestricted :
  posting at_slot [1;2;3;4] (Some 2) = [2;3].
Proof. reflexivity. Qed.
Example unrestricted_reads_everything :
  posting at_slot [1;2;3;4] None = [1;2;3;4].
Proof. reflexivity. Qed.
Example no_dedup_across_distinct_slots :
  posting (fun _ => Some 2) [1;2;3;4] (Some 2) = [1;2;3;4].
Proof. reflexivity. Qed.
Example index_is_not_equality :
  compatible (Some 2) None /\ compatible None (Some 3) /\ ~compatible (Some 2) (Some 3).
Proof. simpl. intuition discriminate. Qed.

Definition emit (f : bool -> option (positive * list positive)) :
    forest bool positive (positive * list positive) unit unit :=
  {| kind := fun _ => 7; valid := fun _ _ => true;
     cell := fun i _ _ => f i |}.
Definition head (_ : positive) (w : positive * list positive) := fst w.

Definition variable_site := emit (fun i => Some ((if i then 1 else 2),[])).
Example a_sample_is_not_a_proof :
  observed variable_site head tt true tt 1 /\
  observed variable_site head tt false tt 2 /\
  ~(exists k, fixed variable_site head tt k).
Proof.
  assert (X : observed variable_site head tt true tt 1) by
    (split; [reflexivity|now exists (1,[])]).
  assert (Y : observed variable_site head tt false tt 2) by
    (split; [reflexivity|now exists (2,[])]).
  split; [exact X|]. split; [exact Y|].
  intros [k [_ U]]. pose proof (U true tt 1 X). pose proof (U false tt 2 Y).
  congruence.
Qed.
Example sampling_different_inputs_rejects_self :
  refines variable_site variable_site tt tt /\
  ~compatible (Some 1) (Some 2).
Proof. split; [split; auto|simpl; discriminate]. Qed.

Definition nowhere := emit (fun _ => None).
Example vacuous_universal :
  (forall k i h l, observed nowhere head tt i h l -> l = k) /\
  ~(exists k, fixed nowhere head tt k) /\ refines nowhere nowhere tt tt.
Proof.
  assert (X : forall i h k, ~observed nowhere head tt i h k).
  { intros i h k [_ [v [V _]]]. discriminate. }
  repeat split; auto.
  - intros k i h l O. now exfalso; apply (X i h l).
  - intros [k [[i [h O]] _]]. now apply (X i h k).
Qed.

Definition later k := emit (fun _ => Some (2,[k])).
Lemma later_first k : fixed (later k) head tt 2.
Proof.
  split.
  - exists true,tt. split; [reflexivity|now exists (2,[k])].
  - intros i h l [_ [v [E W]]]. inversion E; subst; reflexivity.
Qed.
Example later_visit_matters :
  fixed (later 3) head tt 2 /\ fixed (later 4) head tt 2 /\
  ~refines (later 3) (later 4) tt tt.
Proof.
  split; [apply later_first|]. split; [apply later_first|].
  intros [_ M]. destruct (M true (Some (2,[3])) (ex_intro _ tt (conj eq_refl eq_refl)))
    as [h [_ X]]. discriminate.
Qed.

Definition conditional := emit (fun b => if b then Some (2,[3]) else None).
Example absence_matters :
  ~refines conditional (later 3) tt tt.
Proof.
  intros [_ M]. destruct (M false None (ex_intro _ tt (conj eq_refl eq_refl)))
    as [h [_ X]]. discriminate.
Qed.

Example either_query_can_be_unknown :
  tag (fun _ => Unanswered) (fun _ _ => Some false) tt = Undecided /\
  tag (fun _ => Model 4) (fun _ _ => None) tt = Undecided.
Proof. auto. Qed.
Example variation_disables_pruning :
  tag (fun _ => Model 4) (fun _ _ => Some true) tt = Unrestricted.
Proof. reflexivity. Qed.
Example absence_disables_pruning :
  tag (fun _ => Absent) (fun _ _ => Some false) tt = Unrestricted.
Proof. reflexivity. Qed.
