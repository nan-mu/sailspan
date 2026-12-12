From Stdlib Require Import PeanoNat Wf_nat.
From Sailspan.simulation Require Import Behavior Simulation.

(* Two independently scheduled summation loops. After reporting a sum v
   the client can accept it, reject it, wait forever, or request a new
   round on v + 1. All four choices are internal and nondeterministic. *)
Inductive scalar :=
| Count (n acc : nat)
| Decide (v : nat)
| Accept (v : nat)
| Reject (v : nat)
| Wait.

Inductive scalar_step : scalar -> option nat -> scalar -> Prop :=
| add n a : scalar_step (Count (S n) a) None (Count n (a + S n))
| report v : scalar_step (Count 0 v) (Some v) (Decide v)
| accept v : scalar_step (Decide v) None (Accept v)
| reject v : scalar_step (Decide v) None (Reject v)
| wait v : scalar_step (Decide v) None Wait
| again v : scalar_step (Decide v) None (Count (S v) 0)
| poll : scalar_step Wait None Wait.

Definition single : machine nat scalar nat nat nat :=
  {| entry := fun n x => x = Count n 0;
     step := scalar_step;
     readout := fun x =>
       match x with Accept v => Returned v | Reject v => Faulted v | _ => Stuck end |}.

Inductive batched :=
| Batch (remaining sum : nat)
| Flush (v : nat)
| Choose (v : nat)
| Done (v : nat)
| Error (v : nat)
| Idle.

Inductive batch_step : batched -> option nat -> batched -> Prop :=
| pair_add n a : batch_step (Batch (S (S n)) a) None (Batch n (a + (2*n + 3)))
| last a : batch_step (Batch 1 a) None (Batch 0 (S a))
| publish v : batch_step (Batch 0 v) (Some v) (Flush v)
| flush v : batch_step (Flush v) None (Choose v)
| done v : batch_step (Choose v) None (Done v)
| error v : batch_step (Choose v) None (Error v)
| idle v : batch_step (Choose v) None Idle
| restart v : batch_step (Choose v) None (Batch (S v) 0)
| sleep : batch_step Idle None Idle.

Definition double : machine nat batched nat nat nat :=
  {| entry := fun n y => y = Batch n 0;
     step := batch_step;
     readout := fun y =>
       match y with Done v => Returned v | Error v => Faulted v | _ => Stuck end |}.

Inductive paired : scalar -> batched -> Prop :=
| counts n a : paired (Count n a) (Batch n a)
| decisions v : paired (Decide v) (Choose v)
| successes v : paired (Accept v) (Done v)
| failures v : paired (Reject v) (Error v)
| waits : paired Wait Idle.

(* Discharge stop and event obligations at states with an internal step
   and no observable step. *)
Lemma running {I X Y E V F} (A : machine I X E V F) (B : machine I Y E V F)
    rel x y t :
    step A x None t ->
    (forall e u, ~ step A x (Some e) u) ->
    (forall x', step A x None x' -> segment A B rel x' y \/
       exists y', positive B y y' /\ rel x' y') ->
    segment A B rel x y.
Proof.
  intros H N K. constructor.
  - intros o [_ Hnone]. contradiction (Hnone None t).
  - intros e u G. contradiction (N e u).
  - exact K.
Qed.

Lemma combine a n : a + S (S n) + S n = a + (2*n + 3).
Proof.
  rewrite <- Nat.add_assoc, Nat.mul_succ_l, Nat.mul_1_l, (Nat.add_comm _ 3).
  cbn. now rewrite (Nat.add_succ_r n).
Qed.

(* With at least two terms left the intermediate scalar state does not
   satisfy [paired] with the stationary batch state. Expand it locally. *)
Lemma count_segment n a :
  segment single double paired (Count n a) (Batch n a).
Proof.
  destruct n as [|[|n]].
  - constructor.
    + intros o [_ H]. exact (False_rect _ (H _ _ (report a))).
    + apply immediate. intros e u H. inversion H; subst e u.
      exists (Flush a), (Choose a). split.
      * exists (Batch 0 a). split; [constructor|apply publish].
      * split; [exact (more (M:=double) (flush a) (stay _))|constructor].
    + intros t H. inversion H.
  - eapply running; [apply add|intros e u H; inversion H|].
    intros t H. inversion H; subst. right. exists (Batch 0 (S a)). split.
    + exists (Batch 0 (S a)). split; [apply last|constructor].
    + rewrite Nat.add_1_r. constructor.
  - eapply running; [apply add|intros e u H; inversion H|].
    intros t H. inversion H; subst. left.
    eapply running; [apply add|intros e u G; inversion G|].
    intros u G. inversion G; subst. right. exists (Batch n (a + (2*n + 3))). split.
    + exists (Batch n (a + (2*n + 3))). split; [apply pair_add|constructor].
    + rewrite combine. constructor.
Qed.

Lemma forward : simulation single double paired.
Proof.
  intros x y H. destruct H.
  - apply count_segment.
  - eapply running; [apply accept|intros e u H; inversion H|].
    intros t H. inversion H; subst; right.
    all: eexists; split; [|constructor].
    all: eexists; split; [cbn; constructor|constructor].
  - constructor.
    + intros o [Ho _]. exists (Done v). split; [constructor|].
      split; [exact Ho|intros a t H; inversion H].
    + intros e t H. inversion H.
    + intros t H. inversion H.
  - constructor.
    + intros o [Ho _]. exists (Error v). split; [constructor|].
      split; [exact Ho|intros a t H; inversion H].
    + intros e t H. inversion H.
    + intros t H. inversion H.
  - eapply running; [apply poll|intros e u H; inversion H|].
    intros t H. inversion H; subst. right. exists Idle. split.
    + exists Idle. split; [apply sleep|constructor].
    + constructor.
Qed.

Definition back y x :=
  paired x y \/ exists v, y = Flush v /\ x = Decide v.

Definition credit (y : batched) (_ : scalar) :=
  match y with Flush _ => 1 | _ => 0 end.

Lemma backward : simulation double single back.
Proof.
  eapply ranked_simulation with (rank := credit) (ltD := lt); [exact lt_wf| | |].
  - intros y x [H|(v & -> & ->)] o [Ho Hnone].
    + destruct H.
      * destruct n as [|[|n]].
        -- exact (False_rect _ (Hnone _ _ (publish a))).
        -- exact (False_rect _ (Hnone _ _ (last a))).
        -- exact (False_rect _ (Hnone _ _ (pair_add n a))).
      * exact (False_rect _ (Hnone _ _ (done v))).
      * exists (Accept v). split; [constructor|].
        split; [exact Ho|intros a t H; inversion H].
      * exists (Reject v). split; [constructor|].
        split; [exact Ho|intros a t H; inversion H].
      * exact (False_rect _ (Hnone _ _ sleep)).
    + exact (False_rect _ (Hnone _ _ (flush v))).
  - intros y x [H|(v & -> & ->)] e t He; [destruct H|]; inversion He; subst.
    exists (Decide e), (Decide e). split.
    + exists (Count 0 e). split; [constructor|apply report].
    + split; [constructor|right; now exists e].
  - intros y x [H|(v & -> & ->)] t Hs.
    + destruct H; inversion Hs; subst; right.
      { exists (Count n0 (a + (2*n0 + 3))). split; [|left; constructor].
        exists (Count (S n0) (a + S (S n0))). split; [apply add|].
        rewrite <- combine.
        eapply more; [apply add|constructor]. }
      { exists (Count 0 (S a)). split; [|left; constructor].
        exists (Count 0 (a + 1)). split; [apply add|].
        rewrite Nat.add_1_r. constructor. }
      all: eexists; split; [|left; constructor].
      all: eexists; split; [cbn; constructor|constructor].
    + inversion Hs; subst. left. split; [left; constructor|unfold credit; constructor].
Qed.

Definition all_inputs (_ : nat) := True.

Theorem batch_equivalence : equivalent single double all_inputs.
Proof.
  eapply behavior_equivalence; [exact forward| |exact backward|].
  - intros n _ x ->. exists (Batch n 0). split; [reflexivity|constructor].
  - intros n _ y ->. exists (Count n 0). split; [reflexivity|left; constructor].
Qed.

Print Assumptions batch_equivalence.
