From Stdlib Require Import PeanoNat.
From Sailspan.simulation Require Import Behavior Batch.

(* Count actual silent transitions up to the state that can emit.
   The tick count is deliberately absent from the observation type. *)
Inductive ticks {I X E V F} (M : machine I X E V F) : nat -> X -> X -> Prop :=
| zero x : ticks M 0 x x
| tick k x u t : step M x None u -> ticks M k u t -> ticks M (S k) x t.

Lemma forget_ticks {I X E V F} (M : machine I X E V F) k x t :
  ticks M k x t -> silent M x t.
Proof. induction 1; [constructor|eapply more; eauto]. Qed.

Fixpoint total n :=
  match n with 0 => 0 | S k => S k + total k end.

Fixpoint rounds n :=
  match n with 0 => 0 | 1 => 1 | S (S k) => S (rounds k) end.

Theorem single_ticks n a k v :
  ticks single k (Count n a) (Count 0 v) <-> k = n /\ v = a + total n.
Proof.
  revert a k v. induction n as [|n IH]; intros a k v; split.
  - intro H. inversion H as [|? ? ? ? Hs G]; subst; [rewrite Nat.add_0_r; auto|inversion Hs].
  - intros [-> ->]. rewrite Nat.add_0_r. constructor.
  - intro H. inversion H as [|? ? ? ? Hs G]; subst. inversion Hs; subst.
    apply IH in G as [-> ->]. split; [reflexivity|]. now rewrite <- Nat.add_assoc.
  - intros [-> ->]. eapply tick; [apply add|]. apply IH. split; [reflexivity|]. now rewrite <- Nat.add_assoc.
Qed.

Theorem double_ticks : forall n a k v,
  ticks double k (Batch n a) (Batch 0 v) <-> k = rounds n /\ v = a + total n.
Proof.
  fix IH 1. intros [|[|n]] a k v; split.
  - intro H. inversion H as [|? ? ? ? Hs G]; subst; [rewrite Nat.add_0_r; auto|inversion Hs].
  - intros [-> ->]. rewrite Nat.add_0_r. constructor.
  - intro H. inversion H as [|? ? ? ? Hs G]; subst. inversion Hs; subst.
    inversion G as [|? ? ? ? Hu P]; subst; [|inversion Hu].
    split; [reflexivity|symmetry; apply Nat.add_1_r].
  - intros [-> ->]. eapply tick; [apply last|].
    change (ticks double 0 (Batch 0 (S a)) (Batch 0 (a + 1))).
    rewrite Nat.add_1_r. constructor.
  - intro H. inversion H as [|? ? ? ? Hs G]; subst. inversion Hs; subst.
    apply (IH n) in G as [-> ->]. split; [reflexivity|].
    rewrite <- combine, <- !Nat.add_assoc. reflexivity.
  - intros [-> ->]. eapply tick; [apply pair_add|]. apply (IH n). split; [reflexivity|].
    rewrite <- combine, <- !Nat.add_assoc. reflexivity.
Qed.

Theorem unbounded_gap r :
  ticks single (2*r) (Count (2*r) 0) (Count 0 (total (2*r))) /\
  ticks double r (Batch (2*r) 0) (Batch 0 (total (2*r))).
Proof.
  rewrite single_ticks, double_ticks.
  assert (H : rounds (2*r) = r).
  { induction r; [reflexivity|]. rewrite Nat.mul_succ_r, (Nat.add_comm _ 2).
    change (S (rounds (2*r)) = S r). now rewrite IHr. }
  auto.
Qed.

Lemma one_round n :
  emits single (Count n 0) (total n) (Decide (total n)).
Proof.
  exists (Count 0 (total n)). split; [|apply report].
  eapply forget_ticks. apply single_ticks. split; reflexivity.
Qed.

Lemma accept_run v : executes single (Decide v) (Ended (Returned v)).
Proof.
  apply finish. exists (Accept v). split.
  - eapply more; [apply accept|constructor].
  - split; [reflexivity|intros a t H; inversion H].
Qed.

Lemma reject_run v : executes single (Decide v) (Ended (Faulted v)).
Proof.
  apply finish. exists (Reject v). split.
  - eapply more; [apply reject|constructor].
  - split; [reflexivity|intros a t H; inversion H].
Qed.

Lemma wait_run v : executes single (Decide v) Diverged.
Proof.
  apply diverge. eapply spin; [apply wait|].
  cofix IH. eapply spin; [apply poll|exact IH].
Qed.

CoFixpoint reports (n : nat) : behavior nat nat nat :=
  Event (total n) (reports (S (total n))).

Lemma reports_unfold n : reports n = Event (total n) (reports (S (total n))).
Proof.
  let force := constr:(fun b : behavior nat nat nat =>
    match b with Ended o => Ended o | Diverged => Diverged | Event e t => Event e t end) in
  assert (H : forall b, b = force b) by (destruct b; reflexivity).
  exact (H (reports n)).
Qed.

Lemma repeat_rounds : forall v, executes single (Decide v) (reports (S v)).
Proof.
  cofix IH. intro v. rewrite reports_unfold.
  eapply produce.
  - eapply silent_emits; [eapply more; [apply again|constructor]|apply one_round].
  - apply IH.
Qed.

Definition both n b := exhibits single n b /\ exhibits double n b.

Lemma from_decision n b :
  executes single (Decide (total n)) b -> both n (Event (total n) b).
Proof.
  intro H.
  assert (G : exhibits single n (Event (total n) b)).
  { exists (Count n 0). split; [reflexivity|exact (produce (one_round n) H)]. }
  split; [exact G|exact (proj1 (batch_equivalence n I _) G)].
Qed.

Theorem four_behaviors n :
  both n (Event (total n) (Ended (Returned (total n)))) /\
  both n (Event (total n) (Ended (Faulted (total n)))) /\
  both n (Event (total n) Diverged) /\
  both n (reports n).
Proof.
  split; [apply from_decision, accept_run|].
  split; [apply from_decision, reject_run|].
  split; [apply from_decision, wait_run|].
  rewrite reports_unfold. apply from_decision, repeat_rounds.
Qed.

Print Assumptions single_ticks.
Print Assumptions double_ticks.
Print Assumptions unbounded_gap.
Print Assumptions four_behaviors.
