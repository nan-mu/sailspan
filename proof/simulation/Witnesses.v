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
  - intros [-> ->]. eapply tick; [apply add|]. apply IH.
    split; [reflexivity|]. now rewrite <- Nat.add_assoc.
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

(* Exact specification of the suffix after reporting v. It mentions no
   machine states, internal steps or simulation relation. *)
CoInductive responses : nat -> behavior nat nat nat -> Prop :=
| accepted v : responses v (Ended (Returned v))
| rejected v : responses v (Ended (Faulted v))
| waiting v : responses v Diverged
| requested v tail :
    responses (total (S v)) tail ->
    responses v (Event (total (S v)) tail).

Definition protocol n b :=
  exists tail, b = Event (total n) tail /\ responses (total n) tail.

Lemma must_report n a b :
  executes single (Count n a) b ->
  exists tail, b = Event (a + total n) tail /\ executes single (Decide (a + total n)) tail.
Proof.
  revert a. induction n as [|n IH]; intros a H.
  - destruct (expose _ _ _ H) as [(o & [_ N] & _)|[(t & T & _)|(e & t & tail & T & G & ->)]].
    + exact (False_rect _ (N _ _ (report a))).
    + inversion T.
    + inversion T; subst. rewrite Nat.add_0_r. now exists tail.
  - destruct (expose _ _ _ H) as [(o & [_ N] & _)|[(t & T & G)|(e & t & tail & T & _)]].
    + exact (False_rect _ (N _ _ (add n a))).
    + inversion T; subst. apply IH in G. rewrite <- Nat.add_assoc in G. exact G.
    + inversion T.
Qed.

Lemma wait_only b : executes single Wait b -> b = Diverged.
Proof.
  assert (H : forall t, silent single Wait t -> t = Wait).
  { intros t G. remember Wait as s. induction G as [s|s u t T _ IH]; [auto|].
    subst. inversion T; subst. auto. }
  intro G. inversion G as [s o [u [P [_ N]]]| |s e t tail [u [P T]] _]; subst.
  - apply H in P. subst. exact (False_rect _ (N _ _ poll)).
  - reflexivity.
  - apply H in P. subst. inversion T.
Qed.

Lemma terminal_only {I X E V F} (M : machine I X E V F) x b :
  (forall a t, ~ step M x a t) -> executes M x b -> b = Ended (readout M x).
Proof.
  intros N G. destruct (expose _ _ _ G) as [(o & [H _] & ->)|[(t & T & _)|(e & t & tail & T & _)]].
  - now rewrite H.
  - exact (False_rect _ (N _ _ T)).
  - exact (False_rect _ (N _ _ T)).
Qed.

Lemma responses_only : forall v b, executes single (Decide v) b -> responses v b.
Proof.
  cofix IH. intros v b H.
  destruct (expose _ _ _ H) as [(o & [_ N] & _)|[(t & T & G)|(e & t & tail & T & _)]].
  - exact (False_rect _ (N _ _ (accept v))).
  - inversion T; subst.
    + apply terminal_only in G; [rewrite G; apply accepted|intros a t P; inversion P].
    + apply terminal_only in G; [rewrite G; apply rejected|intros a t P; inversion P].
    + rewrite (wait_only _ G). apply waiting.
    + destruct (must_report _ _ _ G) as (tail & -> & K). apply requested. apply IH. exact K.
  - inversion T.
Qed.

Lemma responses_run : forall v b, responses v b -> executes single (Decide v) b.
Proof.
  cofix IH. intros v b H. destruct H as [v|v|v|v tail G].
  - apply accept_run.
  - apply reject_run.
  - apply wait_run.
  - eapply produce.
    + eapply silent_emits; [eapply more; [apply again|constructor]|apply one_round].
    + apply IH. exact G.
Qed.

Theorem exact_protocol n b :
  (exhibits single n b <-> protocol n b) /\ (exhibits double n b <-> protocol n b).
Proof.
  assert (H : exhibits single n b <-> protocol n b).
  { split.
    - intros (x & -> & G). destruct (must_report _ _ _ G) as (t & -> & K).
      exists t. split; [reflexivity|now apply responses_only].
    - intros (t & -> & K). exists (Count n 0). split; [reflexivity|].
      apply (produce (one_round n)). now apply responses_run. }
  rewrite <- (batch_equivalence n I b). now split.
Qed.

CoFixpoint reports (n : nat) : behavior nat nat nat :=
  Event (total n) (reports (S (total n))).

Lemma reports_unfold n : reports n = Event (total n) (reports (S (total n))).
Proof.
  exact (unfold_behavior (reports n)).
Qed.

Lemma repeat_rounds : forall v, responses v (reports (S v)).
Proof.
  cofix IH. intro v. rewrite reports_unfold. apply requested. apply IH.
Qed.

Definition both n b := exhibits single n b /\ exhibits double n b.

Lemma from_decision n b :
  responses (total n) b -> both n (Event (total n) b).
Proof.
  intro H. destruct (exact_protocol n (Event (total n) b)) as [A B].
  unfold both. rewrite A, B. split; now exists b.
Qed.

Theorem four_behaviors n :
  both n (Event (total n) (Ended (Returned (total n)))) /\
  both n (Event (total n) (Ended (Faulted (total n)))) /\
  both n (Event (total n) Diverged) /\
  both n (reports n).
Proof.
  split; [apply from_decision, accepted|].
  split; [apply from_decision, rejected|].
  split; [apply from_decision, waiting|].
  rewrite reports_unfold. apply from_decision, repeat_rounds.
Qed.

Print Assumptions single_ticks.
Print Assumptions double_ticks.
Print Assumptions unbounded_gap.
Print Assumptions exact_protocol.
Print Assumptions four_behaviors.
