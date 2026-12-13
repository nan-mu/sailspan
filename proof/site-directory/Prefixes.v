(** Every reported open prefix follows real steps from this very root.
    This needs no termination or global coverage assumption. *)
From Stdlib Require Import List Arith.
From Sailspan.frontier Require Import Frontier.
Import ListNotations.
Set Implicit Arguments.

Section Prefixes.
Context {N A : Type}.
Variable step : N -> N -> Prop.
Variable root : N.
Inductive Before : list N -> N -> Prop :=
| enter : Before [] root
| extend w n c : Before w n -> step n c -> Before (w ++ [n]) c.

Variable next : N -> option (list N).
Variable result : N -> A.
Hypothesis supported : forall n ns c, next n = Some ns -> In c ns -> step n c.
Definition valid (j : @Job N) := Before (prefix j) (current j).
Definition honest (e : @Evidence N A) :=
  match e with Known _ _ => True | Open j => valid j end.

Lemma seal_honest j : valid j -> honest (seal next result j).
Proof. unfold seal. destruct (next (current j)); simpl; auto. Qed.

Lemma valid_children j ns : valid j -> next (current j) = Some ns ->
  Forall valid (spawn j ns).
Proof.
  intros H E. unfold spawn. rewrite Forall_forall.
  intros k K. apply in_map_iff in K. destruct K as [c [<- I]].
  unfold valid. simpl. apply extend; [exact H|].
  eapply supported; eauto.
Qed.

Lemma sealed_honest q : Forall valid q ->
  Forall honest (map (seal next result) q).
Proof.
  intro H. induction H as [|j q J Q IH]; simpl; constructor; auto.
  now apply seal_honest.
Qed.

Theorem honest_queue fuel spare q :
  Forall valid q -> Forall honest (schedule next result fuel spare q).
Proof.
  revert q spare. induction fuel as [|k IH]; intros q spare H.
  - simpl. rewrite Forall_map. exact H.
  - destruct H as [|j q J Q]; [constructor|].
    cbn [schedule].
    assert (S : honest (seal next result j)) by now apply seal_honest.
    destruct (next (current j)) as [[|c cs]|] eqn:E;
       try (constructor; [exact S|now apply IH]).
    destruct (remaining j); [constructor; [exact S|now apply IH]|].
    pose proof (valid_children J E) as C.
    destruct (length cs <=? spare).
    + apply IH. rewrite Forall_app. auto.
    + rewrite Forall_app. split; [now apply sealed_honest|now apply IH].
Qed.

Theorem open_supported fuel spare d j :
  In (Open j) (schedule next result fuel spare [job d [] root]) ->
  Before (prefix j) (current j).
Proof.
  intro I. pose proof (honest_queue fuel spare (q:=[job d [] root])) as H.
  assert (F : Forall valid [job d [] root]).
  { constructor; [apply enter|constructor]. }
  specialize (H F). rewrite Forall_forall in H. exact (H _ I).
Qed.
End Prefixes.
