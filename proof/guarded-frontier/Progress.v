(** A closed certificate implies uniform finite progress, excluding dead
    ends as well as nontermination on any of the admitted paths. *)
From Stdlib Require Import List Arith Lia.
From Sailspan.frontier Require Import Frontier.
Import ListNotations.
Set Implicit Arguments.

Section Progress.
Context {N A : Type}.
Variable next : N -> option (list N).
Variable result : N -> A.

Fixpoint bounded (d : nat) (n : N) : Prop :=
  match next n with
  | None => True
  | Some [] => False
  | Some (c :: cs) =>
      match d with
      | 0 => False
      | S k => forall x, In x (c :: cs) -> bounded k x
      end
  end.

Lemma bounded_unfold d n :
  bounded d n <->
  match next n with
  | None => True
  | Some [] => False
  | Some (c :: cs) =>
      match d with
      | 0 => False
      | S k => forall x, In x (c :: cs) -> bounded k x
      end
  end.
Proof. destruct d; reflexivity. Qed.

Lemma bounded_has_run d n :
  bounded d n -> exists w a, Run next result n w a.
Proof.
  revert n. induction d as [|k IH]; intros n B;
    rewrite bounded_unfold in B; destruct (next n) as [[|c cs]|] eqn:E;
    try contradiction; try (exists [n], (result n); now constructor).
  destruct (IH c (B c (or_introl eq_refl))) as [w [a R]].
  exists (n::w), a. eapply more; eauto. now left.
Qed.

Lemma bounded_history d n w a :
  bounded d n -> Run next result n w a -> length w <= S d.
Proof.
  intros B R. revert d B. induction R as [n E|n ns c t a E I R IH]; intros d B.
  - simpl. lia.
  - rewrite bounded_unfold, E in B. destruct ns; [contradiction|].
    destruct d as [|k]; [contradiction|].
    specialize (IH k (B c I)). simpl. lia.
Qed.

Definition finite (j : @Job N) := bounded (remaining j) (current j).

Lemma sealed_finite j :
  (forall u, seal next result j <> Open u) -> finite j.
Proof.
  unfold finite, seal. rewrite bounded_unfold.
  destruct (next (current j)); [intro H; now exfalso; apply (H j)|trivial].
Qed.

Theorem closed_progress fuel spare q :
  complete (schedule next result fuel spare q) -> forall j, In j q -> finite j.
Proof.
  revert spare q. induction fuel as [|k IH]; intros spare q H j I.
  - exfalso. apply (H j). simpl. now apply in_map.
  - destruct q as [|h q]; [contradiction|].
    cbn [schedule] in H.
    assert (SIMPLE : complete (seal next result h :: schedule next result k spare q) ->
                   finite j).
    { intro F. destruct I as [<-|I].
      - apply sealed_finite. intros u E. apply (F u). now left.
      - apply (IH spare q); [intros u R; apply (F u); now right|assumption]. }
    destruct (next (current h)) as [[|c cs]|] eqn:E; try now apply SIMPLE.
    destruct (remaining h) as [|d] eqn:D; [now apply SIMPLE|].
    assert (SPLIT : (forall x, In x q -> finite x) ->
                    (forall x, In x (spawn h (c :: cs)) -> finite x) -> finite j).
    { intros T U. destruct I as [<-|I]; [|now apply T].
      unfold finite. rewrite D, bounded_unfold, E. intros x X.
      specialize (U (child h x) (in_map _ _ _ X)).
      unfold finite in U. simpl in U. now rewrite D in U. }
    destruct (length cs <=? spare).
    + apply SPLIT; intros x X; eapply IH; [exact H| |exact H|];
        apply in_or_app; auto.
    + apply SPLIT.
      * apply (IH 0 q). intros u U. apply (H u). apply in_or_app. auto.
      * intros x X. apply sealed_finite. intros u U. apply (H u).
        apply in_or_app. left. rewrite <- U. now apply in_map.
Qed.

Corollary closed_nonempty fuel spare d n :
  complete (schedule next result fuel spare [job d [] n]) ->
  exists w a, In (Known w a) (schedule next result fuel spare [job d [] n]).
Proof.
  intro C.
  assert (bounded d n) as B by (exact (closed_progress _ _ _ C _ (or_introl eq_refl))).
  destruct (@bounded_has_run d n B) as [w [a R]]. exists w, a.
  apply (closed_exact next result w a fuel spare d n C). exact R.
Qed.
End Progress.
