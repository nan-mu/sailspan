From Stdlib Require Import Bool List.
From Sailspan Require Import BehaviorComparison BehaviorDecision.
Import ListNotations.

Section Replay.
Context {X O : Type} {C : X -> bool}.
Variable eqO : forall a b : O, {a = b} + {a <> b}.

Definition contains (xs : list O) (o : O) :=
  if in_dec eqO o xs then true else false.

Lemma contains_spec xs o : contains xs o = true <-> In o xs.
Proof. unfold contains. destruct (in_dec eqO o xs); intuition discriminate. Qed.

Definition agrees xs ys := forallb (contains ys) xs && forallb (contains xs) ys.

Lemma agrees_spec xs ys :
  agrees xs ys = true <-> forall o, In o xs <-> In o ys.
Proof.
  unfold agrees. rewrite andb_true_iff, !forallb_forall. split.
  - intros [Hl Hr] o. split; intro H; apply contains_spec; auto.
  - intro H. split; intros o Hin; apply contains_spec; now apply H.
Qed.

(* Check an oriented report independently of the solver. A witness is local
   to one input. Its opposing list can be reordered or contain duplicates,
   but may neither omit a possibility nor include a fabricated one. *)
Definition replay (P Q : program X O) (s t : summary X O)
    (cs : option (certificate C P s)) (ct : option (certificate C Q t)) x o ys :=
  match cs, ct, obstruction s x, obstruction t x with
  | Some _, Some _, None, None =>
      C x && contains (outputs s x) o && negb (contains (outputs t x) o) &&
      agrees ys (outputs t x)
  | _, _, _, _ => false
  end.

Theorem replay_spec P Q s t cs ct x o ys :
  replay P Q s t cs ct x o ys = true <->
  cs <> None /\ ct <> None /\ obstruction s x = None /\ obstruction t x = None /\
  witness C P Q x o ys.
Proof.
  unfold replay. destruct cs as [hs|], ct as [ht|]; try solve [intuition congruence].
  destruct (obstruction s x) eqn:Hs, (obstruction t x) eqn:Ht;
    try solve [intuition congruence].
  rewrite !andb_true_iff, negb_true_iff, <- not_true_iff_false,
    !contains_spec, agrees_spec. unfold witness.
  split.
  - intros (((Hx & Hin) & Hout) & He).
    apply (exact_member _ _ _ hs x Hx Hs) in Hin.
    rewrite (exact_member _ _ _ ht x Hx Ht) in Hout.
    assert (Hys : ys <> []).
    { intro E. subst ys. apply clear_iff in Ht. destruct Ht as [_ Hne].
      destruct (outputs t x) as [|y rest]; [contradiction|].
      apply (proj2 (He y)). now left. }
    repeat split; try discriminate; try assumption.
    + intro H. apply (exact_member _ _ _ ht x Hx Ht). now apply He.
    + intro H. apply He. now apply (exact_member _ _ _ ht x Hx Ht).
  - intros (_ & _ & _ & _ & Hx & Hp & Hq & _ & Hall).
    rewrite (exact_member _ _ _ hs x Hx Hs), (exact_member _ _ _ ht x Hx Ht).
    split; [auto|]. intro y. now rewrite (exact_member _ _ _ ht x Hx Ht).
Qed.

Theorem different_replays (solve : backend C) P Q s t cs ct d x o ys :
  decide solve eqO P Q s t cs ct = Different d x o ys ->
  match d with
  | Left => replay P Q s t cs ct x o ys
  | Right => replay Q P t s ct cs x o ys
  end = true.
Proof.
  intro H. pose proof (decide_sound solve eqO P Q s t cs ct) as Hv.
  rewrite H in Hv. destruct Hv as [(_ & Hs & Ht & Hl & Hr) Hw].
  destruct d; apply replay_spec; simpl in Hw; pose proof (proj1 Hw) as Hx;
    specialize (Hs x Hx); specialize (Ht x Hx); tauto.
Qed.
End Replay.

Print Assumptions replay_spec.
Print Assumptions different_replays.
