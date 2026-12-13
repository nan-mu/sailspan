(** A depth bound is a limit of the analysis. It is not a value visible
    to an executed instruction. A machine with a real counter would need
    that counter in its own input and output tuples. *)
From Sailspan.replay Require Export Runs.
Import ListNotations.
Set Implicit Arguments.

Definition closed {V E} (xs : list (result V E)) :=
  forall d b, ~In (Open d b) xs.

Section Depth.
Context {V E : Type} (M : semantics V E) (default : V) (P : program).
Variables (demand : visit V E -> profile) (offer : visit V E -> option proposal).

Local Abbreviation out := (selected M default P demand offer).

(** Progress on every branch, with a common finite height. An explicit
    machine fault counts as an outcome, an empty family does not. *)
Fixpoint settles (n : nat) (a : visit V E) : Prop :=
  match n with
  | 0 => False
  | S k =>
    (exists r, fires M default P a r) /\
    forall r j, fires M default P a r -> destination r = Resume j ->
      settles k (arrive a r j)
  end.

Lemma closed_step (plan : visit V E -> allowance) n a c :
  closed (spread (explore plan n out) a c (out a)) ->
  (exists r, fires M default P a r) /\
  forall r j, fires M default P a r -> destination r = Resume j ->
    closed (explore plan n out (arrive a r j)).
Proof.
  intros H. split.
  - destruct (out a) as [|r rs] eqn:O.
    + exfalso. apply (H Stalled a). now left.
    + exists r. apply (selected_spec M default P demand offer). rewrite O. now left.
  - intros r j R D d b B.
    assert (Y : In r (out a)) by (now apply selected_spec).
    pose proof (included (explore plan n out) a c (out a) r Y) as I.
    unfold follow in I. rewrite D in I.
    destruct (permit c (length (out a))).
    + apply (H d b). now apply I.
    + apply (H Capacity (arrive a r j)). apply I. now left.
Qed.

Theorem closed_settles (plan : visit V E -> allowance) n a :
  closed (explore plan n out a) -> settles n a.
Proof.
  induction n as [|n IH] in a |- *.
  - intro H. apply (H Steps a). now left.
  - cbn [explore settles]. destruct (plan a) as [|[|k]|]; intro H.
    + exfalso. apply (H Solver a). now left.
    + exfalso. apply (H Capacity a). now left.
    + destruct (closed_step _ _ _ _ H) as [R A].
      split; [exact R|]. intros r j F D. apply IH. now apply A.
    + destruct (closed_step _ _ _ _ H) as [R A].
      split; [exact R|]. intros r j F D. apply IH. now apply A.
Qed.

Theorem unrestricted_closed n a :
  closed (explore (fun _ => All) n out a) <-> settles n a.
Proof.
  split; [apply closed_settles|]. induction n as [|n IH] in a |- *; [contradiction|].
  intros [[u U] A] d b. cbn [explore]. unfold spread.
  assert (Y : In u (out a)) by (now apply selected_spec).
  destruct (Nat.eqb (length (out a)) 0) eqn:Z.
  - destruct (out a); [contradiction|discriminate].
  - intro H. apply in_flat_map in H as [r [R F]].
    unfold follow in F. destruct (destination r) as [j|t] eqn:D.
    + apply (IH (arrive a r j) (A r j (proj1 (selected_spec _ _ _ _ _ _ _) R) D) d b).
      exact F.
    + destruct F as [F|F]; [discriminate|contradiction].
Qed.

Theorem enough_depth a n t h :
  finishes M default P a n t h ->
  forall fuel, n <= fuel -> In (Ended t h) (explore (fun _ => All) fuel out a).
Proof.
  intro F. induction F as [a r t R D|a r j n t h R D F IH];
    intros [|k] B; try solve [inversion B].
  - apply (included (explore (fun _ => All) k out) a All (out a) r).
    + now apply selected_spec.
    + unfold follow. rewrite D. now left.
  - apply (included (explore (fun _ => All) k out) a All (out a) r).
    + now apply selected_spec.
    + unfold follow. rewrite D. now apply IH, Nat.succ_le_mono.
Qed.

(** The union over depths is exact for finite behaviors. *)
Theorem all_finite a t h :
  behavior M default P a t h <->
  exists fuel, In (Ended t h) (explore (fun _ => All) fuel out a).
Proof.
  split.
  - intros [n N]. exists n. now apply (enough_depth N).
  - intros [fuel F]. eapply finite_sound. exact F.
Qed.

Lemma at_least_one (plan : visit V E -> allowance) fuel a :
  exists z, In z (explore plan fuel out a).
Proof.
  induction fuel as [|n IH] in a |- *.
  - eexists. now left.
  - assert (exists_child : forall c, exists z,
               In z (spread (explore plan n out) a c (out a))).
    { intro c. destruct (out a) as [|r rs].
      - eexists. now left.
      - assert (I := included (explore plan n out) a c (r::rs) r (or_introl eq_refl)).
        unfold follow in I. destruct (destination r) as [j|t].
        + destruct (permit c (length (r::rs))).
          * destruct (IH (arrive a r j)) as [z Z]. exists z. now apply I.
          * eexists. apply I. now left.
        + eexists. apply I. now left. }
    cbn [explore]. destruct (plan a) as [|[|k]|]; auto; eexists; now left.
Qed.

Theorem closed_nonempty (plan : visit V E -> allowance) fuel a :
  closed (explore plan fuel out a) -> exists t h, behavior M default P a t h.
Proof.
  intro C. destruct (at_least_one plan fuel a) as [[t h|d b] H].
  - exists t,h. eapply finite_sound. exact H.
  - exfalso. exact (C d b H).
Qed.
End Depth.
