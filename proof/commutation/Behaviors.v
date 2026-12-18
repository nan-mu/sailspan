(** A finite family contains whole words at ONE common input. A duplicate
    word contributes the same behavior again. Repeated events within a word
    are significant. The state and the observations share one witness. *)
From Stdlib Require Import List Bool.
From Sailspan.commutation Require Import Traces Events Replay.
Import ListNotations.

Definition family := list (list event).

Definition included p (xs ys : family) :=
  forallb (fun x => existsb (compare_trace p x) ys) xs.

Definition compare_family p xs ys := included p xs ys && included p ys xs.

Lemma included_spec p xs ys : included p xs ys = true <->
  forall x, In x xs -> exists y, In y ys /\ swaps (independent p) x y.
Proof.
  unfold included. rewrite forallb_forall. split.
  - intros H x X. specialize (H x X). apply existsb_exists in H as [y [Y C]].
    exists y. now rewrite <- compare_swaps.
  - intros H x X. destruct (H x X) as [y [Y S]]. apply existsb_exists.
    exists y. now rewrite compare_swaps.
Qed.

Section Joint.
Context {E : Type} (external : @contract E) (p : policy) (initial : @state E).

Definition behavior (xs : family) (observed : list event) (final : @state E) :=
  exists x, In x xs /\ replay external initial x final /\ stopped final /\
            swaps (independent p) x observed.

Definition feasible (xs : family) :=
  forall x, In x xs -> exists t, replay external initial x t /\ stopped t.

Lemma included_sound xs ys : included p xs ys = true ->
  forall w t, behavior xs w t -> behavior ys w t.
Proof.
  rewrite included_spec. intros H w t [x [X [R [T S]]]].
  destruct (H x X) as [y [Y M]]. exists y. split; auto. split.
  - eapply replay_swaps; eauto.
  - split; auto. eapply chain; [apply swaps_sym; eauto using independent_sym|exact S].
Qed.

Theorem family_sound xs ys : compare_family p xs ys = true ->
  forall w t, behavior xs w t <-> behavior ys w t.
Proof.
  unfold compare_family. rewrite andb_true_iff. intros [X Y] w t.
  split; now apply included_sound.
Qed.

Lemma included_complete xs ys : feasible xs ->
  (forall w t, behavior xs w t -> behavior ys w t) ->
  included p xs ys = true.
Proof.
  intros F H. apply included_spec. intros x X.
  destruct (F x X) as [t [R T]].
  assert (B : behavior xs x t) by (exists x; auto using unchanged).
  destruct (H x t B) as [y [Y [_ [_ S]]]].
  exists y. split; auto. apply swaps_sym; auto using independent_sym.
Qed.

Theorem family_exact xs ys : feasible xs -> feasible ys ->
  (compare_family p xs ys = true <->
   forall w t, behavior xs w t <-> behavior ys w t).
Proof.
  intros X Y. split; [apply family_sound|]. intro H.
  unfold compare_family. apply andb_true_iff. split; apply included_complete;
    auto; intros w t; apply H.
Qed.
End Joint.
