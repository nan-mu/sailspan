(** The external relation may be nondeterministic and may modify memory
    and the environment. A fault or return always ends the execution. *)
From Stdlib Require Import List Bool.
From Sailspan.commutation Require Import Traces Memory Events.
Import ListNotations.

Section Semantics.
Context {E : Type}.

Inductive state :=
| Live (m : memory) (env : E)
| Halted (m : memory) (env : E) (reason : boundary).

Definition finish b m e :=
  match b with
  | Helper _ _ _ _ _ _ | Environment _ _ => Live m e
  | Fault _ _ _ | Return _ => Halted m e b
  end.

Definition stopped s :=
  match s with Live _ _ => False | Halted _ _ _ => True end.

Definition contract := nat -> boundary -> memory -> E -> memory -> E -> Prop.
Variable external : contract.

Inductive step : state -> event -> state -> Prop :=
| local m e tag a n :
    matches (reads a) m -> committed (writes a) m n ->
    step (Live m e) (Transfer tag a) (Live n e)
| boundary_step m e tag b n f :
    external tag b m e n f ->
    step (Live m e) (Barrier tag b) (finish b n f).

Inductive replay : state -> list event -> state -> Prop :=
| idle s : replay s [] s
| more s x t xs u : step s x t -> replay t xs u -> replay s (x :: xs) u.

Lemma replay_cons s x xs u :
  replay s (x :: xs) u <-> exists t, step s x t /\ replay t xs u.
Proof.
  split; [inversion 1; subst; eauto|intros [t [H R]]; eauto using more].
Qed.

Lemma stopped_final s w t : stopped s -> replay s w t -> w = [] /\ t = s.
Proof.
  intros F R. inversion R; subst; auto.
  match goal with H : step _ _ _ |- _ => inversion H; subst; contradiction end.
Qed.

Lemma access_diamond a b m n f :
  clear_of a b = true -> clear_of b a = true ->
  matches (reads a) m -> committed (writes a) m n ->
  matches (reads b) n -> committed (writes b) n f ->
  matches (reads b) m /\ matches (reads a) (update (writes b) m) /\
  committed (writes a) (update (writes b) m) f.
Proof.
  unfold clear_of. rewrite !andb_true_iff.
  intros [AB W] [BA _] A X B Y.
  split; [apply (proj2 (reads_frame _ _ _ _ AB X)), B|]. split.
  - apply (proj1 (reads_frame _ _ m _ BA (fun q => eq_refl))), A.
  - eapply write_diamond; eauto.
Qed.

Theorem step_diamond p s x t y u :
  independent p x y = true -> step s x t -> step t y u ->
  exists r, step s y r /\ step r x u.
Proof.
  unfold independent. destruct (event_dec x y); [discriminate|].
  destruct x as [i a|], y as [j b|]; try discriminate.
  rewrite !andb_true_iff. intros [_ [AB BA]] X Y.
  inversion X; subst. inversion Y; subst.
  destruct (access_diamond a b _ _ _ AB BA ltac:(eassumption)
              ltac:(eassumption) ltac:(eassumption) ltac:(eassumption))
    as [B [A W]].
  eexists. split; [eapply local; [exact B|intro q; reflexivity]|].
  now apply local.
Qed.

Lemma replay_swaps p v w : swaps (independent p) v w ->
  forall s t, replay s v t -> replay s w t.
Proof.
  induction 1 as [v|x v w _ IH|x y w D|v r w _ I _ J]; intros s t H; auto.
  - apply replay_cons in H as [r [X R]]. eapply more; eauto.
  - apply replay_cons in H as [r [X R]]. apply replay_cons in R as [q [Y T]].
    destruct (step_diamond p _ _ _ _ _ D X Y) as [z [U V]].
    eauto using more.
Qed.

(** Exact endpoints, including all internal bytes and the same shared
    environment. No extensionality axiom for function-valued stores. *)
Theorem compare_replay p v w : compare_trace p v w = true ->
  forall s t, replay s v t <-> replay s w t.
Proof.
  rewrite compare_swaps. intros H s t. split; apply (replay_swaps p); auto.
  apply swaps_sym; auto using independent_sym.
Qed.
End Semantics.
