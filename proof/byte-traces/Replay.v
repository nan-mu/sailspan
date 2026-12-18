From Stdlib Require Import List.
From ByteTraces Require Import Projections Observations Arrays.
Import ListNotations.

Section Lifting.
Context {S : Type} (step : S -> event -> S -> Prop).

Fixpoint replay (s : S) (w : list event) (t : S) : Prop :=
  match w with
  | [] => s = t
  | e :: tail => exists r, step s e r /\ replay r tail t
  end.

(** For a richer state this is a proof obligation on the whole step. *)
Definition square_law :=
  forall s a r b t, disjoint a b ->
    step s (Commit a) r -> step r (Commit b) t ->
    exists z, step s (Commit b) z /\ step z (Commit a) t.

Lemma replay_app s u v t :
  replay s (u ++ v) t <-> exists r, replay s u r /\ replay r v t.
Proof.
  revert s. induction u as [|e u IH]; intro s; simpl.
  - split; [eauto|intros [r [-> H]]; exact H].
  - split.
    + intros [r [A R]]. apply IH in R as [z [U V]]. eauto.
    + intros [z [[r [A U]] V]]. exists r. split; [exact A|apply IH; eauto].
Qed.

Lemma replay_swaps : square_law -> forall u v, swaps independent u v ->
  forall s t, replay s u t -> replay s v t.
Proof.
  intros L u v H. induction H as [|pre [a|] [b|] post v D _ IH];
    intros s t R; try contradiction; auto.
  apply replay_app in R as [p [P [r [A [z [B T]]]]]].
  destruct (L _ _ _ _ _ D A B) as [y [Y X]].
  apply IH, replay_app. exists p. split; [exact P|].
  simpl. exists y. split; [exact Y|]. now exists z.
Qed.

Theorem replay_iff u v : square_law -> same_views u v ->
  forall s t, replay s u t <-> replay s v t.
Proof.
  intros L V s t. split; apply replay_swaps; auto; apply behavior_iff; auto.
  intro q. symmetry. apply V.
Qed.
End Lifting.

Section Packets.
Context {E : Type}.

Inductive state :=
| Live (m : heap) (env : E)
| Halted (m : heap) (env : E) (tag : nat) (why : boundary).

Definition finish tag detail m env :=
  match detail with
  | Return _ | Fault _ _ _ => Halted m env tag detail
  | _ => Live m env
  end.

Definition stopped s := match s with Live _ _ => False | Halted _ _ _ _ => True end.

(** One shared relation can validate labels, change packets and external
    state, and choose nondeterministic helper, map and fault outcomes. *)
Definition contract := nat -> boundary -> heap -> E -> heap -> E -> Prop.
Variable external : contract.

Inductive step : state -> event -> state -> Prop :=
| packet_step m env a n :
    run a m = Some n -> step (Live m env) (Commit a) (Live n env)
| barrier_step m env tag d n env' :
    external tag d m env n env' ->
    step (Live m env) (Barrier tag d) (finish tag d n env').

Theorem packet_square : square_law step.
Proof.
  intros s a r b t D A B. inversion A; subst. inversion B; subst.
  destruct (square a b _ _ _ D ltac:(eassumption) ltac:(eassumption)) as [z [X Y]].
  eauto using packet_step.
Qed.

Lemma halted_final s w t : stopped s -> replay step s w t -> w = [] /\ t = s.
Proof.
  destruct s, w; simpl; try contradiction; auto.
  intros _ [r [H _]]. inversion H.
Qed.

Definition behavior s w obs t :=
  replay step s w t /\ stopped t /\ same_views w obs.

Theorem preserves_behavior u v : check u v = true ->
  forall s obs t, behavior s u obs t <-> behavior s v obs t.
Proof.
  rewrite check_views. intros H s obs t. unfold behavior.
  rewrite (replay_iff step u v packet_square H). unfold same_views.
  split; intros [R [F V]]; repeat split; auto; intro q; specialize (H q);
    specialize (V q); congruence.
Qed.

(** One feasible completed path suffices for the converse. *)
Theorem complete_iff s u v : (exists t, replay step s u t /\ stopped t) ->
  (check u v = true <-> forall obs t, behavior s u obs t <-> behavior s v obs t).
Proof.
  intros [t [R F]]. split; [intros H; apply preserves_behavior, H|].
  intro B. assert (U : behavior s u u t) by (repeat split; auto; intro; reflexivity).
  apply (B u t) in U as [_ [_ V]]. apply check_views. intro q. symmetry. apply V.
Qed.

(** Compare sets at a common input. A single path must witness both the
    observed order and the full terminal state. *)
Definition outcome (paths : list event -> Prop) s obs t :=
  exists w, paths w /\ behavior s w obs t.

Theorem refinement_iff (P Q : list event -> Prop) s :
  (forall obs t, outcome P s obs t -> outcome Q s obs t) <->
  (forall u t, P u -> replay step s u t -> stopped t ->
     exists v, Q v /\ check u v = true).
Proof.
  split.
  - intros H u t U R F.
    assert (O : outcome P s u t).
    { exists u. repeat split; auto. }
    destruct (H _ _ O) as [v [V [_ [_ M]]]].
    exists v. split; auto. apply check_views. intro q. symmetry. apply M.
  - intros H obs t [u [U B]]. destruct B as [R [F M]].
    destruct (H _ _ U R F) as [v [V C]]. exists v. split; auto.
    apply (preserves_behavior _ _ C). now repeat split.
Qed.
End Packets.
