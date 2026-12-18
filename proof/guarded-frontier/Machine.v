(** Composition with an independent execution relation. A node is a
    full configuration, including earlier choices that can affect later
    steps. The directory and the decision to specialize can vary by node. *)
From Stdlib Require Import List PeanoNat Bool.
From Sailspan.frontier Require Import Frontier Progress Resources.
Import ListNotations.
Set Implicit Arguments.

Section Machine.
Context {N A : Type}.
Variable active : N -> bool.
Variable pc cpu : N -> nat.
Variable step : N -> nat -> nat -> N -> Prop.
Variable result : N -> A.

Inductive Exec : N -> list N -> A -> Prop :=
| done n : active n = false -> Exec n [n] (result n)
| advance n c w a :
    active n = true -> step n (pc n) (cpu n) c ->
    Exec c w a -> Exec n (n::w) a.

Variable targets : N -> list nat.
Variable agrees : N -> nat -> bool.
Variable expand : N -> nat -> list N.
Definition enabled n d :=
  if in_dec Nat.eq_dec d (targets n) then agrees n d else false.
Definition next n :=
  if active n then
    Some (if enabled n (pc n) then expand n (pc n) else [])
  else None.

Hypothesis check_cpu :
  forall n, active n = true -> enabled n (pc n) = true -> cpu n = pc n.
Hypothesis local_step :
  forall n d, active n = true -> enabled n d = true -> pc n = d ->
    forall c, In c (expand n d) <-> step n d d c.

Lemma exit_rule n :
  next n = None ->
  forall w a, Exec n w a <-> w = [n] /\ a = result n.
Proof.
  unfold next. destruct (active n) eqn:E; [discriminate|].
  intros _ w a. split.
  - intro R. inversion R; subst; try congruence. auto.
  - intros [-> ->]. now constructor.
Qed.

Lemma step_rule n h rest :
  next n = Some (h::rest) -> forall w a,
  Exec n w a <-> exists c tail, In c (h::rest) /\ Exec c tail a /\ w = n :: tail.
Proof.
  unfold next. destruct (active n) eqn:E; [|discriminate].
  destruct (enabled n (pc n)) eqn:B; [|discriminate].
  intro H. injection H as D.
  assert (cpu n = pc n) as P.
  { now apply check_cpu. }
  intros w a. split.
  - intro R. inversion R as [|n' c tail b T S U]; subst; try congruence.
    exists c, tail. split; [|auto]. rewrite <- D.
    apply (@local_step n _ E B eq_refl c). now rewrite P in S.
  - intros [c [tail [I [U ->]]]]. apply advance with (c:=c); auto.
    rewrite P. apply (@local_step n _ E B eq_refl c). now rewrite D.
Qed.

Theorem machine_sound fuel spare d n w a :
  In (Known w a) (schedule next result fuel spare [job d [] n]) -> Exec n w a.
Proof. eapply confirmed_sound; [exact exit_rule|exact step_rule]. Qed.

(** Some feasible histories can remain beyond the frontier. The open
    item must retain the exact prefix and the same continuation state. *)
Theorem machine_accounted fuel spare d n w a :
  let es := schedule next result fuel spare [job d [] n] in
    Exec n w a ->
      In (Known w a) es \/
        exists j tail, In (Open j) es /\ Exec (current j) tail a /\ w = prefix j ++ tail.
Proof.
  intros es R.
  assert (covered Exec w a es) as H.
  { unfold es. apply (@schedule_exact N A next result Exec exit_rule step_rule).
    exists (job d [] n). split; [now left|now exists w]. }
  destruct H as [[t b|j] [I V]].
  - simpl in V. destruct V as [-> ->]. auto.
  - destruct V as [t [U W]]. right. now exists j, t.
Qed.

Theorem machine_exact fuel spare d n :
  let es := schedule next result fuel spare [job d [] n] in
    complete es ->
      (exists w a, In (Known w a) es) /\
      forall w a, In (Known w a) es <-> Exec n w a.
Proof.
  intros es C. split.
  - unfold es. now apply closed_nonempty.
  - intros w a. unfold es.
    now apply (@closed_by_steps N A next result Exec exit_rule step_rule).
Qed.

(** No budget or scheduler can silently drop a live uncovered address. *)
Lemma uncovered_open fuel spare d n :
  active n = true -> ~In (pc n) (targets n) ->
  In (Open (job d [] n)) (schedule next result fuel spare [job d [] n]).
Proof.
  intros L O. destruct fuel as [|k]; [now left|].
  assert (next n = Some []) as E.
  { unfold next, enabled. rewrite L. destruct (in_dec _ _ _); [contradiction|reflexivity]. }
  cbn [schedule]. unfold seal. cbn [current]. rewrite E. now left.
Qed.
Lemma terminal_recorded n d fuel spare :
  active n = false ->
  schedule next result (S fuel) spare [job d [] n] = [Known [n] (result n)].
Proof.
  intro H. assert (next n = None) as E by (unfold next; now rewrite H).
  cbn [schedule]. unfold seal. cbn [current prefix]. rewrite E.
  now destruct fuel.
Qed.

(** This condition uses the original step relation. There is no
    occurrence of [schedule], [Run], or [expand] in the condition. *)
Fixpoint resolved (d : nat) (n : N) : Prop :=
  if active n then
    match d with
    | 0 => False
    | S k => enabled n (pc n) = true /\
        (exists c, step n (pc n) (cpu n) c) /\
        (forall c, step n (pc n) (cpu n) c -> resolved k c)
    end
  else True.

Lemma resolved_bounded d n : resolved d n -> bounded next d n.
Proof.
  revert n. induction d as [|d IH]; intros n R; rewrite bounded_unfold;
    cbn [resolved] in R; unfold next at 1; destruct (active n) eqn:L;
    try contradiction; try exact I.
  destruct R as [B [[c T] F]]. rewrite B.
  pose proof (@check_cpu n L B) as P. rewrite P in F, T.
  pose proof (@local_step n _ L B eq_refl) as Q.
  apply Q in T. destruct (expand n (pc n)) as [|h cs]; [contradiction|].
  intros x X. apply IH, F. now apply Q.
Qed.

Theorem resolved_complete n d fuel spare :
  resolved d n -> cost next false d n <= fuel -> cost next true d n <= spare ->
  let es := schedule next result fuel spare [job d [] n] in
  complete es /\ (exists w a, In (Known w a) es) /\
      forall w a, In (Known w a) es <-> Exec n w a.
Proof.
  intros R W P es. pose proof (@finite_complete N A next result n d fuel spare
    (resolved_bounded d n R) W P) as [C _].
  split; [exact C|now apply machine_exact].
Qed.
End Machine.
