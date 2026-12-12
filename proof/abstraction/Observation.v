From Stdlib Require Import List Arith Lia.
From Sailspan.abstraction Require Import Execution Locals.
Import ListNotations.

Record candidate (K : signature) := Candidate {
  enabled : input K -> frame K -> bool;
  payload : input K -> frame K -> observation K
}.
Arguments Candidate {K}.
Arguments enabled {K}.
Arguments payload {K}.

Section Events.
Context {K : signature} (C : contract K) (R : relation K)
   (bank : site K -> list (candidate K)) (x : input K).

Definition active f :=
  filter (fun c => enabled c x f) (bank (origin f)).

Definition events (h : list (frame K)) :=
  flat_map (fun f => map (fun c => payload c x f) (active f)) h.

(* Candidate guards are interpreted at the step that makes the event
   known. A later fault or a lookup result cannot restrict an earlier
   request. Each atomic step emits at most one logical observation. *)
Record faithful := {
  valid_event : forall f, R x f -> forall c,
    In c (bank (origin f)) -> enabled c x f = true ->
    observe C x f = Some (payload c x f);
  covers_event : forall f, R x f -> forall o,
    observe C x f = Some o -> exists c,
      In c (bank (origin f)) /\ enabled c x f = true;
  exclusive : forall f, R x f -> length (active f) <= 1
}.

Variable V : faithful.

Lemma event_exact f (Hf : R x f) :
  map (fun c => payload c x f) (active f) =
  match observe C x f with Some o => [o] | None => [] end.
Proof.
  pose proof (exclusive V f Hf) as Hn.
  destruct (active f) as [|c cs] eqn:Ha.
  - simpl. destruct (observe C x f) as [o|] eqn:Ho; [|reflexivity].
    destruct (covers_event V f Hf o Ho) as (c & Hin & He).
    assert (H : In c (active f)).
    { unfold active. apply filter_In. auto. }
    rewrite Ha in H. contradiction.
  - assert (Hin : In c (active f)) by (rewrite Ha; now left).
    unfold active in Hin. apply filter_In in Hin as [Hin He].
    rewrite (valid_event V _ Hf c Hin He).
    destruct cs; [reflexivity|simpl in Hn; lia].
Qed.

Theorem observation_exact s h t :
  run R x s h t -> events h = trace C x h.
Proof.
  intros H. induction H; [reflexivity|].
  change (map (fun c => payload c x f) (active f) ++ events h = trace C x (f :: h)).
  rewrite (event_exact f H), IHrun. simpl. destruct (observe C x f); reflexivity.
Qed.

Theorem observations_at_prefix h suffix t :
  exec C R x (h ++ suffix) t -> events h = trace C x h /\
  trace C x (h ++ suffix) = events h ++ events suffix.
Proof.
  intros (s & Hs & H). apply run_append in H as (m & Hp & Ht).
  now rewrite trace_append, (observation_exact _ _ _ Hp), (observation_exact _ _ _ Ht).
Qed.

(* Deleting the contribution of a private action in the observation
   sequence does not delete that action from the execution. *)
Lemma silent_observation h f suffix :
  observe C x f = None ->
  trace C x (h ++ f :: suffix) = trace C x h ++ trace C x suffix.
Proof. intros H. rewrite trace_append. simpl. now rewrite H. Qed.
End Events.

Section Compiled.
Context {K : signature} {L V W D : Type}
  (fetch : store K -> L -> V) (commit : store K -> D -> store K)
  (default : V) (C : contract K) (P : @program K L V W D)
  (bank : site K -> list (candidate K)) (x : input K).
Let E := interpret fetch commit default (compile P).
Let N := native fetch commit P.

(* This result allows the extracted observations to use independent
   guards and payloads. The interface obligations are atom-local. *)
Theorem extracted_observations (ok : faithful C N bank x) os answer d :
  (exists h, row C E x h (State (Stopped answer) d) /\ events bank x h = os) <->
  behavior C N x os answer d.
Proof.
  split; intros (h & Hr & He); exists h.
  - apply paths_exact in Hr. split; [exact Hr|].
    destruct Hr as (s & _ & Hrun).
    now rewrite <- (observation_exact C N bank x ok _ _ _ Hrun).
  - split; [now apply paths_exact|]. destruct Hr as (s & _ & Hrun).
    now rewrite (observation_exact C N bank x ok _ _ _ Hrun).
Qed.
End Compiled.

Print Assumptions observation_exact.
Print Assumptions observations_at_prefix.
Print Assumptions silent_observation.
Print Assumptions extracted_observations.
