From Stdlib Require Import List.
Import ListNotations.

Record signature := {
  input : Type;
  source : Type;
  direction : Type;
  event : Type;
  store : Type;
  environment : Type;
  aliases : Type;
  witness : Type
}.

Section Types.
Context (S : signature).

Record state := State {
  data : store S;
  world : environment S;
  bindings : aliases S
}.
Record point := Point { pc : source S; current : state }.
Record edge := Edge { arm : direction S; target : source S }.
Definition word := list edge.
Definition trace := list (event S).

Record machine := {
  entry : input S -> point -> Prop;
  transition : input S -> point -> edge -> witness S -> trace -> state -> Prop;
  terminal : input S -> point -> Prop
}.

(* A reference to a nonempty history. Its final edge names the cut. *)
Record arrival := Via { stem : word; incoming : edge }.
Record prefix := Prefix {
  original : input S;
  before : point;
  earlier : trace;
  emitted : trace;
  boundary : state
}.
End Types.

Arguments State {S}.
Arguments Point {S}.
Arguments Edge {S}.
Arguments Via {S}.
Arguments Prefix {S}.
Arguments data {S}.
Arguments world {S}.
Arguments bindings {S}.
Arguments pc {S}.
Arguments current {S}.
Arguments arm {S}.
Arguments target {S}.
Arguments entry {S}.
Arguments transition {S}.
Arguments terminal {S}.
Arguments stem {S}.
Arguments incoming {S}.
Arguments original {S}.
Arguments before {S}.
Arguments earlier {S}.
Arguments emitted {S}.
Arguments boundary {S}.

Section Execution.
Context {S : signature} (M : machine S).

(* The witness is fresh at each step. Project only after checking the
   entire tuple, including all observable effects and the next state. *)
Definition step x p e t q :=
  pc q = target e /\ exists l, transition M x p e l t (current q).

Inductive run (x : input S) : point S -> word S -> trace S -> point S -> Prop :=
| stop p : run x p [] [] p
| move p e t q w u r :
    step x p e t q -> run x q w u r -> run x p (e :: w) (t ++ u) r.

Lemma run_cons x p e w t r :
  run x p (e :: w) t r <->
  exists q u v, step x p e u q /\ run x q w v r /\ t = u ++ v.
Proof.
  split.
  - intros H. inversion H; subst. eauto 8.
  - intros (q & u & v & H & R & ->). econstructor; eauto.
Qed.

Lemma run_app x p a b t r :
  run x p (a ++ b) t r <->
  exists q u v, run x p a u q /\ run x q b v r /\ t = u ++ v.
Proof.
  revert p t. induction a as [|e a IH]; intros p t; simpl.
  - split.
    + intros R. exists p, [], t. auto using stop.
    + intros (q & u & v & H & R & ->). inversion H; subst. exact R.
  - rewrite run_cons. split.
    + intros (q & u & v & H & R & ->).
      apply IH in R as (m & i & j & A & B & ->).
      exists m, (u ++ i), j. repeat split; eauto using move, app_assoc.
    + intros (m & i & j & A & B & ->).
      apply run_cons in A as (q & u & v & H & R & ->).
      exists q, u, (v ++ j). split; [assumption|].
      split; [apply IH; eauto 8|now rewrite app_assoc].
Qed.

Definition reaches x w t q :=
  exists p, entry M x p /\ run x p w t q.

Definition site (a : arrival S) := target (incoming a).
Definition cut (a : arrival S) (b : prefix S) := Point (site a) (boundary b).
Definition arrives (a : arrival S) (b : prefix S) :=
  reaches (original b) (stem a) (earlier b) (before b) /\
  step (original b) (before b) (incoming a) (emitted b) (cut a b).

(* The reference semantics keeps both parts of the observation, the
   predecessor, the cut state and the final point in the same answer. *)
Definition direct a b w u q :=
  arrives a b /\ run (original b) (cut a b) w u q.

Theorem split_execution a w x t q :
  reaches x (stem a ++ incoming a :: w) t q <->
  exists b u, direct a b w u q /\ original b = x /\
              t = earlier b ++ (emitted b ++ u).
Proof.
  split.
  - intros (p & E & R). apply run_app in R as (m & i & j & A & B & ->).
    apply run_cons in B as ([n s] & d & u & [H L] & R & ->).
    simpl in H. subst n. exists (Prefix x m i d s), u.
    unfold direct, arrives, reaches, step, cut, site. simpl. eauto 10.
  - intros (b & u & [[[p [E A]] H] R] & <- & ->).
    exists p. split; [assumption|]. apply run_app.
    exists (before b), (earlier b), (emitted b ++ u).
    split; [assumption|]. split; [eauto using move|reflexivity].
Qed.
End Execution.
