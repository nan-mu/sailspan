(** From one original assignment to a set of joint observations. Legal
    lengths and the choice of physical-to-logical projection belong to
    the caller. Decisions in the producer cannot change either input. *)
From Sailspan.replay Require Export Pool.
Import ListNotations.
Set Implicit Arguments.

Section Extraction.
Context {V E X O : Type} (M : semantics V E) (default : V) (P : program).
Variables (entry : nat) (init : profile) (bind : X -> list V -> Prop).
Variable (enumerate : X -> list (list V)).

(** Restrict the claim to an assignment with an exact list of internal
    choices. No enumeration of the domain X is required here. *)
Definition presents x := forall u, In u (enumerate x) <-> bind x u.
Definition at_root (s : list V) : visit V E := At entry s [].

Definition initial (u : list V) :=
  let f := global_input init in
  if length u =? arity f
  then map (@values V E) (enabled M default u (alternatives f))
  else [].

Definition starts (x : X) := flat_map initial (enumerate x).

Lemma initial_exact u s : In s (initial u) <-> yields M default (global_input init) u s.
Proof.
  unfold initial, yields.
  destruct (Nat.eqb (length u) (arity (global_input init))) eqn:A.
  - apply Nat.eqb_eq in A. rewrite in_map_iff. split.
    + intros [r [R I]]. split; auto. exists r. now split.
    + intros [_ [r [I R]]]. exists r. now split.
  - apply Nat.eqb_neq in A. split; [contradiction|intros [L _]; contradiction].
Qed.

Lemma starts_exact x s : presents x ->
  (In s (starts x) <-> global M default bind init x s).
Proof.
  intro G. unfold starts, global. rewrite in_flat_map. split;
    intros [u [I Y]]; exists u; split; [now apply G|now apply initial_exact|now apply G|now apply initial_exact].
Qed.

Variable project : X -> terminal -> history V E -> O.

(** The specification chooses one complete initial state and executes
    unoptimized arms. Project once, after constructing a complete row.
    This prevents independent choices for different event fields. *)
Definition raw (x : X) (z : O) :=
  exists s t h, global M default bind init x s /\
                behavior M default P (at_root s) t h /\ project x t h = z.

Variables (demand : visit V E -> profile) (offer : visit V E -> option proposal).

Definition forest (x : X) (plan : visit V E -> allowance) (n : nat) :=
  flat_map (fun s => explore plan n (selected M default P demand offer) (at_root s))
           (starts x).

Definition observe_one x (z : result V E) :=
  match z with Ended t h => [project x t h] | Open _ _ => [] end.

Definition expression x plan n := flat_map (observe_one x) (forest x plan n).

Theorem expression_sound x plan n z :
  presents x -> In z (expression x plan n) -> raw x z.
Proof.
  intros G I. apply in_flat_map in I as [[t h|d b] [A Z]]; [|contradiction].
  destruct Z as [Z|[]]. apply in_flat_map in A as [s [S H]].
  exists s,t,h. split; [now apply starts_exact|].
  split; [eapply finite_sound; exact H|exact Z].
Qed.

Theorem missing_has_continuation x plan n z :
  presents x -> raw x z -> ~In z (expression x plan n) ->
  exists s d b t h,
    global M default bind init x s /\ reaches M default P (at_root s) b /\
    In (Open d b) (forest x plan n) /\
    behavior M default P b t h /\ project x t h = z.
Proof.
  intros G [s [t [h [S [B Z]]]]] N.
  assert (I : In s (starts x)) by (now apply starts_exact).
  destruct (frontier_complete plan demand offer n B) as [K|[d [b [K [R T]]]]].
  - exfalso. apply N. apply in_flat_map. exists (Ended t h). split.
    + apply in_flat_map. now exists s.
    + now left.
  - exists s,d,b,t,h. repeat split; auto.
    apply in_flat_map. now exists s.
Qed.

Theorem expression_exact x plan n :
  presents x -> closed (forest x plan n) ->
  forall z, In z (expression x plan n) <-> raw x z.
Proof.
  intros G C z. split; [now apply expression_sound|].
  intros [s [t [h [S [B Z]]]]].
  assert (I : In s (starts x)) by (now apply starts_exact).
  destruct (frontier_complete plan demand offer n B) as [K|[d [b [K _]]]].
  - apply in_flat_map. exists (Ended t h). split.
    + apply in_flat_map. now exists s.
    + now left.
  - exfalso. apply (C d b). apply in_flat_map. now exists s.
Qed.

Theorem expression_finite x z :
  presents x -> (raw x z <-> exists n, In z (expression x (fun _ => All) n)).
Proof.
  intro G. split.
  - intros [s [t [h [S [B Z]]]]].
    destruct (proj1 (all_finite M default P demand offer (at_root s) t h) B) as [n H].
    exists n. apply in_flat_map. exists (Ended t h). split.
    + apply in_flat_map. exists s. split; [now apply starts_exact|exact H].
    + now left.
  - intros [n N]. eapply expression_sound; eauto.
Qed.

(** A closed empty forest is possible if the domain admits no starting
    state. Such a domain does not justify a positive decision. *)
Theorem expression_inhabited x plan n :
  presents x -> (exists s, global M default bind init x s) ->
  closed (forest x plan n) -> exists z, In z (expression x plan n).
Proof.
  intros G [s S] C.
  assert (I : In s (starts x)) by (now apply starts_exact).
  destruct (at_least_one M default P demand offer plan n (at_root s)) as [[t h|d b] H].
  - exists (project x t h). apply in_flat_map. exists (Ended t h).
    split; [apply in_flat_map; now exists s|now left].
  - exfalso. apply (C d b). apply in_flat_map. now exists s.
Qed.
End Extraction.

Definition transcript {V E} (h : history V E) :=
  flat_map (fun item => word (snd item)) (rev h).

Lemma transcript_step {V E} (a : visit V E) r :
  transcript (extend a r) = transcript (past a) ++ word r.
Proof. unfold transcript, extend; simpl. rewrite flat_map_app. simpl. now rewrite app_nil_r. Qed.
