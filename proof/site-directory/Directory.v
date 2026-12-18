(** Trees are counted by static role. Cases are lists of occurrences.
    An open job contributes its recorded prefix to the confirmed part and
    the roles of its remaining graph to a separate upper bound. *)
From Stdlib Require Import List Arith Bool.
From Sailspan.frontier Require Import Frontier.
From Sailspan.directory Require Import Closure Roles.
Import ListNotations.
Set Implicit Arguments.

Section Directory.
Context {N A : Type}.
Variable g : Static.
Variable pc : N -> nat.
Variable emit : N -> list nat.

Definition observed (e : @Evidence N A) :=
  match e with
  | Known w _ => flat_map emit w
  | Open j => flat_map emit (prefix j)
  end.

Definition potential (e : @Evidence N A) :=
  match e with
  | Known _ _ => []
  | Open j => future g (pc (current j))
  end.

Definition remainder (e : @Evidence N A) :=
  match e with
  | Known _ _ => false
  | Open j => unclassified g (pc (current j))
  end.

Definition confirmed (es : list (@Evidence N A)) s := In s (flat_map observed es).
Definition possible (es : list (@Evidence N A)) s :=
  exists j, In (Open j) es /\ In s (future g (pc (current j))).
Definition pending_only es s := possible es s /\ ~ confirmed es s.
Definition directory es :=
  nodup Nat.eq_dec (flat_map observed es ++ flat_map potential es).

Lemma directory_unique es : NoDup (directory es).
Proof. apply NoDup_nodup. Qed.

Lemma possible_spec es s : In s (flat_map potential es) <-> possible es s.
Proof.
  rewrite in_flat_map. split.
  - intros [[w a|j] [I P]]; [inversion P|now exists j].
  - intros [j [I P]]. now exists (Open j).
Qed.

Theorem directory_exact es s :
  In s (directory es) <-> confirmed es s \/ pending_only es s.
Proof.
  unfold directory. rewrite nodup_In, in_app_iff, possible_spec.
  unfold pending_only, confirmed. destruct (in_dec Nat.eq_dec s (flat_map observed es)); tauto.
Qed.

Lemma row_disjoint es s : confirmed es s -> ~ pending_only es s.
Proof. unfold pending_only. tauto. Qed.

Lemma keep_observation es e s : In e es -> In s (observed e) -> In s (directory es).
Proof.
  intros I O. apply directory_exact. left. apply in_flat_map. now exists e.
Qed.

Lemma keep_future es j s : In (Open j) es ->
  In s (future g (pc (current j))) -> In s (directory es).
Proof.
  intros I P. unfold directory. rewrite nodup_In, in_app_iff, possible_spec.
  right. now exists j.
Qed.

Theorem gap_reflected es : bounded g ->
  (existsb remainder es = true <->
    exists j, In (Open j) es /\ gap g (pc (current j))).
Proof.
  intro B. rewrite existsb_exists. split.
  - intros [[w a|j] [I P]]; [discriminate|].
    exists j. split; [exact I|]. now apply gap_exact.
  - intros [j [I G]]. exists (Open j). split; [exact I|].
    simpl. now apply gap_exact.
Qed.

Theorem complete_directory es s : complete es ->
  (In s (directory es) <->
   exists w a, In (Known w a) es /\ In s (flat_map emit w)).
Proof.
  intro C. rewrite directory_exact. unfold confirmed, pending_only, possible.
  rewrite in_flat_map. split.
  - intros [[[w a|j] [I O]]|[[j [I _]] _]].
    + now exists w,a.
    + contradiction (C j).
    + contradiction (C j).
  - intros [w [a [I O]]]. left. now exists (Known w a).
Qed.

(** A later input restriction can remove a pending-only row only if
    none of its contributing prefixes remain applicable. *)
Variable allows : @Job N -> bool.
Definition admissible (e : @Evidence N A) :=
  match e with
  | Known _ _ => true
  | Open j => allows j
  end.

Lemma excluded_pending es s : pending_only es s ->
  (In s (directory (filter admissible es)) <->
     exists j, In (Open j) es /\ allows j = true /\ In s (future g (pc (current j)))).
Proof.
  intros [_ F]. rewrite directory_exact. split.
  - intros [C|[[j [I P]] _]].
    + exfalso. apply F. apply in_flat_map in C. destruct C as [e [I O]].
      apply filter_In in I. apply in_flat_map. exists e. tauto.
    + apply filter_In in I. exists j. now destruct I.
  - intros [j [I [T P]]]. right. split.
    + exists j. split; [apply filter_In; auto|exact P].
    + intro C. apply F. apply in_flat_map in C. destruct C as [e [K O]].
      apply filter_In in K. apply in_flat_map. exists e. tauto.
Qed.
End Directory.
