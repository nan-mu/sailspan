(** Known roles form a finite set of static target identifiers independent
    of the machine program counters. Reaching an open arm means we must
    retain both the declared alternatives and an unclassified remainder. *)
From Stdlib Require Import List Arith Bool.
From Sailspan.directory Require Import Closure.
Import ListNotations.
Set Implicit Arguments.

Record Static := graph {
  edges : Graph;
  nodes : list nat;
  role : nat -> list nat;
  declared : list nat
}.

Definition bounded (g : Static) := bounded_graph (edges g) (nodes g).
Definition listed (g : Static) := forall p, incl (role g p) (declared g).
Definition missing (g : Static) p :=
  match edges g p with None => true | Some _ => false end.
Definition unclassified g p :=
  existsb (missing g) (closure (edges g) (nodes g) p).
Definition future g p :=
  nodup Nat.eq_dec
    (if unclassified g p then declared g
     else flat_map (role g) (closure (edges g) (nodes g) p)).
Definition gap g root :=
  exists p, reaches (edges g) root p /\ edges g p = None.
Definition reachable_role g root s :=
  exists p, reaches (edges g) root p /\ In s (role g p).

Lemma missing_spec g p : missing g p = true <-> edges g p = None.
Proof. unfold missing. destruct (edges g p); intuition congruence. Qed.

Theorem gap_exact g root : bounded g ->
  (unclassified g root = true <-> gap g root).
Proof.
  intro B. unfold unclassified, gap. rewrite existsb_exists.
  setoid_rewrite missing_spec.
  setoid_rewrite (closure_exact root B). reflexivity.
Qed.

Lemma future_nodup g root : NoDup (future g root).
Proof. apply NoDup_nodup. Qed.

Theorem future_exact g root s : bounded g -> listed g ->
  (In s (future g root) <->
    reachable_role g root s \/ (gap g root /\ In s (declared g))).
Proof.
  intros B L. unfold future. rewrite nodup_In.
  rewrite <- (gap_exact root B).
  destruct (unclassified g root).
  - split; [tauto|].
    intros [[p [R S]]|[T S]]; [now apply (L p)|exact S].
  - unfold reachable_role. rewrite in_flat_map.
    setoid_rewrite (closure_exact root B). intuition discriminate.
Qed.

(** Cutoffs describe structural reachability. Even in a graph without
    gaps, a feasible execution can take a strict subset of these edges. *)
Section Runtime.
Context {N : Type}.
Variable g : Static.
Variable pc : N -> nat.
Variable emit : N -> list nat.
Variable trans : N -> N -> Prop.
Hypothesis tags : forall n dest, edges g (pc n) = Some dest ->
                           incl (emit n) (role g (pc n)).
Hypothesis directions : forall n n' dest, trans n n' ->
  edges g (pc n) = Some dest -> In (pc n') dest.

Lemma static_occurrence root s n :
  reaches (edges g) root (pc n) -> In s (emit n) ->
  reachable_role g root s \/ gap g root.
Proof.
  intros R I. destruct (edges g (pc n)) as [dest|] eqn:E.
  - left. exists (pc n). split; [exact R|eapply tags; eauto].
  - right. now exists (pc n).
Qed.

Lemma static_successor root n n' :
  reaches (edges g) root (pc n) -> trans n n' ->
  reaches (edges g) root (pc n') \/ gap g root.
Proof.
  intros R T. destruct (edges g (pc n)) as [dest|] eqn:E.
  - left. eapply follow; [exact R|]. unfold links. rewrite E.
    eapply directions; eauto.
  - right. now exists (pc n).
Qed.
End Runtime.

Theorem listed_or_open g root s : bounded g -> listed g ->
  reachable_role g root s \/ gap g root ->
  In s (future g root) \/ (unclassified g root = true /\ ~ In s (declared g)).
Proof.
  intros B L. rewrite (future_exact root s B L), (gap_exact root B).
  destruct (in_dec Nat.eq_dec s (declared g)); tauto.
Qed.
