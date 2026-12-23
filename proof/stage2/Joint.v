(* Ordered rank checks and model projection share one global selection.
   Each side's source list is tagged with its direction. A peer has to
   satisfy the entire conjunction, including every simultaneously selected
   inversion check. *)
From Stdlib Require Import List Bool Arith Lia.
From Sailspan.commutation Require Import Traces Occurrences Certificates Visits Cuts Discovery.
Import ListNotations.

Section Joint.
Context {E U S P : Type}.
Variable cover : (E -> bool) -> bool.
Variable sources : list S.
Variable peers : S -> list P.
Variable active : U -> S -> bool.
Variable enabled : U -> S -> P -> bool.
Variable edges : list E.
Variable crossings : list (E * E).
Variable valid : U -> S -> P -> E -> bool.
Variable safe : U -> S -> P -> E -> E -> bool.

Definition compatible (m : E -> bool) u s p :=
  enabled u s p = true /\
  (forall e, In e edges -> m e = true -> valid u s p e = true) /\
  (forall a b, In (a,b) crossings -> m a = true -> m b = true ->
               safe u s p a b = true).
Definition good m u :=
  forall s, In s sources -> active u s = true ->
  exists p, In p (peers s) /\ compatible m u s p.

Definition learned m u :=
  forallb (fun s => existsb (fun p =>
    forallb (fun e => negb (m e))
       (filter (fun e => negb (valid u s p e)) edges) &&
    forallb (fun ab => negb (m (fst ab) && m (snd ab)))
       (filter (fun ab => negb (safe u s p (fst ab) (snd ab))) crossings))
    (filter (enabled u s) (peers s))) (filter (active u) sources).

Lemma exact_round m u : learned m u = true <-> good m u.
Proof.
  unfold learned, good. rewrite forallb_forall. split.
  - intros F s I A. specialize (F s (proj2 (filter_In _ _ _) (conj I A))).
    apply existsb_exists in F as (p & H & F). apply filter_In in H as [HP Y].
    exists p. split; auto. unfold compatible. split; auto.
    rewrite !filter_exact, andb_true_iff, !forallb_forall in F.
    destruct F as [X Z]. split.
    + intros e L B. specialize (X e L). now rewrite B in X.
    + intros a b L B C. specialize (Z (a,b) L). cbn in Z. now rewrite B,C in Z.
  - intros F s H. apply filter_In in H as [I A].
    destruct (F s I A) as (p & P0 & Y & X & Z).
    apply existsb_exists. exists p. split; [now apply filter_In|].
    rewrite !filter_exact, andb_true_iff, !forallb_forall. split.
    + intros e I0. destruct (m e) eqn:B; simpl; auto.
    + intros [a b] I0. simpl. destruct (m a) eqn:B, (m b) eqn:C; simpl; auto.
Qed.

Definition family samples m := cover m && forallb (learned m) samples.
Definition failed m := exists u, ~good m u.

Theorem projection_exhausted samples :
  (forall m, family samples m = true -> ~ failed m) ->
  forall m, family samples m = true <-> cover m = true /\ forall u, good m u.
Proof.
  intros H m. split.
  - intro F. split; [apply andb_true_iff in F; tauto|].
    intro u. apply exact_round. destruct (learned m u) eqn:B; auto.
    exfalso. apply (H m F). exists u. rewrite <- exact_round, B. discriminate.
  - intros [C G]. unfold family. rewrite C. simpl. apply forallb_forall.
    intros u _. apply exact_round. auto.
Qed.

Theorem learn_failure samples m u :
  family samples m = true -> ~ good m u ->
  family (u::samples) m = false /\
  (forall n, family (u::samples) n = true -> family samples n = true).
Proof.
  intros _ B. rewrite <- exact_round in B. unfold family. simpl.
  destruct (learned m u); [contradiction|]. split; [now rewrite andb_false_r|].
  intro n. rewrite !andb_true_iff. tauto.
Qed.
End Joint.

(* Each symbol in these two words is a selected edge number. Occurrence
   rank distinguishes visits. A shared read supplies a link for each
   selected edge, not an extra physical memory operation. *)
Section Visits.
Variable independent : visit -> visit -> bool.
Hypothesis symmetry : forall x y, independent x y = independent y x.
Hypothesis irreflexive : forall x, independent x x = false.
Theorem joint_cuts_exact l r cuts :
  agree l r -> (forall n, In n cuts -> cut l r n) ->
  (local_check independent l r cuts <->
   exists moves, verify vd independent moves (enumerate l) (enumerate r) = true).
Proof.
  intros A C. rewrite (local_exact independent l r cuts A C).
  rewrite (prior_exact_swaps independent symmetry irreflexive l r A).
  rewrite <- (certificates_exact vd independent symmetry irreflexive).
  symmetry. apply accepts_iff_swaps; assumption.
Qed.

(* A pair of unequal raw cut offsets also works for shared endpoints.
   Inversions must stay on the same side of any such cut. *)
Definition separates (links : list (nat*nat)) i j :=
  forall x y, In (x,y) links -> (x < i <-> y < j).
Lemma raw_cut links i j a b c d :
  separates links i j -> In (a,b) links -> In (c,d) links ->
  a < c -> d < b -> (a < i <-> c < i).
Proof. intros F A B. pose proof (F a b A). pose proof (F c d B). lia. Qed.
End Visits.

(* Fix a target read and one logical byte. Retain precisely that read
   and the writes to the byte. No pair retained by this projection can
   cross. Use original occurrence identities to distinguish equal writes. *)
Section Sources.
Context {A : Type}.
Variable independent : A -> A -> bool.
Variable writes target : A -> bool.
Definition observe a := writes a || target a.
Hypothesis conflict : forall a b, observe a = true -> observe b = true ->
  independent a b = false.

Lemma view_preserved xs ys :
  swaps independent xs ys -> filter observe xs = filter observe ys.
Proof.
  induction 1; simpl; try congruence.
  - now rewrite IHswaps.
  - destruct (observe x) eqn:X, (observe y) eqn:Y; auto.
    pose proof (conflict x y X Y). congruence.
Qed.

Fixpoint origin (w : list A) (last : option A) : option A :=
  match w with
  | [] => None
  | a::rest => if target a then last
               else origin rest (if writes a then Some a else last)
  end.
Lemma projected_origin w last :
  origin (filter observe w) last = origin w last.
Proof.
  revert last. induction w as [|a rest IH]; intros last; simpl; auto.
  unfold observe at 1. destruct (writes a) eqn:W, (target a) eqn:T;
    simpl; try rewrite W; try rewrite T; auto.
Qed.
Theorem original_writer xs ys :
  swaps independent xs ys -> origin xs None = origin ys None.
Proof.
  intro S. rewrite <- (projected_origin xs), <- (projected_origin ys).
  now rewrite (view_preserved xs ys S).
Qed.
End Sources.

Print Assumptions exact_round.
Print Assumptions projection_exhausted.
Print Assumptions learn_failure.
Print Assumptions joint_cuts_exact.
Print Assumptions raw_cut.
Print Assumptions original_writer.
