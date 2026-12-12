From Stdlib Require Import List.
From Families Require Import Families.
Import ListNotations.
Set Implicit Arguments.

Section Segments.
Context {A C D O : Type}.
Local Abbreviation state := (C -> D).
Variables left right : step A C D O.
Variable tag : A -> nat.
Variable i : nat.

(* An invariant relates the states at a cut. The two lists can have
   unrelated lengths. Every emitted value in this family must match. *)
Definition segment (before after : state -> state -> Prop) xs ys :=
  forall s u, before s u -> forall tr t, run left xs s tr t ->
    exists tr' v, run right ys u tr' v /\
      events tag i tr = events tag i tr' /\ after t v.

Lemma run_app (sem : step A C D O) xs ys s tr t :
  run sem (xs ++ ys) s tr t <->
  exists p q v, run sem xs s p v /\ run sem ys v q t /\ tr = p ++ q.
Proof.
  split.
  - revert s tr. induction xs as [|a xs IH]; intros s tr R.
    + exists [], tr, s. auto using empty.
    + inversion R as [|? ? ? o u rest ? S T]; subst.
      destruct (IH u rest T) as (p & q & v & P & Q & ->).
      exists (emit a o p), q, v. split; [econstructor; eassumption|].
      split; auto. destruct o; reflexivity.
  - intros (p & q & v & P & Q & ->). induction P as [s|a xs s o u p v S P IH].
    + exact Q.
    + cbn [app]. replace (emit a o p ++ q) with (emit a o (p ++ q))
        by (destruct o; reflexivity). econstructor; eauto.
Qed.

Lemma events_app (p q : list (A * O)) :
  events tag i (p ++ q) = events tag i p ++ events tag i q.
Proof. unfold events. now rewrite filter_app, map_app. Qed.

Theorem compose R I T xs ys us vs :
  segment R I xs ys -> segment I T us vs ->
  segment R T (xs ++ us) (ys ++ vs).
Proof.
  intros X U s u H tr t Run. apply run_app in Run as (p & q & m & P & Q & ->).
  destruct (X _ _ H _ _ P) as (p' & n & P' & Ep & Inv).
  destruct (U _ _ Inv _ _ Q) as (q' & v & Q' & Eq & Final).
  exists (p' ++ q'), v. split.
  - apply run_app. exists p', q', n. auto.
  - now rewrite !events_app, Ep, Eq.
Qed.

(* The left and right silent regions can be established separately
   against the same mathematical state update, including the empty list. *)
Theorem silent R T xs ys (spec : state -> state -> Prop) :
  (forall s u, R s u -> forall tr t, run left xs s tr t ->
      tr = [] /\ spec s t) ->
  (forall s u, R s u -> forall t, spec s t ->
      exists v, run right ys u [] v /\ T t v) ->
  segment R T xs ys.
Proof.
  intros L M s u H tr t Run. destruct (L s u H tr t Run) as [-> S].
  destruct (M s u H t S) as (v & V & F). exists [], v. auto.
Qed.

Theorem synchronize R T a b :
  tag a = tag b ->
  (forall s u, R s u -> forall o t, left a s o t ->
    exists v, right b u o v /\ T t v) ->
  segment R T [a] [b].
Proof.
  intros Tags M s u H tr t Run.
  inversion Run as [|? ? ? o m rest ? S Tail]; subst.
  inversion Tail; subst. destruct (M s u H o t S) as (v & V & F).
  exists (emit b o []), v. split; [econstructor; eauto using empty|].
  split; auto. rewrite !events_emit, Tags. destruct o, (PeanoNat.Nat.eqb _ _); reflexivity.
Qed.
End Segments.

(* Shared inputs are fixed outside the comparison. One admissible private
   witness selects a path and all its correlated choices, across every cut. *)
Record program (E P A C D O : Type) := {
  allowed : E -> P -> Prop;
  code : E -> P -> list A;
  action : E -> P -> step A C D O
}.
Arguments allowed {E P A C D O} _ _ _.
Arguments code {E P A C D O} _ _ _.
Arguments action {E P A C D O} _ _ _.

Definition outcome {E P A C D O} (m : program E P A C D O) tag e s logs last :=
  exists p, allowed m e p /\ joint (action m e p) tag (code m e p) s logs last.

Section Matching.
Context {E P Q A C D O : Type}.
Variables (l : program E P A C D O) (r : program E Q A C D O).
Variables (tag : A -> nat) (owner : C -> nat).
Variable e : E.
Variable s : C -> D.

Theorem family_refinement
  (match_path : forall p, allowed l e p ->
    exists q, allowed r e q /\
      Forall (local_step (action l e p) tag owner) (code l e p) /\
      Forall (local_step (action r e q) tag owner) (code r e q) /\
      forall i, segment (action l e p) (action r e q) tag i
        (fun x y => x = s /\ y = s) (agrees owner i)
        (select tag i (code l e p)) (select tag i (code r e q))) :
  forall logs last, outcome l tag e s logs last -> outcome r tag e s logs last.
Proof.
  intros logs last (p & Aok & H).
  destruct (match_path p Aok) as (q & Bok & L & R & M).
  exists q. split; auto. apply (proj2 (factor s logs last R)). intros i.
  destruct (proj1 (factor s logs last L) H i) as (tr & t & Run & V & T).
  destruct (M i s s (conj eq_refl eq_refl) tr t Run) as (tr' & v & Run' & V' & T').
  exists tr', v. split; auto. split; [congruence|].
  intros c Hc. now rewrite <- T', T.
Qed.
End Matching.
