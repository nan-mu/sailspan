From Stdlib Require Import List Bool Arith.PeanoNat.
Import ListNotations.
Set Implicit Arguments.

(* Classify both programs together, before inspecting any matching run.
   A cell may also represent a guard, alias table, cursor or fault flag. *)
Section Partition.
Context {A C : Type}.
Variable touches : A -> C -> bool.
Variable tag : A -> nat.

Definition grouped (owner : C -> nat) (xs : list A) :=
  forall a, In a xs -> forall c, touches a c = true -> owner c = tag a.

Inductive linked (xs : list A) : A -> A -> Prop :=
| shared a b c : In a xs -> In b xs ->
    touches a c = true -> touches b c = true -> linked xs a b
| via a b d : linked xs a b -> linked xs b d -> linked xs a d.

Definition first_owner (xs : list A) (c : C) :=
  match find (fun a => touches a c) xs with
  | Some a => tag a
  | None => 0
  end.

Theorem grouping_iff xs :
  (exists owner, grouped owner xs) <->
  (forall a b, linked xs a b -> tag a = tag b).
Proof.
  split.
  - intros [owner H] a b L. induction L.
    + now rewrite <- (H a H0 c H2), <- (H b H1 c H3).
    + now transitivity (tag b).
  - intros H. exists (first_owner xs). intros a Ha c Hc.
    unfold first_owner. destruct (find (fun x => touches x c) xs) eqn:F.
    + apply find_some in F as [Hin Htouch]. apply H. now apply shared with c.
    + apply find_none with (x:=a) in F; congruence.
Qed.
End Partition.

(* This execution relation knows nothing about partitions or matching.
   The caller has fixed the shared environment and one private witness.
   Residual nondeterminism is allowed. Only emitted observations enter tr. *)
Definition step (A C D O : Type) :=
  A -> (C -> D) -> option O -> (C -> D) -> Prop.

Definition emit {A O} (a : A) (o : option O) (tr : list (A * O)) :=
  match o with Some v => (a,v) :: tr | None => tr end.

Inductive run {A C D O} (sem : step A C D O) :
  list A -> (C -> D) -> list (A * O) -> (C -> D) -> Prop :=
| empty s : run sem [] s [] s
| more a xs s o t tr u : sem a s o t -> run sem xs t tr u ->
    run sem (a :: xs) s (emit a o tr) u.

Definition select {A} (tag : A -> nat) i (xs : list A) :=
  filter (fun a => Nat.eqb (tag a) i) xs.

Definition events {A O} (tag : A -> nat) i (tr : list (A * O)) :=
  map snd (filter (fun p => Nat.eqb (tag (fst p)) i) tr).

Definition agrees {C D : Type} (owner : C -> nat) i (s t : C -> D) :=
  forall c, owner c = i -> s c = t c.

Section Locality.
Context {A C D O : Type}.
Variable sem : step A C D O.
Variables (tag : A -> nat) (owner : C -> nat).

Record local_step (a : A) : Prop := {
  frame : forall s o t, sem a s o t ->
    forall c, owner c <> tag a -> t c = s c;
  replay : forall s o t u, sem a s o t -> agrees owner (tag a) s u ->
    exists v, sem a u o v /\ agrees owner (tag a) t v
}.

(* The read set controls enabledness, observations and new values.
   No assumption about swap, projection or equivalence occurs here. *)
Variables reads writes : A -> C -> bool.

Definition footprints :=
  forall a s o t, sem a s o t ->
    (forall c, writes a c = false -> t c = s c) /\
    (forall u : C -> D, (forall c, reads a c = true -> s c = u c) ->
      exists v, sem a u o v /\ forall c, writes a c = true -> t c = v c).

Theorem local_from_footprints xs :
  footprints ->
  grouped (fun a c => reads a c || writes a c) tag owner xs ->
  Forall local_step xs.
Proof.
  intros H G. apply Forall_forall. intros a Ha. constructor.
  - intros s o t S c N. apply (proj1 (H a s o t S)).
    destruct (writes a c) eqn:W; auto. exfalso. apply N.
    apply G; auto. now rewrite W, orb_true_r.
  - intros s o t u S E. destruct (H a s o t S) as [F R].
    destruct (R u) as [v [T W]].
    + intros c Rc. apply E, G; auto. now rewrite Rc.
    + exists v. split; auto. intros c Hc. destruct (writes a c) eqn:Wc.
      * now apply W.
      * rewrite F, (proj1 (H a u o v T)); auto.
Qed.
End Locality.

Arguments replay {A C D O sem tag owner a} _ {s o t u} _ _.
Arguments frame {A C D O sem tag owner a} _ {s o t} _ c _.

Section Projection.
Context {A C D O : Type}.
Variable sem : step A C D O.
Variables (tag : A -> nat) (owner : C -> nat).
Local Abbreviation local := (local_step sem tag owner).

Definition realizes i xs s log last :=
  exists tr t, run sem xs s tr t /\ events tag i tr = log /\ agrees owner i t last.

Definition joint xs s (logs : nat -> list O) (last : C -> D) :=
  exists tr t, run sem xs s tr t /\
    (forall i, events tag i tr = logs i) /\ (forall c, t c = last c).

Lemma events_emit a i o (tr : list (A * O)) :
  events tag i (emit a o tr) =
  if Nat.eqb (tag a) i then
    match o with Some v => v :: events tag i tr | None => events tag i tr end
  else events tag i tr.
Proof.
  destruct o; unfold events; cbn [emit filter fst]; destruct (Nat.eqb _ _); reflexivity.
Qed.

Lemma move_local i xs s u log last :
  Forall local xs -> agrees owner i s u ->
  realizes i (select tag i xs) s log last ->
  realizes i (select tag i xs) u log last.
Proof.
  intros L. revert s u log. induction L as [|a xs La L IH];
    intros s u log E (tr & t & R & V & T).
  - inversion R; subst. exists [], u. repeat split; try constructor.
    intros c Hc. rewrite <- E; auto.
  - cbn [select filter] in *. destruct (Nat.eqb (tag a) i) eqn:B.
    + apply Nat.eqb_eq in B. subst i.
      inversion R as [|? ? ? o v rest ? S Tail]; subst.
      destruct (replay La S E) as [w [Sw Ew]].
      destruct (IH v w (events tag (tag a) rest) Ew)
        as (tr' & t' & R' & V' & T'); [exists rest, t; auto|].
      exists (emit a o tr'), t'. split; [econstructor; eassumption|].
      split; [|exact T']. now rewrite !events_emit, V'.
    + apply IH with s; auto. now exists tr, t.
Qed.

Lemma project xs s tr t i last :
  Forall local xs -> run sem xs s tr t -> agrees owner i t last ->
  realizes i (select tag i xs) s (events tag i tr) last.
Proof.
  intros L R. revert L. induction R as [s|a xs s o v tr t S R IH]; intros L T.
  - exists [], s. repeat split; auto. constructor.
  - inversion L as [|? ? La Ls]; subst. specialize (IH Ls T).
    rewrite events_emit. cbn [select filter]. destruct (Nat.eqb (tag a) i) eqn:B.
    + destruct IH as (rest & u & Run & V & U). exists (emit a o rest), u.
      split; [econstructor; eassumption|]. now rewrite events_emit, B, V.
    + apply Nat.eqb_neq in B. apply move_local with v; auto.
      intros c Hc. apply (frame La S). congruence.
Qed.

Lemma assemble xs s logs last :
  Forall local xs ->
  (forall i, realizes i (select tag i xs) s (logs i) last) ->
  joint xs s logs last.
Proof.
  intros L. revert s logs. induction L as [|a xs La L IH]; intros s logs H.
  - exists [], s. split; [constructor|]. split.
    + intros i. destruct (H i) as (tr & t & R & V & T). inversion R; subst; auto.
    + intros c. destruct (H (owner c)) as (tr & t & R & V & T).
      inversion R; subst. apply T. reflexivity.
  - destruct (H (tag a)) as (tr & t & R & V & T).
    cbn [select filter] in R. rewrite Nat.eqb_refl in R.
    inversion R as [|? ? ? o v rest ? S Tail]; subst.
    set (logs' := fun i => if Nat.eqb (tag a) i then events tag i rest else logs i).
    assert (H' : forall i, realizes i (select tag i xs) v (logs' i) last).
    { intros i. unfold logs'. destruct (Nat.eqb (tag a) i) eqn:B.
      - apply Nat.eqb_eq in B. subst i. exists rest, t. auto.
      - specialize (H i). cbn [select filter] in H. rewrite B in H.
        apply move_local with s; auto. intros c Hc. symmetry. apply (frame La S).
        apply Nat.eqb_neq in B. congruence. }
    destruct (IH v logs' H') as (tr' & u & R' & V' & U).
    exists (emit a o tr'), u. split; [econstructor; eassumption|].
    split; [|exact U]. intros i. rewrite events_emit, V'. unfold logs'.
    destruct (Nat.eqb (tag a) i) eqn:B; auto.
    apply Nat.eqb_eq in B. subst i. now rewrite events_emit, Nat.eqb_refl in V.
Qed.

Theorem factor xs s logs last :
  Forall local xs ->
  (joint xs s logs last <->
   forall i, realizes i (select tag i xs) s (logs i) last).
Proof.
  intros L. split; [|now apply assemble].
  intros (tr & t & R & V & T) i. rewrite <- V.
  eapply project; eauto. intros c _. apply T.
Qed.
End Projection.
