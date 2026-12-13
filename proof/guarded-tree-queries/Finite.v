(** A constructive instance. Decidability is supplied only for the
    actual base guard, case tests and finite table of live keys. *)
From Stdlib Require Import List Bool ZArith.
From Sailspan.membership Require Import Table.
From Sailspan.Queries Require Import Domain Visit Candidate.
Import ListNotations.
Set Implicit Arguments.

Fixpoint distinct (ks : list Z) :=
  match ks with
  | [] => true
  | k :: rest => negb (existsb (Z.eqb k) rest) && distinct rest
  end.

Lemma distinct_exact ks : distinct ks = true <-> NoDup ks.
Proof.
  induction ks as [|k rest IH]; simpl; [split; constructor|].
  rewrite andb_true_iff, negb_true_iff, IH, NoDup_cons_iff.
  assert (E : existsb (Z.eqb k) rest = true <-> In k rest).
  { rewrite existsb_exists. split.
    - intros [x [I K]]. apply Z.eqb_eq in K. now subst.
    - intro I. exists k. split; [assumption|apply Z.eqb_refl]. }
  rewrite <- E. destruct (existsb _ _); intuition congruence.
Qed.

Definition live_keys_unique t := distinct (keys t).

Lemma unique_correct t : live_keys_unique t = true <-> legal t.
Proof. apply distinct_exact. Qed.

Definition occurs {O} (v : list O) :=
  match v with [] => false | _ => true end.

Lemma occurrence {O} (v : list O) : occurs v = true <-> active v.
Proof.
  unfold active. destruct v as [|a v]; simpl.
  - split; [discriminate|intros [x []]].
  - split; [intro; exists a; now left|auto].
Qed.

Definition matches (x y : option bool) :=
  match x, y with
  | None, None => true
  | Some a, Some b => Bool.eqb a b
  | _, _ => false
  end.

Lemma matches_exact x y : matches x y = true <-> x = y.
Proof. destruct x as [[|]|], y as [[|]|]; simpl; intuition congruence. Qed.

Definition any_result {O} (l r : list O) (cmp : O -> O -> option bool) answer :=
  existsb (fun x => existsb (fun y => matches (cmp x y) answer) r) l.

Lemma any_exact {O} (l r : list O) cmp v :
  any_result l r cmp v = true <-> tests l r cmp v.
Proof.
  unfold any_result, tests. rewrite existsb_exists. split.
  - intros [x [I E]]. apply existsb_exists in E as [y [J F]].
    apply matches_exact in F. exists x,y. auto.
  - intros [x [y [I [J F]]]]. exists x. split; [assumption|].
    apply existsb_exists. exists y. split; [assumption|now apply matches_exact].
Qed.

Definition badb {O} (l r : list O) cmp :=
  xorb (occurs l) (occurs r) || any_result l r cmp (Some false).

Lemma bad_exact {O} (l r : list O) cmp :
  badb l r cmp = true <-> violation l r cmp.
Proof.
  unfold badb, violation. rewrite orb_true_iff, any_exact, <- !occurrence.
  destruct (occurs l), (occurs r); simpl; intuition congruence.
Qed.

Section Finite.
  Context {A X O : Type}.
  Variable input : A -> X.
  Variable cells : X -> table.
  Variable terms : A -> bool.
  Variable contract : X -> bool.
  Variable l r : nat -> A -> list O.
  Variable cmp : nat -> A -> O -> O -> option bool.
  Variable universe : list A.

  Definition covers := forall a, In a universe.
  Definition allocated := forall a, layout (cells (input a)).
  Definition encodes := meaning input cells
    (fun a => terms a = true) (fun x => contract x = true) l r cmp.

  Definition check (q : request) a :=
    let base := contract (input a) && terms a in
    let valid := live_keys_unique (cells (input a)) in
    let diff k := badb (l k a) (r k a) (cmp k a) in
    base &&
      match q with
      | Entry => valid
      | Wide k => diff k
      | Full k => valid && diff k
      | Missing k => valid && any_result (l k a) (r k a) (cmp k a) None
      end.

  Lemma check_exact q a : allocated -> (check q a = true <-> encodes q a).
  Proof.
    intro L. specialize (L a).
    unfold check, encodes, meaning, stuck, blocked, bad, native, image.
    destruct q; repeat rewrite andb_true_iff; try rewrite unique_correct;
      try rewrite bad_exact; try rewrite any_exact;
      try rewrite ownership_exact; unfold domain, unrestricted; tauto.
  Qed.

  Definition enumerate q :=
    match find (check q) universe with
    | Some a => Witness a
    | None => Excluded
    end.

  Theorem enumerated_queries :
    allocated -> covers -> reliable encodes enumerate.
  Proof.
    intros L C q. unfold enumerate.
    destruct (find (check q) universe) as [a|] eqn:E; simpl.
    - apply find_some in E as [_ F]. now apply (check_exact q a L).
    - intros a P. apply (check_exact q a L) in P.
      pose proof (find_none _ _ E a (C a)). congruence.
  Qed.

  Lemma enumerated_total q : enumerate q <> Inconclusive.
  Proof. unfold enumerate. destruct (find _ _); discriminate. Qed.

  Theorem enumerated_answered bound enabled : answered bound enumerate enabled.
  Proof.
    split; [apply enumerated_total|]. intros k K.
    repeat split; intros; apply enumerated_total.
  Qed.

  (** A complete executable check when the finite list covers every
      assignment and the candidates describe bounded deterministic
      words. The opposite program can use another path partition. *)
  Theorem finite_decision (left right : X -> list O) bound enabled :
    allocated -> covers ->
    obligations input cells (fun a => terms a = true) (fun x => contract x = true)
                left right l r cmp bound ->
    comparable input cells (fun a => terms a = true) (fun x => contract x = true)
                l r cmp bound ->
    (exists x, intended cells (fun t => contract t = true) x) ->
    let result := compare bound enumerate enabled in
    result <> Inconclusive /\
    (result = Excluded <-> all_equal cells (fun x => contract x = true) left right) /\
    ((exists k a, result = Witness (k,a)) <->
      ~ all_equal cells (fun x => contract x = true) left right).
  Proof.
    intros L C H M D. cbv zeta.
    pose proof (enumerated_queries L C) as T.
    pose proof (decided_on_supported_domains _ _ _ _ _ _ _ _ _ _ H _ _ T D
                  (enumerated_answered bound enabled) M) as K.
    split; [exact K|].
    exact (exact_when_decided _ _ _ _ _ _ _ _ _ _ H _ _ T K).
  Qed.
End Finite.
