(** Continuations can be offered in any order, at any visit. The proposal
    is not trusted. A hit concerns one site in one program, not a pairing
    of sites across different machines. *)
From Sailspan.replay Require Export Interfaces.
Import ListNotations.
Set Implicit Arguments.

Definition program := nat -> list arm.
Definition history (V E : Type) := list (nat * outcome V E).
Record visit (V E : Type) := At {
    pc : nat;
    live : list V;
    past : history V E
}.
Arguments At {V E}.

(** Keep the prefix of the receiving visit, including all of its branch
    directions. The most recent step is at the head. *)
Definition extend {V E} (a : visit V E) (r : outcome V E) : history V E :=
  (pc a,r)::past a.
Definition arrive {V E} (a : visit V E) (r : outcome V E) (next : nat) :=
  At next (values r) (extend a r).

Record proposal := Stored {
    source : nat;
    given : profile;
    arms : list arm
}.

Section Selection.
Context {V E : Type} (M : semantics V E) (default : V) (P : program).
Variables (demand : visit V E -> profile) (offer : visit V E -> option proposal).

Definition certify (a : visit V E) (q : proposal) :=
  Nat.eqb (pc a) (source q) && profile_ok (demand a) (given q) &&
    complete (length (live a)) (P (pc a)) (arms q).

Definition hit (a : visit V E) : option proposal :=
  match offer a with
  | Some q => if certify a q then Some q else None
  | None => None
  end.

Lemma certified a q : hit a = Some q ->
  pc a = source q /\ profile_ok (demand a) (given q) = true /\
  complete (length (live a)) (P (pc a)) (arms q) = true.
Proof.
  unfold hit. destruct (offer a) as [b|]; [|discriminate].
  destruct (certify a b) eqn:H; [|discriminate].
  intro Q. inversion Q; subst. unfold certify in H.
  now rewrite !andb_true_iff, Nat.eqb_eq in H; tauto.
Qed.

Theorem selected_gate (X : Type) a q : hit a = Some q ->
  pc a = source q /\
  (forall (bind : X -> list V -> Prop) x s,
     global M default bind (demand a) x s <-> global M default bind (given q) x s) /\
  (forall z, prior M default (demand a) z <-> prior M default (given q) z).
Proof.
  intro H. destruct (certified a H) as [A [C _]]. split; auto.
  now apply gate_sound.
Qed.

Definition plain (a : visit V E) := enabled M default (live a) (P (pc a)).
Definition selected (a : visit V E) :=
  match hit a with
  | Some q => enabled M default (live a) (arms q)
  | None => plain a
  end.

Theorem selection_permutation a : Permutation (plain a) (selected a).
Proof.
  unfold selected. destruct (hit a) as [q|] eqn:H; auto.
  apply complete_family. exact (proj2 (proj2 (certified a H))).
Qed.

Lemma plain_spec a r :
  In r (plain a) <->
  exists b, In b (P (pc a)) /\ execute M default (live a) b = Some r.
Proof.
  unfold plain, enabled. rewrite in_flat_map. split.
  - intros [b [B R]]. exists b. split; auto.
    destruct (execute M default (live a) b) as [s|]; simpl in R; [|contradiction].
    destruct R as [->|[]]. reflexivity.
  - intros [b [B R]]. exists b. now rewrite R; simpl; auto.
Qed.

Theorem selected_spec a r :
  In r (selected a) <->
  exists b, In b (P (pc a)) /\ execute M default (live a) b = Some r.
Proof. now rewrite <- (in_both r (selection_permutation a)), plain_spec. Qed.
End Selection.

Inductive blocked := Steps | Capacity | Solver | Stalled.
Inductive result (V E : Type) :=
| Ended (t : terminal) (h : history V E)
| Open (reason : blocked) (a : visit V E).
Arguments Ended {V E}.
Arguments Open {V E}.

(** An allowance describes the resource decision at this visit. The
    equality below compares checks under the same allowance per history.
    In particular it does not infer the same global schedule from merely
    having the same initial budget. *)
Inductive allowance := Postpone | Limit (k : nat) | All.
Definition permit (c : allowance) (n : nat) :=
  match c with Postpone => false | Limit k => n <=? k | All => true end.

Definition producer V E := visit V E -> list (outcome V E).
Definition expansion V E := visit V E -> list (result V E).

Section Tree.
Context {V E : Type} (plan : visit V E -> allowance).

Definition follow (more : expansion V E) (a : visit V E) (ok : bool)
    (r : outcome V E) : list (result V E) :=
  match destination r with
  | Finish t => [Ended t (extend a r)]
  | Resume next =>
    let b := arrive a r next in
    if ok then more b else [Open Capacity b]
  end.

Definition spread (more : expansion V E) (a : visit V E) (c : allowance)
    (rs : list (outcome V E)) :=
  if Nat.eqb (length rs) 0 then [Open Stalled a]
  else flat_map (follow more a (permit c (length rs))) rs.

Fixpoint explore (fuel : nat) (out : producer V E) (a : visit V E) : list (result V E) :=
  match fuel with
  | 0 => [Open Steps a]
  | S n =>
    match plan a with
    | Postpone => [Open Solver a]
    | Limit 0 => [Open Capacity a]
    | c => spread (explore n out) a c (out a)
    end
  end.

Lemma concat_permutation {A B} (f g : A -> list B) (xs ys : list A) :
  Permutation xs ys -> (forall x, Permutation (f x) (g x)) ->
  Permutation (flat_map f xs) (flat_map g ys).
Proof.
  intros P H. eapply Permutation_trans; [apply Permutation_flat_map; exact P|].
  clear P. induction ys as [|y ys IH]; simpl; auto.
  apply Permutation_app; auto.
Qed.

Lemma spread_equiv (f g : expansion V E) a c rs ss :
  (forall b, Permutation (f b) (g b)) -> Permutation rs ss ->
  Permutation (spread f a c rs) (spread g a c ss).
Proof.
  intros H P. unfold spread. rewrite (Permutation_length P).
  destruct (Nat.eqb (length ss) 0); auto.
  apply concat_permutation; auto. intro r. unfold follow.
  destruct (destination r), (permit c (length ss)); auto.
Qed.

Theorem exploration_equiv fuel (out alt : producer V E) :
  (forall a, Permutation (out a) (alt a)) ->
  forall a, Permutation (explore fuel out a) (explore fuel alt a).
Proof.
  intro H. induction fuel as [|n IH]; intros a; simpl; auto.
  destruct (plan a) as [|[|k]|]; auto; apply spread_equiv; auto.
Qed.

Theorem reuse_exact (M : semantics V E) default P demand offer fuel a :
  Permutation (explore fuel (plain M default P) a)
              (explore fuel (selected M default P demand offer) a).
Proof. apply exploration_equiv. apply selection_permutation. Qed.

(** Ask for any collection of rows from each history. Even a query that
    repeats a row once per actual event preserves its full multiplicity. *)
Theorem query_exact {A} (ask : result V E -> list A)
    (M : semantics V E) default P demand offer fuel a :
  Permutation (flat_map ask (explore fuel (plain M default P) a))
              (flat_map ask (explore fuel (selected M default P demand offer) a)).
Proof. apply Permutation_flat_map, reuse_exact. Qed.
End Tree.
