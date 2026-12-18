From Stdlib Require Import Arith List Lia Bool.
From Sailspan.Lengths Require Import Coverage Search.
Import ListNotations.
Set Implicit Arguments.

Section Query.
Context {A : Type}.
Variable all : list A.

Definition scan : query A := fun test =>
  match find test all with Some a => Found a | None => Absent end.

Lemma scan_excludes (complete : forall a, In a all) : excludes scan.
Proof.
  unfold excludes, scan. intros test Q a.
  destruct (find test all) eqn:E; [discriminate|].
  exact (find_none test _ E a (complete a)).
Qed.

Lemma scan_responds : responsive scan.
Proof.
  unfold responsive, scan. intro test. destruct (find test all) eqn:E; [right|auto].
  exists a. split; [reflexivity|exact (proj2 (find_some _ _ E))].
Qed.

End Query.

Section Count.
Context {A : Type}.
Variables f g : A -> bool.
Hypothesis subtest : forall a, g a = true -> f a = true.

Lemma fewer xs :
  length (filter g xs) <= length (filter f xs).
Proof.
  induction xs as [|x xs IH]; simpl; [auto|].
  specialize (@subtest x). destruct (g x), (f x); simpl; try lia.
Qed.

Lemma strictly_fewer xs x :
  In x xs -> f x = true -> g x = false ->
  length (filter g xs) < length (filter f xs).
Proof.
  intros I T F. induction xs as [|y ys IH]; [contradiction|].
  destruct I as [->|I].
  - simpl. rewrite T, F. apply Nat.lt_succ_r. apply fewer.
  - specialize (IH I). pose proof (@subtest y) as H.
    simpl. destruct (g y), (f y); simpl; lia.
Qed.

End Count.

Section Termination.
Context {X K : Type}.
Variable len : X -> nat.
Variable keep : X -> X -> bool.
Variable lengths : list nat.
Variables source target : X -> K -> bool.
Variables (ask : query (X*K)) (complete : query X).
Variable build : X -> X -> X -> X.

Local Abbreviation out := (outstanding len keep lengths source target).
Local Abbreviation ok := (serves len keep lengths target).
Local Abbreviation run := (search len keep lengths source target ask complete build).

(* This list provides a measure only. The search itself can operate on
   symbolic formulas without traversing this list. *)
Variable points : list (X*K).
Hypothesis includes : forall x k, source x k = true -> In (x,k) points.
Definition left_count plans := length (filter (out plans) points).

Lemma progress plans f x k :
  out plans (x,k) = true -> ok (x,k) (f x) = true ->
  left_count (f::plans) < left_count plans.
Proof.
  intros O Y. unfold left_count.
  eapply strictly_fewer with (x := (x,k)).
  - intros [z j] Q. apply out_iff in Q as [P N].
    apply out_iff. split; [assumption|].
    intros g I. apply N. now right.
  - apply out_iff in O. now apply includes.
  - assumption.
  - apply not_true_iff_false. intro Q.
    apply out_iff in Q as [_ N]. specialize (N f (or_introl eq_refl)).
    congruence.
Qed.

Hypothesis good_source : responsive ask.
Hypothesis good_target : responsive complete.
Hypothesis reproduces : forall x k y,
  ok (x,k) y = true -> ok (x,k) (build x y x) = true.

Theorem enough_fuel n plans :
  left_count plans <= n -> run n plans <> Unknown.
Proof.
  induction n as [|n IH] in plans |- *; intro B;
    destruct (good_source (out plans)) as [A|([x k] & A & O)];
    cbn [search]; rewrite A; try discriminate;
    rewrite O; destruct (good_target (ok (x,k))) as [C|(y & C & V)];
    rewrite C; try discriminate;
    pose proof (@reproduces x k y V) as S;
    pose proof (@progress plans (build x y) x k O S) as G.
  - lia.
  - cbn [fst snd]. rewrite S. apply IH. lia.
Qed.

End Termination.

Section FiniteDecision.
Context {X K : Type}.
Variable len : X -> nat.
Variable keep : X -> X -> bool.
Variable lengths : list nat.
Variables source target : X -> K -> bool.
Variables (points : list (X*K)) (inputs : list X).
Hypothesis full_points : forall p, In p points.
Hypothesis full_inputs : forall x, In x inputs.

Definition decide :=
  search len keep lengths source target (scan points) (scan inputs)
    (fun _ y _ => y) (length points) [].

Theorem finite_exact :
  (exists fs, decide = Covered fs) <->
  covers len (fits keep) lengths (present source) (present target).
Proof.
  pose proof (search_sound len keep lengths source target
    (fun _ y _ => y) (scan_excludes points full_points) (scan_excludes inputs full_inputs)
    (length points) []) as S.
  fold decide in S.
  assert (D : decide <> Unknown).
  { unfold decide. eapply enough_fuel with (points:=points).
    - intros. apply full_points.
    - apply scan_responds.
    - apply scan_responds.
    - auto.
    - unfold left_count. pose proof (filter_length (outstanding len keep lengths source target []) points). lia.
  }
  destruct decide as [plans|x k|]; cbn [meaning] in S.
  - split; auto. intros _. exists plans. reflexivity.
  - split.
    + intros [l E]. discriminate.
    + intro H. destruct S as [P A]. exfalso. apply A. now apply H.
  - contradiction.
Qed.

End FiniteDecision.
