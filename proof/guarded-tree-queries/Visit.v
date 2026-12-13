(** One static position can be reached repeatedly. A rank counts visits
    to this position alone, after the two candidates have been selected. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
Set Implicit Arguments.

Definition active {O} (cells : list O) := exists y, In y cells.

Definition describes {O} (cells : list O) (event : option O) :=
  forall y, In y cells <-> event = Some y.

Definition tests {O} (cells other : list O) (cmp : O -> O -> option bool)
    (r : option bool) :=
  exists y z, In y cells /\ In z other /\ cmp y z = r.

Definition violation {O} (cells other : list O) (cmp : O -> O -> option bool) :=
  (active cells /\ ~ active other) \/
  (~ active cells /\ active other) \/
  tests cells other cmp (Some false).

Definition blocked {O} (cells other : list O) cmp :=
  tests cells other cmp None.

(** Missing equality evidence is permitted. A proof or refutation must
    be correct whenever both represented occurrences are active. *)
Definition faithful {O} (cells other : list O) (cmp : O -> O -> option bool) :=
  forall y z, In y cells -> In z other ->
  match cmp y z with
  | Some true => y = z
  | Some false => y <> z
  | None => True
  end.

Lemma active_exact {O} cells (event : option O) :
  describes cells event -> (active cells <-> event <> None).
Proof.
  intro H. split.
  - intros [y E]. apply H in E. congruence.
  - destruct event as [y|]; [intros _; exists y; now apply H|congruence].
Qed.

Theorem violation_sound {O} cells other (x y : option O) cmp :
  describes cells x -> describes other y -> faithful cells other cmp ->
  violation cells other cmp -> x <> y.
Proof.
  intros H K F. unfold violation. rewrite (active_exact H), (active_exact K).
  intros [[A B]|[[A B]|[u [v [I [J E]]]]]]; [intro E; apply B; now rewrite <- E|intro E; apply A; now rewrite E|].
  specialize (F u v I J). rewrite E in F. apply H in I. apply K in J. congruence.
Qed.

Theorem clear_sound {O} cells other (x y : option O) cmp :
  describes cells x -> describes other y -> faithful cells other cmp ->
  ~ violation cells other cmp -> ~ blocked cells other cmp -> x = y.
Proof.
  intros H K F D B. unfold violation in D.
  rewrite (active_exact H), (active_exact K) in D.
  destruct x as [u|], y as [v|]; try reflexivity.
  - assert (I : In u cells) by now apply H.
    assert (J : In v other) by now apply K.
    specialize (F u v I J).
    destruct (cmp u v) as [[|]|] eqn:E; simpl in F.
    + now subst.
    + exfalso. apply D. right. right. exists u,v. auto.
    + exfalso. apply B. exists u,v. auto.
  - exfalso. apply D. left. split; congruence.
  - exfalso. apply D. right. left. split; congruence.
Qed.

Lemma word_ext {O} (u v : list O) :
  (forall i, nth_error u i = nth_error v i) -> u = v.
Proof.
  revert v. induction u as [|x u IH]; intros [|y v] H;
    try (now specialize (H 0); inversion H).
  assert (E : x = y) by (specialize (H 0); now inversion H).
  f_equal; [assumption|]. apply IH. exact (fun i => H (S i)).
Qed.

Theorem bounded_word_ext {O} (u v : list O) bound :
  length u <= bound -> length v <= bound ->
  (forall i, i < bound -> nth_error u i = nth_error v i) -> u = v.
Proof.
  intros A B H. apply word_ext. intro i. destruct (Nat.lt_ge_cases i bound).
  - now apply H.
  - rewrite (proj2 (nth_error_None u i)), (proj2 (nth_error_None v i)); auto; lia.
Qed.
