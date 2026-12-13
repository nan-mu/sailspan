(** A payload rule for context reads on two XDP layouts. Coordinates
    remain visible even when pointer evidence is unavailable. Integers
    here denote checked, untruncated unsigned values. *)
From Stdlib Require Import Arith.PeanoNat Bool Lia.
Set Implicit Arguments.

Record read := Read { off : nat; width : nat; value : nat }.

Definition same_shape x y :=
  Nat.eqb (off x) (off y) && Nat.eqb (width x) (width y).
Definition pointer x := Nat.ltb (off x) 8.
Definition resolved base len x :=
  negb (pointer x) ||
  (Nat.eqb (width x) 4 &&
     ((Nat.eqb (off x) 0 && Nat.eqb (value x) base) ||
      (Nat.eqb (off x) 4 && Nat.eqb (value x) (base+len)))).

Definition project x :=
  (off x,width x,if pointer x then None else Some (value x)).

Definition inspect base1 base2 len x y :=
  if same_shape x y then
    if resolved base1 len x && resolved base2 len y
    then Some (Nat.eqb (value x) (value y) || (pointer x && pointer y))
    else None
  else Some false.

Lemma shape_correct x y :
  same_shape x y = true <-> off x = off y /\ width x = width y.
Proof. unfold same_shape. now rewrite andb_true_iff, !Nat.eqb_eq. Qed.

Lemma role_correct base len x :
  resolved base len x = true -> pointer x = true ->
  width x = 4 /\
  ((off x = 0 /\ value x = base) \/ (off x = 4 /\ value x = base + len)).
Proof.
  intros H P. unfold resolved in H. rewrite P in H. cbn in H.
  rewrite andb_true_iff, orb_true_iff, !andb_true_iff, !Nat.eqb_eq in H.
  exact H.
Qed.

Theorem inspect_sound b c n x y :
  match inspect b c n x y with
  | Some true => project x = project y /\
                 resolved b n x = true /\ resolved c n y = true
  | Some false => project x <> project y
  | None => same_shape x y = true /\
            (resolved b n x = false \/ resolved c n y = false)
  end.
Proof.
  unfold inspect. destruct (same_shape x y) eqn:S.
  - destruct (resolved b n x && resolved c n y) eqn:V.
    + apply andb_true_iff in V. apply shape_correct in S as [O W].
      unfold project, pointer. rewrite O,W.
      destruct (off y <? 8), (Nat.eqb_spec (value x) (value y));
        simpl; intuition congruence.
    + apply andb_false_iff in V. auto.
  - intro E. unfold project in E. inversion E.
    assert (same_shape x y = true) by (apply shape_correct; auto). congruence.
Qed.

Example same_role_different_locations :
  inspect 100 200 4 (Read 4 4 104) (Read 4 4 204) = Some true.
Proof. reflexivity. Qed.

Example same_number_at_wrong_location :
  inspect 100 200 4 (Read 0 4 100) (Read 0 4 100) = None.
Proof. reflexivity. Qed.

Example empty_packet_still_has_two_roles :
  inspect 100 100 0 (Read 0 4 100) (Read 4 4 100) = Some false.
Proof. reflexivity. Qed.

Example widths_remain_distinct :
  inspect 100 100 0 (Read 0 1 100) (Read 0 4 100) = Some false.
Proof. reflexivity. Qed.

Example equal_fragment_has_no_word_certificate :
  inspect 100 100 0 (Read 0 1 100) (Read 0 1 100) = None.
Proof. reflexivity. Qed.

Example data_bytes_still_matter :
  inspect 100 200 0 (Read 8 1 17) (Read 8 1 19) = Some false.
Proof. reflexivity. Qed.
