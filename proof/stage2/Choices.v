(* The private choice is fixed for the entire chain, not at each
   observation. Decode a single mask in declaration order, low bits first.
   The finite decision applies only when every valuation can be included. *)
From Stdlib Require Import Arith List Bool Lia.
Import ListNotations.

Fixpoint unpack (ws:list nat) (mask:nat) :=
  match ws with
  | [] => []
  | w::rest => mask mod 2^w :: unpack rest (mask / 2^w)
  end.

Fixpoint bits (ws:list nat) :=
  match ws with [] => 0 | w::rest => w + bits rest end.

Definition valuation ws xs := Forall2 (fun w x => x < 2^w) ws xs.
Definition assignments ws := map (unpack ws) (seq 0 (2^bits ws)).

Lemma legal ws n : valuation ws (unpack ws n).
Proof.
  revert n. induction ws as [|w rest IH]; intros n; simpl; constructor; auto.
  apply Nat.mod_upper_bound. apply Nat.pow_nonzero. discriminate. apply IH.
Qed.

Lemma complete ws xs : valuation ws xs ->
  exists n, n < 2^bits ws /\ unpack ws n = xs.
Proof.
  induction 1 as [|w x ws xs X V IH].
  - exists 0. simpl. auto.
  - destruct IH as (n & N & D). exists (x + n * 2^w).
    assert (P: 2^w <> 0) by (apply Nat.pow_nonzero; discriminate).
    cbn [bits unpack]. rewrite Nat.pow_add_r. split.
    + nia.
    + rewrite Nat.Div0.mod_add, Nat.div_add by assumption.
      rewrite Nat.mod_small, Nat.div_small by assumption. simpl. now rewrite D.
Qed.

Theorem exact_assignments ws xs :
  In xs (assignments ws) <-> valuation ws xs.
Proof.
  unfold assignments. rewrite in_map_iff. split.
  - intros (n & <- & _). apply legal.
  - intros V. destruct (complete _ _ V) as (n & N & D).
    exists n. split; auto. apply in_seq. lia.
Qed.

Section Histories.
Context {Input History : Type}.
Variable run : Input -> list nat -> list History.
Definition histories ws u := flat_map (run u) (assignments ws).

Lemma exact_history ws u h :
  In h (histories ws u) <-> exists v, valuation ws v /\ In h (run u v).
Proof. unfold histories. rewrite in_flat_map. now setoid_rewrite exact_assignments. Qed.

Variable peer : Input -> list nat -> list History.
Variable matches : Input -> History -> History -> Prop.

Theorem coverage l r u :
  (forall x, In x (histories l u) ->
     exists y, In y (flat_map (peer u) (assignments r)) /\ matches u x y) <->
  (forall v x, valuation l v -> In x (run u v) ->
     exists w y, valuation r w /\ In y (peer u w) /\ matches u x y).
Proof.
  split.
  - intros C v x V X. assert (I: In x (histories l u)) by (apply exact_history; eauto).
    destruct (C x I) as (y & Y & M).
    apply in_flat_map in Y as (w & W & S). apply exact_assignments in W. eauto.
  - intros C x I. apply exact_history in I as (v & V & X).
    destruct (C v x V X) as (w & y & W & Y & M).
    exists y. split; auto. apply in_flat_map. exists w. rewrite exact_assignments. auto.
Qed.
End Histories.
Print Assumptions exact_assignments.
Print Assumptions exact_history.
Print Assumptions coverage.
