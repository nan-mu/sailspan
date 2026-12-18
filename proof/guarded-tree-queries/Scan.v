(** Scan a finite list of local visit ranks. The first failure and the
    first missing proof both stop the scan. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Sailspan.Queries Require Import Domain.
Import ListNotations.
Set Implicit Arguments.

Section Scan.
  Context {A : Type}.
  Variable test : nat -> answer A.

  Fixpoint scan (ranks : list nat) : answer (nat * A) :=
    match ranks with
    | [] => Excluded
    | k :: rest =>
      match test k with
      | Witness a => Witness (k,a)
      | Inconclusive => Inconclusive
      | Excluded => scan rest
      end
    end.

  Lemma scan_clear ranks :
    scan ranks = Excluded <-> forall k, In k ranks -> test k = Excluded.
  Proof.
    induction ranks as [|k rest IH]; simpl; [tauto|].
    destruct (test k) eqn:E.
    - split; [discriminate|intro F; specialize (F k (or_introl eq_refl)); congruence].
    - rewrite IH. split.
      + intros H j [<-|I]; auto.
      + intros H j I. apply H. now right.
    - split; [discriminate|intro F; specialize (F k (or_introl eq_refl)); congruence].
  Qed.

  Lemma scan_first ranks k a :
    scan ranks = Witness (k,a) ->
    exists before after,
      ranks = before ++ k :: after /\
      (forall j, In j before -> test j = Excluded) /\
      test k = Witness a.
  Proof.
    induction ranks as [|j ranks IH]; simpl; [discriminate|].
    destruct (test j) eqn:E; [| |discriminate].
    - intro F. inversion F. subst. exists [], ranks. simpl. tauto.
    - intros [b [c [L [H K]]]]%IH. subst.
      exists (j::b), c. simpl. repeat split; auto. intros i [<-|I]; auto.
  Qed.

  Lemma scan_pending ranks :
    scan ranks = Inconclusive ->
    exists before j after,
      ranks = before ++ j :: after /\
      (forall i, In i before -> test i = Excluded) /\
      test j = Inconclusive.
  Proof.
    induction ranks as [|j ranks IH]; simpl; [discriminate|].
    destruct (test j) eqn:E; [discriminate| |].
    - intros [b [i [c [L [H K]]]]]%IH. subst.
      exists (j::b),i,c. simpl. repeat split; auto. intros x [<-|I]; auto.
    - intro F. exists [],j,ranks. simpl. tauto.
  Qed.

  Theorem first_in_order bound k a :
    scan (seq 0 bound) = Witness (k,a) ->
    k < bound /\ (forall i, i < k -> test i = Excluded) /\
    test k = Witness a.
  Proof.
    intros [b [c [L [H K]]]]%scan_first.
    assert (F : nth_error (seq 0 bound) (length b) = Some k).
    { rewrite L, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    assert (B : length b < bound).
    { apply (f_equal (@length nat)) in L. rewrite length_seq, length_app in L.
      simpl in L. lia. }
    rewrite nth_error_seq, (proj2 (Nat.ltb_lt _ _) B) in F.
    simpl in F. injection F as F. subst k.
    split; [assumption|]. split; [|assumption]. intros i I. apply H.
    assert (M : nth_error (seq 0 bound) i = Some i) by
      (rewrite nth_error_seq, (proj2 (Nat.ltb_lt _ _) (Nat.lt_trans _ _ _ I B)); reflexivity).
    rewrite L, nth_error_app1 in M by lia. now apply nth_error_In in M.
  Qed.

  Lemma scan_decided ranks :
    (forall k, In k ranks -> test k <> Inconclusive) -> scan ranks <> Inconclusive.
  Proof.
    intros H [b [j [c [-> [_ E]]]]]%scan_pending.
    eapply H; [apply in_or_app; right; now left|exact E].
  Qed.
End Scan.
