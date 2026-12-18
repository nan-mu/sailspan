From Stdlib Require Import Arith Lia List Bool.
From Sailspan.Lengths Require Import Coverage Packing Extrema Family Header.
Import ListNotations.

Inductive kind := Headers | Gate74 | Gate82.
Definition classifier m :=
  match m with
  | Headers => header
  | Gate74 => comparisons 74
  | Gate82 => comparisons 82
  end.
Definition group (m : kind) := by_class (classifier m).
Definition representatives := [13;14;74;82;1518].
Definition constraints :=
  [Range 0 13; Range 14 33; Range 74 74; Range 82 82; Range 1518 1518].

Lemma each_needed h :
  In h constraints -> exists m, required fst keep (group m) (group m) h.
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[]]]]]].
  - exists Headers. exact early_interval.
  - exists Headers. exact middle_interval.
  - exists Gate74. apply threshold_only with (field:=61); lia.
  - exists Gate82. apply threshold_only with (field:=69); lia.
  - exists Gate82. apply last_only. lia.
Qed.

Definition common ls := forall m, covers fst keep ls (group m) (group m).

Definition meets ls :=
  (exists n, In n ls /\ n <= 13) /\
  (exists n, In n ls /\ 14 <= n <= 33) /\
  In 74 ls /\ In 82 ls /\ In 1518 ls.

Lemma header_cover ls :
  meets ls -> covers fst keep ls (by_class header) (by_class header).
Proof.
  intros [(a & L & P) [(b & M & Q) [H _]]] [n i] k [[N I] <-].
  assert (A : forall m, In m ls -> m <= 1518 ->
       header (m,i) = header (n,i) ->
       represents fst keep ls (by_class header) (n,i) (header (n,i))).
  { intros m U C D. exists (m,i). unfold keep, by_class, legal.
    cbn [fst snd] in *. repeat split; auto. }
  unfold header in A |- *. cbn [fst] in A |- *.
  destruct (n <? 14).
  - apply A with a; [assumption|lia|]. destruct (Nat.ltb_spec a 14); auto; lia.
  - destruct (n <? 34).
    + apply A with b; [assumption|lia|].
      destruct (Nat.ltb_spec b 14); [lia|].
      destruct (Nat.ltb_spec b 34); auto; lia.
    + apply A with 74; [assumption|lia|reflexivity].
Qed.

Lemma sufficient ls : meets ls -> common ls.
Proof.
  intros H [| |].
  - now apply header_cover.
  - destruct H as [(s & I & B) [_ [A [Y Z]]]].
    apply three_lengths with (short:=s); auto; lia.
  - destruct H as [(s & I & B) [_ [A [Y Z]]]].
    apply three_lengths with (short:=s); auto; lia.
Qed.

Definition test_lengths (ls : list nat) :=
  existsb (fun n => n <=? 13) ls &&
  existsb (fun n => (14 <=? n) && (n <=? 33)) ls &&
  existsb (Nat.eqb 74) ls && existsb (Nat.eqb 82) ls &&
  existsb (Nat.eqb 1518) ls.

Lemma member n ls : existsb (Nat.eqb n) ls = true <-> In n ls.
Proof.
  rewrite existsb_exists. split.
  - intros (m & H & E). now apply Nat.eqb_eq in E; subst.
  - intro H. exists n. now rewrite Nat.eqb_refl.
Qed.

Lemma test_iff ls : test_lengths ls = true <-> meets ls.
Proof.
  unfold test_lengths, meets.
  rewrite !andb_true_iff, !member, !existsb_exists.
  split.
  - intros [[[[[a [A B]] [b [C D]]] E] F] G].
    apply Nat.leb_le in B. apply andb_true_iff in D as [L U].
    apply Nat.leb_le in L. apply Nat.leb_le in U. firstorder.
  - intros [(a & A & B) [(b & C & L & U) [E [F G]]]].
    repeat split; auto.
    + exists a. now rewrite Nat.leb_le.
    + exists b. now rewrite andb_true_iff, !Nat.leb_le.
Qed.

Theorem five_suffice : common representatives.
Proof. apply sufficient. apply test_iff. reflexivity. Qed.

(* The bound concerns the common list independently of which program
   needs each length. *)
Theorem five_minimum ls : common ls -> 5 <= length ls.
Proof.
  intros C.
  refine (@family_minimum kind input label fst (fun _ => keep) group
    constraints representatives each_needed _ _ five_suffice ls C).
  - intros h [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [first last]; lia.
  - reflexivity.
Qed.

Theorem distinct_minimum ls :
  common ls -> 5 <= length (nodup Nat.eq_dec ls).
Proof.
  intros C. apply five_minimum. intro m.
  eapply more_lengths; [|exact (C m)].
  intros n I. now apply nodup_In.
Qed.

Theorem common_requirements ls : common ls -> meets ls.
Proof.
  intro C. unfold meets.
  assert (H : hits constraints ls).
  { intros h I. destruct (each_needed h I) as [m M].
    destruct M as (x & k & X & _ & _ & B).
    destruct (C m x k X) as (y & N & K & P).
    exists (fst y). split; auto. apply B. exists y. auto. }
  destruct (H (Range 0 13) (or_introl eq_refl)) as (a & A & L).
  destruct (H (Range 14 33) ltac:(right; now left)) as (b & B & M).
  destruct (H (Range 74 74) ltac:(right; right; now left)) as (u & U & D).
  destruct (H (Range 82 82) ltac:(right; right; right; now left)) as (v & V & E).
  destruct (H (Range 1518 1518) ltac:(right; right; right; right; now left))
    as (w & W & F).
  unfold inside in *. cbn [first last] in *.
  split; [exists a;split;auto;lia|]. split; [exists b;auto|].
  replace u with 74 in U by lia. replace v with 82 in V by lia.
  replace w with 1518 in W by lia. auto.
Qed.

Theorem characterization ls : common ls <-> meets ls.
Proof. split; [apply common_requirements|apply sufficient]. Qed.

Theorem check_common ls : test_lengths ls = true <-> common ls.
Proof. rewrite test_iff. symmetry. apply characterization. Qed.

Lemma gate82_three :
  covers fst keep [81;82;1518] (group Gate82) (group Gate82).
Proof.
  apply three_lengths with (short:=81); try lia; cbn [In]; tauto.
Qed.

Example two_distinct_comparisons :
  comparisons 82 (1514,1504) = Pair true false /\
  comparisons 82 (1518,1504) = Pair true true.
Proof. split; reflexivity. Qed.

Definition rejected k :=
  match k with Pair large fits => orb large (negb fits) | _ => false end.

Example same_final_branch :
  rejected (comparisons 82 (1514,1504)) = true /\
  rejected (comparisons 82 (1518,1504)) = true.
Proof. split; reflexivity. Qed.
