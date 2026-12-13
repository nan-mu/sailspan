From Stdlib Require Import Arith Lia List.
From Sailspan.Lengths Require Import Coverage Packing Extrema Family.
Import ListNotations.

(* A small mathematical model of length-sensitive predicates. A comparison
   only belongs to the result when control reaches it. The second natural
   is the unsigned header field (padding when too short). *)
Definition input := (nat * nat)%type.
Definition legal (x : input) := fst x <= 1518 /\ snd x <= 255 * 256 + 255.
Definition keep (x y : input) :=
  18 <= fst x -> 18 <= fst y -> snd x = snd y.

Inductive label := Early | Middle | Ready | Pair (large fits : bool).
Definition by_class (f : input -> label) (x : input) k :=
  legal x /\ f x = k.

Definition comparisons (threshold : nat) (x : input) :=
  if fst x <? threshold then Early
  else Pair (1500 <? snd x) (14 + snd x <=? fst x).

Definition header (x : input) :=
  if fst x <? 14 then Early
  else if fst x <? 34 then Middle else Ready.

Lemma bounds_from_class f l u field k :
  l <= u -> u <= 1518 -> field <= 255 * 256 + 255 ->
  f (l,field) = k -> f (u,field) = k ->
  (forall n i, n <= 1518 -> i <= 255 * 256 + 255 -> keep (l,field) (n,i) ->
    f (n,i) = k -> l <= n <= u) ->
  required fst keep (by_class f) (by_class f) (Range l u).
Proof.
  intros A B C L U F.
  exists (l,field),k. split.
  - split; [unfold legal; cbn [fst snd]; lia|exact L].
  - split.
    + exists (l,field). unfold by_class, legal, keep.
      cbn [fst snd first]. repeat split; auto; lia.
    + split.
      * exists (u,field). unfold by_class, legal, keep.
        cbn [fst snd last]. repeat split; auto; lia.
      * intros n ([m i] & E & K & [M I] & T).
        cbn [fst snd] in E,M,I. subst m. exact (F n i M I K T).
Qed.

Lemma early_interval :
  required fst keep (by_class header) (by_class header) (Range 0 13).
Proof.
  eapply bounds_from_class with (field:=0) (k:=Early); try lia; try reflexivity.
  intros n i _ _ _ E. unfold header in E. cbn [fst] in E.
  destruct (Nat.ltb_spec n 14); [lia|].
  destruct (n <? 34); discriminate.
Qed.

Lemma middle_interval :
  required fst keep (by_class header) (by_class header) (Range 14 33).
Proof.
  eapply bounds_from_class with (field:=0) (k:=Middle); try lia; try reflexivity.
  intros n i _ _ _ E. unfold header in E. cbn [fst] in E.
  destruct (Nat.ltb_spec n 14); [discriminate|].
  destruct (Nat.ltb_spec n 34); [lia|discriminate].
Qed.

Lemma threshold_only t field :
  18 <= t <= 1518 -> 14 + field = t + 1 -> field <= 1500 ->
  required fst keep (by_class (comparisons t)) (by_class (comparisons t)) (Range t t).
Proof.
  intros B H F.
  assert (E : comparisons t (t,field) = Pair false false).
  { unfold comparisons. cbn [fst snd].
    rewrite Nat.ltb_irrefl.
    destruct (Nat.ltb_spec 1500 field); [lia|].
    destruct (Nat.leb_spec0 (14+field) t); [lia|auto]. }
  eapply bounds_from_class with (field:=field) (k:=Pair false false); try lia; try exact E.
  intros n i N _ C J. unfold comparisons in J. unfold keep in C.
  cbn [fst snd] in C,J. destruct (Nat.ltb_spec n t); [discriminate|].
  assert (field = i) by (apply C;lia). subst i.
  destruct (Nat.leb_spec0 (14+field) n); [discriminate|lia].
Qed.

Lemma last_only t :
  18 <= t <= 1518 ->
  required fst keep (by_class (comparisons t)) (by_class (comparisons t))
    (Range 1518 1518).
Proof.
  intro B.
  assert (E : comparisons t (1518,1504) = Pair true true).
  { unfold comparisons. cbn [fst snd].
    destruct (Nat.ltb_spec 1518 t); [lia|reflexivity]. }
  eapply bounds_from_class with (field:=1504) (k:=Pair true true); try lia; try exact E.
  intros n i N _ C J. unfold comparisons in J. unfold keep in C.
  cbn [fst snd] in C,J. destruct (Nat.ltb_spec n t); [discriminate|].
  assert (1504 = i) by (apply C;lia). subst i.
  destruct (Nat.leb_spec0 (14+1504) n); [lia|discriminate].
Qed.

Lemma three_lengths t short ls :
  18 <= t <= 1518 -> short < t -> In short ls -> In t ls -> In 1518 ls ->
  covers fst keep ls (by_class (comparisons t)) (by_class (comparisons t)).
Proof.
  intros T S E M H [n i] k [[N I] <-].
  cbn [fst snd] in N,I.
  assert (A : forall m, In m ls -> m <= 1518 ->
       comparisons t (m,i) = comparisons t (n,i) ->
       represents fst keep ls (by_class (comparisons t)) (n,i) (comparisons t (n,i))).
  { intros m U C D. exists (m,i). unfold keep, by_class, legal.
    cbn [fst snd]. repeat split; auto. }
  unfold comparisons in A |- *. cbn [fst snd] in A |- *.
  destruct (Nat.ltb_spec n t).
  - apply A with short; [auto|lia|]. destruct (Nat.ltb_spec short t); auto; lia.
  - destruct (Nat.leb_spec0 (14+i) n).
    + apply A with 1518; [auto|lia|].
      destruct (Nat.ltb_spec 1518 t); [lia|].
      destruct (Nat.leb_spec0 (14+i) 1518); [auto|lia].
    + apply A with t; [auto|lia|]. rewrite Nat.ltb_irrefl.
      destruct (Nat.leb_spec0 (14+i) t); [lia|auto].
Qed.
