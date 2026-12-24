(* Necessary distinct-representative bound for one focused packet byte.
   Whole reads with different labels can compete for the same one-byte
   supplier. A byte inside another wide read is never such a supplier. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Sailspan.commutation Require Import Traces Certificates Refinement.
Import ListNotations.

Definition touches (address : N) e :=
  match e with
  | Packet off n _ | Store off n _ =>
      ((off <=? address) && (address <? off + N.of_nat n))%N
  | _ => false end.
Definition writes_here address e :=
  match e with Store _ _ _ => touches address e | _ => false end.
Definition local_swaps address (apart : event -> event -> bool) :=
  forall x y, apart x y = true ->
    (writes_here address x = false /\ writes_here address y = false) \/
    touches address x = false \/ touches address y = false.

Definition ranks := N -> nat.
Definition advance_at (r : ranks) (x : event) (a : N) :=
  if writes_here a x then S (r a) else r a.
Definition unit (b : bool) := if b then 1 else 0.
Definition observes (f : ranks -> event -> bool) :=
  forall x r t, (forall a, touches a x = true -> r a = t a) -> f r x = f t x.
Fixpoint total (f : ranks -> event -> bool) (r : ranks) xs :=
  match xs with [] => 0 | x::tail => unit (f r x) + total f (advance_at r x) tail end.

Lemma same_ranks f : observes f -> forall xs r t,
  (forall a, r a = t a) -> total f r xs = total f t xs.
Proof.
  intros H xs. induction xs as [|x xs IH]; intros r t eq; [reflexivity|].
  cbn [total]. rewrite (H x r t) by auto. f_equal. apply IH.
  intro a. unfold advance_at. now rewrite eq.
Qed.

Lemma unaffected apart x y :
  (forall a, local_swaps a apart) -> apart x y = true ->
  forall r a, touches a y = true -> advance_at r x a = r a.
Proof.
  intros safe A r a T. unfold advance_at.
  destruct (safe a x y A) as [[X _]|[X|X]].
  - now rewrite X.
  - destruct x; cbn [writes_here]; auto. now rewrite X.
  - congruence.
Qed.

Lemma swap_total apart f xs ys :
  (forall a, local_swaps a apart) -> observes f ->
  swaps apart xs ys -> forall r, total f r xs = total f r ys.
Proof.
  intros safe H moves. induction moves as [w|x u v _ IH|x y w A|u v w _ L _ R];
    intro r; cbn [total].
  - reflexivity.
  - now rewrite IH.
  - assert (sym : forall a, local_swaps a (fun p q => apart q p)).
    { unfold local_swaps in *. intros a p q E. specialize (safe a q p E). tauto. }
    rewrite (H y (advance_at r x) r (unaffected _ _ _ safe A r)).
    rewrite (H x (advance_at r y) r (unaffected _ y x sym A r)).
    rewrite (same_ranks f H w (advance_at (advance_at r x) y)
             (advance_at (advance_at r y) x)).
    + lia.
    + intro a. unfold advance_at. now destruct (writes_here a x), (writes_here a y).
  - now rewrite L,R.
Qed.

(* The two bytes are keyed independently by address, value and writer
   rank. select may choose any subset of the two-byte labels. *)
Definition selection := N -> N -> nat -> nat -> bool.
Section Supply.
Variable focus value : N.
Variable rank : nat.
Variable select : selection.
Definition focused (o v : N) k :=
  (N.eqb o focus && N.eqb v value && Nat.eqb k rank).
Definition wide o v i j :=
  select o v i j &&
  (focused o (v mod 256) i || focused (o+1) ((v / 256) mod 256) j).
Definition wants (r : ranks) e :=
  match e with
  | Packet o 2 v => wide o v (r o) (r (o+1)%N)
  | _ => false end.
Definition offers (r : ranks) e :=
  match e with
  | Packet o 1 v => focused o v (r o)
  | _ => wants r e end.

Lemma wants_local : observes wants.
Proof.
  intros e r t H. destruct e as [o [|[|[|n]]] v| | | |]; try reflexivity.
  cbn [wants]. rewrite (H o), (H (o+1)%N); try reflexivity;
    cbn [touches]; rewrite andb_true_iff, N.leb_le, N.ltb_lt; lia.
Qed.
Lemma offers_local : observes offers.
Proof.
  intros e r t H. destruct e as [o [|[|n]] v| | | |]; try reflexivity.
  - cbn [offers]. rewrite (H o); try reflexivity.
    cbn [touches]. rewrite andb_true_iff, N.leb_le, N.ltb_lt. lia.
  - apply wants_local. exact H.
Qed.
Lemma kept r e : unit (wants r e) <= unit (offers r e).
Proof. destruct e as [o [|[|n]] v| | | |]; simpl; auto; lia. Qed.
Lemma split_bound o v i j :
  unit (wide o v i j) <=
  unit (focused o (v mod 256) i) + unit (focused (o+1) ((v / 256) mod 256) j).
Proof.
  unfold wide, unit. destruct (select o v i j), (focused o (v mod 256) i),
    (focused (o+1) ((v / 256) mod 256) j); simpl; lia.
Qed.

Lemma read_ranks r o n v : advance_at r (Packet o n v) = r.
Proof. reflexivity. Qed.

Lemma word_supply side plan : forall r,
  total wants r (word side plan) <= total offers r (word (negb side) plan).
Proof.
  induction plan as [|b tail IH]; intro r; [reflexivity|].
  change (total wants r (expand side b ++ word side tail) <=
          total offers r (expand (negb side) b ++ word (negb side) tail)).
  destruct b as [e|w o v|w m k o v].
  - cbn [expand app total]. apply Nat.add_le_mono; auto using kept.
  - specialize (IH r). pose proof (split_bound o v (r o) (r (o+1)%N)) as B.
    destruct side,w; cbn [expand Bool.eqb negb emit digits singles app total
      advance_at writes_here offers wants]; change (unit false) with 0;
      rewrite !read_ranks; cbn [negb] in IH; lia.
  - specialize (IH r). destruct side,w; cbn [expand Bool.eqb negb emit digits singles
      app total advance_at writes_here offers wants unit]; exact IH.
Qed.

Theorem supply_necessary apart ml mr xs ys plan side :
  (forall a, local_swaps a apart) ->
  verify event_dec apart ml xs (word true plan) = true ->
  verify event_dec apart mr ys (word false plan) = true ->
  total wants (fun _=>0) (if side : bool then xs else ys) <=
  total offers (fun _=>0) (if side then ys else xs).
Proof.
  rewrite !verify_spec. intros safe L R.
  apply (execute_sound apart) in L. apply (execute_sound apart) in R.
  destruct side.
  - rewrite (swap_total _ _ _ _ safe wants_local L),
            (swap_total _ _ _ _ safe offers_local R). apply (word_supply true).
  - rewrite (swap_total _ _ _ _ safe wants_local R),
            (swap_total _ _ _ _ safe offers_local L). apply (word_supply false).
Qed.
End Supply.

Print Assumptions swap_total.
Print Assumptions word_supply.
Print Assumptions supply_necessary.

(* At one ranked byte let each row be the two counts of a single wide
   label. Selecting every positive deficit gives the strongest subset
   bound, even when multiple labels need this same byte. *)
Section Counts.
Definition sum (f:nat -> nat -> nat) (rows:list (nat*nat)) :=
  fold_right (fun p n => f (fst p) (snd p) + n) 0 rows.
Definition excess := sum Nat.sub.
Definition left_count := sum (fun l _ => l).
Definition right_count := sum (fun _ r => r).
Definition surplus (p:nat*nat) := snd p <? fst p.

Lemma strongest rows choose :
  left_count (filter choose rows) <= right_count (filter choose rows) + excess rows.
Proof.
  unfold left_count,right_count,excess,sum.
  induction rows as [|[l r] tail IH]; [reflexivity|].
  cbn [filter]. destruct (choose (l,r)); cbn [fold_right fst snd]; lia.
Qed.
Lemma realizes_bound rows :
  left_count (filter surplus rows) = right_count (filter surplus rows) + excess rows.
Proof.
  unfold left_count,right_count,excess,sum,surplus.
  induction rows as [|[l r] tail IH]; [reflexivity|].
  cbn [filter fst snd]. destruct (r <? l) eqn:E; cbn [fold_right fst snd];
    [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E]; lia.
Qed.

Theorem subset_bound rows singles :
  (forall choose, left_count (filter choose rows) <=
                  right_count (filter choose rows) + singles) <->
  excess rows <= singles.
Proof.
  split.
  - intro H. specialize (H surplus). rewrite realizes_bound in H. lia.
  - intros H choose. pose proof (strongest rows choose). lia.
Qed.

(* For reads of width one or two, reserve excess wide demands on the
   opposite side. After these reservations the residual singles balance. *)
Definition reverse_excess := sum (fun l r => r-l).
Theorem residual_singles rows l r :
  left_count rows + l = right_count rows + r ->
  excess rows <= r -> reverse_excess rows <= l ->
  l - reverse_excess rows = r - excess rows.
Proof.
  assert (E : left_count rows + reverse_excess rows = right_count rows + excess rows).
  { unfold left_count,right_count,excess,reverse_excess,sum.
    induction rows as [|[i j] rest IH]; cbn [fold_right fst snd]; lia. }
  lia.
Qed.
End Counts.
Print Assumptions subset_bound.
Print Assumptions residual_singles.
