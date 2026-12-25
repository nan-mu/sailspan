(* A synchronized plan visits the same nondecreasing pair of byte-write
   counters on both sides. Whole reads at one offset, including ones
   matched by a split on the peer side, occur on this common chain. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Sailspan.commutation Require Import Traces Certificates Refinement ReadSupply.
Import ListNotations.

Section Order.
Variable off : N.

Definition mark i j (r : ranks) e :=
  match e with
  | Packet a 2 _ => N.eqb a off && Nat.eqb (r a) i && Nat.eqb (r (a+1)%N) j
  | _ => false
  end.

Lemma local_mark i j : observes (mark i j).
Proof.
  intros e r t H. destruct e as [a [|[|[|n]]] v| | | |]; try reflexivity.
  cbn [mark]. rewrite (H a),(H (a+1)%N); try reflexivity;
    cbn [touches]; rewrite andb_true_iff,N.leb_le,N.ltb_lt; lia.
Qed.
Lemma at_mark i j r e : mark i j r e = true ->
  r off = i /\ r (off+1)%N = j.
Proof.
  destruct e as [a [|[|[|n]]] v| | | |]; try discriminate.
  cbn [mark]. rewrite !andb_true_iff, N.eqb_eq, !Nat.eqb_eq.
  intros [[-> X] Y]. auto.
Qed.
Lemma monotone i j xs : forall r,
  0 < total (mark i j) r xs -> r off <= i /\ r (off+1)%N <= j.
Proof.
  induction xs as [|e xs IH]; intros r G; cbn [total] in G; [lia|].
  destruct (mark i j r e) eqn:E.
  - apply at_mark in E. lia.
  - cbn [unit] in G. specialize (IH _ G).
    unfold advance_at in IH. destruct (writes_here off e),
      (writes_here (off+1)%N e); lia.
Qed.

Definition after_block r b :=
  match b with Keep e => advance_at r e | _ => r end.
Lemma boundary side i j r b plan :
  0 < total (mark i j) r (word side (b::plan)) ->
  (r off = i /\ r (off+1)%N = j) \/
  0 < total (mark i j) (after_block r b) (word side plan).
Proof.
  intro G. change (0 < total (mark i j) r (expand side b ++ word side plan)) in G.
  destruct b as [e|w o v|w m k o v]; cbn [after_block].
  - cbn [expand app total] in G. destruct (mark i j r e) eqn:M.
    + left. now apply at_mark in M.
    + right. exact G.
  - destruct side,w; cbn [expand Bool.eqb emit digits singles app total] in G;
      try (right; exact G);
      destruct (mark i j r (Packet o 2 v)) eqn:M.
    all: first [left; now apply at_mark in M | right; exact G].
  - destruct side,w; right; exact G.
Qed.

Definition comparable i j k l :=
  (Nat.leb i k && Nat.leb j l) || (Nat.leb k i && Nat.leb l j).
Lemma common_chain i j k l plan : forall r,
  0 < total (mark i j) r (word true plan) ->
  0 < total (mark k l) r (word false plan) ->
  comparable i j k l = true.
Proof.
  induction plan as [|b plan IH]; intros r L R; [inversion L|].
  destruct (boundary _ _ _ _ _ _ L) as [[E F]|X].
  - apply monotone in R. unfold comparable.
    rewrite orb_true_iff,!andb_true_iff,!Nat.leb_le. lia.
  - destruct (boundary _ _ _ _ _ _ R) as [[E F]|Y].
    + apply monotone in L. unfold comparable.
      rewrite orb_true_iff,!andb_true_iff,!Nat.leb_le. lia.
    + exact (IH _ X Y).
Qed.

Definition consistent i j k l xs ys :=
  Nat.eqb (total (mark i j) (fun _=>0) xs) 0 ||
  Nat.eqb (total (mark k l) (fun _=>0) ys) 0 ||
  comparable i j k l.

Theorem read_order_necessary apart ml mr xs ys plan i j k l :
  (forall a, local_swaps a apart) ->
  verify event_dec apart ml xs (word true plan) = true ->
  verify event_dec apart mr ys (word false plan) = true ->
  consistent i j k l xs ys = true.
Proof.
  rewrite !verify_spec. intros safe L R.
  apply (execute_sound apart) in L. apply (execute_sound apart) in R.
  unfold consistent. rewrite (swap_total _ _ _ _ safe (local_mark i j) L),
    (swap_total _ _ _ _ safe (local_mark k l) R).
  rewrite !orb_true_iff,!Nat.eqb_eq.
  destruct (Nat.eq_dec (total (mark i j) (fun _=>0) (word true plan)) 0); auto.
  destruct (Nat.eq_dec (total (mark k l) (fun _=>0) (word false plan)) 0); auto.
  right. apply (common_chain _ _ _ _ plan (fun _=>0)); lia.
Qed.
End Order.

(* Fix any byte of a proposed schedule. Writes have zero-based indices.
   A read follows the previous covering write and precedes the next.
   For a write itself, its position is exactly the upper boundary.
   These local edges suffice to recover the full prefix count. *)
Theorem adjacent_writes_suffice (pos : nat -> nat) n k here :
  (forall i, S i < n -> pos i < pos (S i)) ->
  k <= n ->
  (0 < k -> pos (k-1) < here) ->
  (k < n -> here <= pos k) ->
  length (filter (fun i => pos i <? here) (seq 0 n)) = k.
Proof.
  intros step K L R.
  assert (ordered : forall j i, j < n -> i <= j -> pos i <= pos j).
  { induction j as [|j IH]; intros i J I.
    - assert (i=0) by lia. subst; auto.
    - destruct (Nat.eq_dec i (S j)) as [->|different]; auto.
      pose proof (IH i ltac:(lia) ltac:(lia)). specialize (step j J). lia. }
  assert (before : forall i, i < n -> (pos i <? here) = (i <? k)).
  { intros i I. destruct (i <? k) eqn:B.
    - apply Nat.ltb_lt in B. apply Nat.ltb_lt.
      specialize (L ltac:(lia)).
      specialize (ordered (k-1) i ltac:(lia) ltac:(lia)). lia.
    - apply Nat.ltb_ge in B. apply Nat.ltb_ge.
      specialize (R ltac:(lia)). specialize (ordered i k I B). lia. }
  assert (all : forall xs, (forall i, In i xs -> i < k) ->
      filter (fun i => pos i <? here) xs = xs).
  { induction xs as [|x xs IH]; intros A; [reflexivity|].
    assert (B : x < k) by (apply A; now left).
    simpl. rewrite before by lia. rewrite (proj2 (Nat.ltb_lt _ _) B).
    f_equal. apply IH. intros i I. apply A. now right. }
  assert (none : forall xs, (forall i, In i xs -> k <= i < n) ->
      filter (fun i => pos i <? here) xs = []).
  { induction xs as [|x xs IH]; intros A; [reflexivity|].
    assert (B : k <= x < n) by (apply A; now left).
    simpl. rewrite before by lia. rewrite (proj2 (Nat.ltb_ge _ _) (proj1 B)).
    apply IH. intros i I. apply A. now right. }
  replace n with (k+(n-k)) by lia. rewrite seq_app,filter_app.
  rewrite all by (intros i I; apply in_seq in I; lia).
  rewrite none by (intros i I; apply in_seq in I; lia).
  now rewrite app_nil_r,length_seq.
Qed.

Print Assumptions monotone.
Print Assumptions common_chain.
Print Assumptions read_order_necessary.
Print Assumptions adjacent_writes_suffice.

(* Project a packet schedule onto one-byte writes. A vertex (a,i)
   denotes write i at byte a. Each two-byte read at a cut (l,h)
   orders the earlier writes of either byte before the later writes of
   its neighbor. This lemma is specific to the line of adjacent bytes.
   It makes no claim about maps, barriers, or simultaneous wide writes. *)
Section ByteChains.
Variable cut : nat -> nat -> nat -> Prop.
Definition precedes (x y : nat * nat) :=
  let '(a,i) := x in let '(b,j) := y in
  (a=b /\ i<j) \/
  (S a=b /\ exists l h, cut a l h /\ i<l /\ h<=j) \/
  (S b=a /\ exists l h, cut b l h /\ i<h /\ l<=j).
Definition nested := forall a i j k l, cut a i j -> cut a k l ->
  (i<=k /\ j<=l) \/ (k<=i /\ l<=j).

(* A walk that turns around at an address can be shortened. *)
Lemma turn x y z : nested -> precedes x y -> precedes y z ->
  precedes x z \/ fst x < fst y < fst z \/ fst z < fst y < fst x.
Proof.
  destruct x as [a i], y as [b j], z as [c k]. cbn [precedes fst].
  intros H [ [P A] | [ [P [l [h [C [A B]]]]] | [P [l [h [C [A B]]]]] ] ]
    [ [Q D] | [ [Q [u [v [G [D E]]]]] | [Q [u [v [G [D E]]]]] ] ].
  - left; left. lia.
  - subst b. left; right; left. split; auto. exists u,v. intuition lia.
  - left; right; right. split; [lia|]. exists u,v. intuition lia.
  - left; right; left. split; [lia|]. exists l,h. intuition lia.
  - right; left. lia.
  - assert (c=a) by lia. subst c. specialize (H a l h u v C G).
    left; left. lia.
  - subst c. left; right; right. split; auto. exists l,h. intuition lia.
  - specialize (H b l h u v C G). left; left. lia.
  - right; right. lia.
Qed.

(* The index counts edges after the first. There is no empty walk. *)
Inductive walk : nat -> nat*nat -> nat*nat -> Prop :=
| direct x y : precedes x y -> walk 0 x y
| extend n x y z : precedes x y -> walk n y z -> walk (S n) x z.
Lemma shorten n y z : nested -> walk n y z -> forall x, precedes x y ->
  walk n x z \/ fst x < fst y < fst z \/ fst z < fst y < fst x.
Proof.
  intros H W. induction W as [y z Y|n y t z Y rest IH]; intros x X.
  - destruct (turn _ _ _ H X Y) as [Z|M]; auto using direct.
  - destruct (turn _ _ _ H X Y) as [T|M].
    + left. exact (extend _ _ _ _ T rest).
    + destruct (IH _ Y) as [W|N].
      * left. exact (extend _ _ _ _ X W).
      * right. lia.
Qed.

Theorem nested_iff_acyclic : nested <-> forall n x, ~ walk n x x.
Proof.
  split.
  - intros H n. induction n as [|n IH]; intros x W.
    + inversion W; subst. destruct x as [a i]. cbn [precedes] in *. firstorder lia.
    + inversion W as [|? ? y ? A B]; subst.
      destruct (shorten _ _ _ H B _ A) as [U|M]; [now apply (IH x)|lia].
  - intros H a i j k l A B.
    destruct (Nat.lt_ge_cases i k), (Nat.lt_ge_cases j l); try lia.
    + destruct (Nat.eq_dec j l); [lia|]. exfalso. apply (H 1 (a,i)).
      eapply extend with (y:=(S a,l)).
      * cbn [precedes]. right; left. split; auto. exists k,l. intuition lia.
      * apply direct. cbn [precedes]. right; right. split; auto. exists i,j. intuition lia.
    + destruct (Nat.eq_dec i k); [lia|]. exfalso. apply (H 1 (a,k)).
      eapply extend with (y:=(S a,j)).
      * cbn [precedes]. right; left. split; auto. exists i,j. intuition lia.
      * apply direct. cbn [precedes]. right; right. split; auto. exists k,l. intuition lia.
Qed.
End ByteChains.

Print Assumptions nested_iff_acyclic.
