From Stdlib Require Import List Arith Lia.
From Sailspan.Lengths Require Import Coverage Extrema.
Import ListNotations.
Set Implicit Arguments.

Definition hits (xs : list interval) (ls : list nat) :=
  forall h, In h xs -> exists n, In n ls /\ inside n h.

Fixpoint apart (xs : list interval) : Prop :=
  match xs with
  | [] => True
  | h::t => (forall g, In g t -> last h < first g) /\ apart t
  end.

Lemma chosen_points xs ls :
  apart xs -> hits xs ls ->
  exists sub, NoDup sub /\ incl sub ls /\ length sub = length xs /\
    forall n, In n sub -> exists h, In h xs /\ inside n h.
Proof.
  induction xs as [|h t IH].
  - intros _ _. exists []. repeat split; try constructor; unfold incl; simpl; tauto.
  - intros [H P] S.
    destruct (S h (or_introl eq_refl)) as (n & I & V).
    assert (hits t ls) as T by (intros g G; apply S; now right).
    destruct (IH P T) as (l & D & L & B & O).
    exists (n::l). split.
    + constructor; [|assumption]. intro J.
      destruct (O n J) as (g & G & W).
      specialize (H g G). unfold inside in *. lia.
    + split; [apply incl_cons; auto|]. split; [simpl;lia|].
      intros m [<-|M].
      * exists h. split; [now left|exact V].
      * destruct (O m M) as (g & G & W). exists g. split; [now right|exact W].
Qed.

Theorem packing_bound xs ls :
  apart xs -> hits xs ls -> length xs <= length ls.
Proof.
  intros P S. destruct (chosen_points P S) as (l & D & L & B & _).
  rewrite <- B. exact (NoDup_incl_length D L).
Qed.

Fixpoint pick (lower : nat) (xs : list interval) :=
  match xs with
  | [] => []
  | h::t => if lower <=? first h then h :: pick (S (last h)) t
            else pick lower t
  end.

Definition well_formed (xs : list interval) :=
  forall h, In h xs -> first h <= last h.

Lemma picked xs b g :
  well_formed xs -> In g (pick b xs) -> In g xs /\ b <= first g.
Proof.
  induction xs as [|h t IH] in b |- *; simpl; [tauto|].
  intro F. assert (T : well_formed t) by (intros j J; apply F; now right).
  destruct (b <=? first h) eqn:E.
  - apply Nat.leb_le in E. intros [<-|H]; [auto|].
    destruct (IH _ T H) as [I L]. split; [now right|].
    specialize (F h (or_introl eq_refl)). lia.
  - intros H. destruct (IH _ T H). split; auto.
Qed.

Lemma pick_apart xs b :
  well_formed xs -> apart (pick b xs).
Proof.
  induction xs as [|h t IH] in b |- *; simpl; [auto|].
  intro F. assert (T : well_formed t) by (intros j J; apply F; now right).
  destruct (b <=? first h); [split; [|auto]|auto].
  intros g G. apply picked in G; [lia|assumption].
Qed.

Fixpoint sorted (xs : list interval) : Prop :=
  match xs with
  | [] => True
  | h::t => (forall g, In g t -> last h <= last g) /\ sorted t
  end.

Lemma endpoints_hit xs b :
  well_formed xs -> sorted xs ->
  forall g, In g xs -> b <= first g ->
  exists n, In n (map last (pick b xs)) /\ inside n g.
Proof.
  induction xs as [|h t IH] in b |- *; [intros _ _ g I; contradiction|].
  intros F [L S] g I G. simpl.
  assert (T : well_formed t) by (intros j J; apply F; now right).
  destruct (b <=? first h) eqn:E.
  - simpl. destruct I as [<-|I].
    + exists (last h). split; [now left|]. unfold inside.
      specialize (F h (or_introl eq_refl)); lia.
    + destruct (Nat.le_gt_cases (first g) (last h)) as [Y|Y].
      * exists (last h). split; [now left|]. unfold inside.
        specialize (L g I). lia.
      * destruct (IH _ T S g I Y) as (n & N & C).
        exists n. auto.
  - apply Nat.leb_gt in E. destruct I as [<-|I]; [lia|]. eapply IH; eauto.
Qed.

Theorem pick_maximum xs sub :
  well_formed xs -> sorted xs -> incl sub xs -> apart sub ->
  length sub <= length (pick 0 xs).
Proof.
  intros F S I P. rewrite <- (length_map last (pick 0 xs)).
  apply packing_bound; [assumption|]. intros g G.
  apply endpoints_hit; auto. lia.
Qed.

(* Each interval need only be justified for a single source example.
   The example need not be distinct, nor need its support be convex. *)
Definition supported {X K} (len : X -> nat) (keep : X -> X -> Prop) (T : classes X K) x k n :=
  exists y, len y = n /\ keep x y /\ T y k.

Definition required {X K} (len : X -> nat) keep (S T : classes X K) h :=
  exists x k, S x k /\ exact_hull (supported len keep T x k) h.

Theorem cover_hits {X K} len keep (S T : classes X K) xs ls :
  (forall h, In h xs -> required len keep S T h) ->
  covers len keep ls S T -> hits xs ls.
Proof.
  intros J C h I. destruct (J h I) as (x & k & A & _ & _ & B).
  destruct (C x k A) as (y & Y & L & R).
  exists (len y). split; auto. apply B. exists y. auto.
Qed.

Theorem minimum_lengths {X K} len keep (S T : classes X K) xs candidates :
  (forall h, In h xs -> required len keep S T h) ->
  well_formed xs -> length (pick 0 xs) = length candidates ->
  covers len keep candidates S T ->
  covers len keep candidates S T /\
  forall ls, covers len keep ls S T -> length candidates <= length ls.
Proof.
  intros J F B C. split; [exact C|].
  intros ls A. rewrite <- B. apply packing_bound; [now apply pick_apart|].
  eapply cover_hits; [|exact A]. intros h H. apply J. now apply picked in H.
Qed.
