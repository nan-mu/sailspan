From Stdlib Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
From Sailspan.WritePrefix Require Import Order Sites Guarded.
Import ListNotations.

(** First and last writes put equal values into offset zero. The middle
    write goes to offset one and moves before both of them. *)
Inductive label := A | B | C.
Definition loc e := match e with B => 1 | _ => 0 end.
Definition byte e := match e with B => 9 | _ => 0 end.
Definition clock1 e := match e with A => 0 | B => 1 | C => 2 end.
Definition clock2 e := match e with A => 1 | B => 0 | C => 2 end.
Definition three (clock : label -> nat) :=
  Directory (History [C;A;B] loc clock) byte (fun e => [e]).
Definition left (_ : unit) := three clock1.
Definition right (_ : unit) := three clock2.

Lemma complete_three clock :
  (forall x y, loc x = loc y -> clock x = clock y -> x = y) ->
  owns_sites (three clock).
Proof.
  intro H. unfold owns_sites, three, valid. simpl.
  split.
  - split.
    + repeat constructor; simpl; intuition discriminate.
    + intros x y _ _. apply H.
  - split.
    + intros s e [<-|[]]. destruct s; auto.
    + split.
      * intros e _. exists e. now left.
      * intros s t e [<-|[]] [E|[]]. now symmetry.
Qed.

Lemma all_legal_live clock :
  live (fun _ => True) (fun _ : unit => three clock).
Proof. intro s. exists tt, s. simpl. tauto. Qed.

Lemma moving_independent :
  aligned (left tt) (right tt) (fun s => s).
Proof.
  exists (fun s => s). repeat split; try apply Permutation_refl; try reflexivity;
    destruct x, y; simpl in *; intuition lia.
Qed.

Example counts_force_both_ends :
  (forall s, exists! t, edge Nat.eqb (fun _ => True) left right s t) /\
  (forall t, exists! s, edge Nat.eqb (fun _ => True) left right s t).
Proof.
  apply (@both_unique unit nat nat label label label label Nat.eqb
          Nat.eqb_eq (fun _ => True) left right) with (m := fun s => s); try apply all_legal_live.
  - intros [] _. apply complete_three. intros [] []; simpl; congruence.
  - intros [] _. apply complete_three. intros [] []; simpl; congruence.
  - intros [] _. exact moving_independent.
Qed.

Example without_the_prefix :
  (loc A, byte A) = (loc C, byte C) /\
  word Nat.eqb (left tt) A <> word Nat.eqb (right tt) C.
Proof. split; [reflexivity|discriminate]. Qed.

Example raw_positions_cannot_be_compared :
  clock1 A <> clock2 A /\ clock1 B <> clock2 B /\
  (forall s, word Nat.eqb (left tt) s = word Nat.eqb (right tt) s).
Proof. split; [discriminate|]. split; [discriminate|]. intros []; reflexivity. Qed.

Definition inputs (_ : bool) := three clock1.
Definition changed (b : bool) :=
  if b then three clock2
  else Directory (timeline (three clock2)) (fun _ => 8) (fun e => [e]).

Example one_sample_is_not_a_proof :
  word Nat.eqb (inputs true) A = word Nat.eqb (changed true) A /\
  ~ edge Nat.eqb (fun _ => True) inputs changed A A.
Proof. split; [reflexivity|]. intro H. specialize (H false I). discriminate. Qed.

Definition dead (_ : unit) := Directory
  (History [] (fun _ : label => 0) clock1) byte (fun _ : label => []).
Example need_live_sites :
  owns_sites (dead tt) /\ ~live (fun _ => True) dead /\
  (forall s t, edge Nat.eqb (fun _ => True) dead dead s t) /\ A <> B.
Proof.
  split.
  - unfold owns_sites, valid, dead. simpl. intuition; constructor.
  - split.
    + intro H. destruct (H A) as [x [e [_ []]]].
    + split; [intros s t [] _; reflexivity|discriminate].
Qed.

(** Each side writes two bytes, once at offset 0 and once at offset 1.
    The keys are different but the byte at offset 1 is shared. *)
Definition first_key (b : bool) := if b then 0 else 1.
Definition two (rev : bool) :=
  History [true;false] first_key
    (if rev then fun b => first_key (negb b) else first_key).
Definition affected_byte (rev : bool) :=
  if moment (two rev) true <? moment (two rev) false then 5 else 7.

Example partial_overlap :
  (forall b, coordinate Nat.eqb (two true) b = coordinate Nat.eqb (two false) b) /\
  affected_byte true <> affected_byte false.
Proof. split; [intros []; reflexivity|discriminate]. Qed.

Example several_alternatives :
  tally Nat.eqb 0 [[(false,0);(true,1)];[(true,0);(false,1)]] = 1 /\
  tally Nat.eqb 0 [[(true,0)];[(true,0)]] = 2 /\
  tally Nat.eqb 0 [[(true,0);(true,0)]] = 1.
Proof. repeat split; reflexivity. Qed.

Example wrap_would_alias :
  (tally Nat.eqb 0 [[(true,0)];[(true,0)]] mod 2) =
    tally Nat.eqb 0 [] /\
  tally Nat.eqb 0 [[(true,0)];[(true,0)]] <> tally Nat.eqb 0 [].
Proof. split; [reflexivity|discriminate]. Qed.
