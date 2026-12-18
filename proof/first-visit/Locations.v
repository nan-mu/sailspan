(** A proposal obtained from one possible occurrence needs a second,
    universal check. The first value of a nonempty word can be used,
    even when later observations have different coordinates. *)
From Stdlib Require Import List Bool PArith.
From TreeRefinement Require Import Model.
Import ListNotations.
Set Implicit Arguments.

Section Locations.
Context {I V A H : Type}.
Variable F : forest I positive V A H.
Variable key : positive -> V -> positive.

Definition observed a i h k :=
  valid F i h = true /\ exists v,
    cell F i h a = Some v /\ key (kind F a) v = k.

Definition fixed a k :=
  (exists i h, observed a i h k) /\
  forall i h k', observed a i h k' -> k' = k.

Definition certified (labels : A -> option positive) :=
  forall a k, labels a = Some k -> fixed a k.

Lemma fixed_unique a k l : fixed a k -> fixed a l -> k = l.
Proof. intros [[i [h O]] _] [_ H0]. now apply (H0 i h). Qed.

(** First-visit alternatives saved by the producer. Their logical
    coordinates are read at the visit, before any subsequent branch. *)
Context {P : Type}.
Variable cases : A -> list P.
Variable enabled : P -> I -> H -> bool.
Variable field : P -> I -> H -> positive.

Definition allowed a i h k := exists p,
  In p (cases a) /\ enabled p i h = true /\ field p i h = k.

Hypothesis exact_cut : forall a i h k, allowed a i h k <-> observed a i h k.

Definition varies a k :=
  exists p i h, In p (cases a) /\ enabled p i h = true /\ field p i h <> k.

Theorem two_queries a k :
  ((exists i h, allowed a i h k) /\ ~varies a k) <-> fixed a k.
Proof.
  split.
  - intros [[i [h W]] U]. split.
    + exists i, h. now apply exact_cut.
    + intros j g l O. apply exact_cut in O as [p [D [E <-]]].
      destruct (Pos.eq_dec (field p j g) k); auto.
      exfalso. apply U. exists p, j, g. auto.
  - intros [[i [h W]] U]. split.
    + exists i, h. now apply exact_cut.
    + intros [p [j [g [D [E N]]]]]. apply N, (U j g).
      apply exact_cut. now exists p.
Qed.

(** A missing solver response has its own outcome. [Absent] and
    confirmed variation keep all peers. A [Constant] supports actual pruning. *)
Inductive Proposal :=
| Absent
| Model (sample : positive)
| Unanswered.

Inductive Tag :=
| Unrestricted
| Constant (coordinate : positive)
| Undecided.

Variable propose : A -> Proposal.
Variable different : A -> positive -> option bool.
Definition tag a :=
  match propose a with
  | Absent => Unrestricted
  | Unanswered => Undecided
  | Model k =>
      match different a k with
      | None => Undecided
      | Some true => Unrestricted
      | Some false => Constant k
      end
  end.
Definition coordinate a := match tag a with Constant k => Some k | _ => None end.

Hypothesis sample_sound : forall a k,
  propose a = Model k -> exists i h, allowed a i h k.
Hypothesis negative_sound : forall a k, different a k = Some false -> ~ varies a k.

Theorem coordinate_sound : certified coordinate.
Proof.
  unfold certified, coordinate, tag. intros a k E.
  destruct (propose a) as [|l|] eqn:P0; try discriminate.
  destruct (different a l) as [[|]|] eqn:D; try discriminate.
  inversion E; subst. apply two_queries. split; eauto.
Qed.

Hypothesis no_false_absence : forall a, propose a = Absent ->
  forall i h k, ~allowed a i h k.
Hypothesis positive_sound : forall a k, different a k = Some true -> varies a k.

Theorem coordinate_complete a k :
  tag a <> Undecided -> fixed a k -> coordinate a = Some k.
Proof.
  unfold coordinate, tag.
  destruct (propose a) as [|l|] eqn:B.
  - intros _ [[i [h W]] _]. apply exact_cut in W. exfalso. eapply no_false_absence; eauto.
  - destruct (different a l) as [[|]|] eqn:D; [| |contradiction].
    + intros _ [_ U]. destruct (@sample_sound a l B) as [i [h W]].
      assert (l = k) by (apply (U i h), exact_cut; exact W). subst l.
      destruct (@positive_sound a k D) as [p [j [g [I0 [E N]]]]].
      exfalso. apply N, (U j g), exact_cut. now exists p.
    + intros _ [_ U]. destruct (@sample_sound a l B) as [i [h W]].
      f_equal. apply (U i h), exact_cut. exact W.
  - contradiction.
Qed.
End Locations.
