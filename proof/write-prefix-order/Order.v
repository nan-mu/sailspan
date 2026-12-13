(** A finite history restricted to successful writes on one logical
    object. The listing has no temporal significance. A moment belongs
    to one execution only. A key includes the logical byte interval. *)
From Stdlib Require Import List Bool Arith.PeanoNat Lia Sorting.Permutation.
Import ListNotations.
Set Implicit Arguments.

Record history (K E : Type) := History {
  events : list E;
  key : E -> K;
  moment : E -> nat
}.
Arguments History {K E} _ _ _.

Definition valid {K E} (h : history K E) :=
  NoDup (events h) /\
  forall x y, In x (events h) -> In y (events h) ->
              key h x = key h y -> moment h x = moment h y -> x = y.

Section One.
  Context {K E : Type}.
  Variable test : K -> K -> bool.
  Hypothesis reflects : forall x y, test x y = true <-> x = y.
  Variable h : history K E.

  Definition earlier x y :=
    test (key h y) (key h x) && (moment h y <? moment h x).

  Definition prefix x := filter (earlier x) (events h).
  Definition count x := length (prefix x).
  Definition coordinate x := (key h x, count x).

  Lemma member y x :
    In y (prefix x) <->
    In y (events h) /\ key h y = key h x /\ moment h y < moment h x.
  Proof.
    unfold prefix, earlier.
    now rewrite filter_In, andb_true_iff, reflects, Nat.ltb_lt.
  Qed.

  Lemma grows x y :
    valid h -> In x (events h) -> key h x = key h y ->
    moment h x < moment h y -> count x < count y.
  Proof.
    intros [H _] X Kxy L.
    assert (D : NoDup (x :: prefix x)).
    { constructor.
      - rewrite member. lia.
      - apply NoDup_filter. exact H. }
    assert (I : incl (x :: prefix x) (prefix y)).
    { intros z Hz. rewrite member. destruct Hz as [<-|Hz].
      - auto.
      - rewrite member in Hz. destruct Hz as [Z [E1 M]].
        split; [assumption|]. split; [congruence|lia]. }
    exact (NoDup_incl_length D I).
  Qed.

  Theorem order_by_count x y :
    valid h -> In x (events h) -> In y (events h) -> key h x = key h y ->
    (moment h x < moment h y <-> count x < count y).
  Proof.
    intros V X Y H. split; [now apply grows|].
    intro L. destruct (Nat.lt_trichotomy (moment h x) (moment h y)) as [|[T|T]].
    - assumption.
    - pose proof (proj2 V x y X Y H T). subst y. lia.
    - pose proof (grows y x V Y (eq_sym H) T). lia.
  Qed.

  Theorem unique_event x y :
    valid h -> In x (events h) -> In y (events h) ->
    coordinate x = coordinate y -> x = y.
  Proof.
    intros V X Y A. unfold coordinate in A. injection A as H L.
    apply (proj2 V x y X Y H). destruct (Nat.lt_trichotomy (moment h x) (moment h y)) as [T|[|T]].
    - pose proof (grows x y V X H T). lia.
    - assumption.
    - pose proof (grows y x V Y (eq_sym H) T). lia.
  Qed.
End One.

Lemma filtered_permutation {A} (p : A -> bool) l r :
  Permutation l r -> Permutation (filter p l) (filter p r).
Proof.
  intro P. induction P; simpl.
  - constructor.
  - destruct (p x); [constructor|]; auto.
  - destruct (p x), (p y); try apply Permutation_refl. apply perm_swap.
  - eapply Permutation_trans; eauto.
Qed.

Section Two.
  Context {K E F : Type}.
  Variable test : K -> K -> bool.
  Hypothesis reflects : forall x y, test x y = true <-> x = y.
  Variables (h : history K E) (g : history K F) (f : E -> F).

  (** The map is a bijection between the listed occurrences whenever
      the listings are duplicate-free. *)
  Hypothesis covers : Permutation (map f (events h)) (events g).
  Hypothesis names : forall x, In x (events h) -> key h x = key g (f x).
  Definition respects :=
    forall x y, In x (events h) -> In y (events h) -> key h x = key h y ->
      (moment h x < moment h y <-> moment g (f x) < moment g (f y)).

  Lemma mapped x : In x (events h) -> In (f x) (events g).
  Proof. intro H. eapply Permutation_in; [exact covers|]. now apply in_map. Qed.

  Lemma earlier_agrees x y :
    respects -> In x (events h) -> In y (events h) ->
    earlier test h x y = earlier test g (f x) (f y).
  Proof.
    intros R X Y. unfold earlier. rewrite <- (names x X), <- (names y Y).
    destruct (test (key h y) (key h x)) eqn:M; [|reflexivity].
    apply reflects in M. pose proof (R y x Y X M) as O.
    simpl. apply Bool.eq_true_iff_eq. now rewrite !Nat.ltb_lt.
  Qed.

  Theorem maps_prefix x :
    respects -> In x (events h) ->
    Permutation (map f (prefix test h x)) (prefix test g (f x)).
  Proof.
    intros R X. unfold prefix.
    transitivity (filter (earlier test g (f x)) (map f (events h))).
    - enough (H : forall l, incl l (events h) ->
           map f (filter (earlier test h x) l) =
           filter (earlier test g (f x)) (map f l)).
      { rewrite H; [apply Permutation_refl|apply incl_refl]. }
      induction l as [|y l IH]; intro I; simpl; [reflexivity|].
      rewrite <- (earlier_agrees x y R X (I y (or_introl eq_refl))).
      specialize (IH (fun z Hz => I z (or_intror Hz))).
      destruct (earlier test h x y); simpl; now rewrite IH.
    - now apply filtered_permutation.
  Qed.

  Theorem necessary :
    respects -> forall x, In x (events h) ->
    coordinate test h x = coordinate test g (f x).
  Proof.
    intros R x H. unfold coordinate, count. rewrite (names x H).
    pose proof (Permutation_length (maps_prefix x R H)) as T.
    rewrite length_map in T. now rewrite T.
  Qed.

  Theorem order_iff :
    valid h -> valid g ->
    (respects <-> forall x, In x (events h) ->
          coordinate test h x = coordinate test g (f x)).
  Proof.
    intros V W. split; [exact necessary|].
    intros C x y X Y M.
    pose proof (f_equal snd (C x X)) as P.
    pose proof (f_equal snd (C y Y)) as Q.
    change (count test h x = count test g (f x)) in P.
    change (count test h y = count test g (f y)) in Q.
    rewrite (order_by_count test reflects x y V X Y M), P, Q.
    symmetry. apply (order_by_count test reflects (f x) (f y) W (mapped x X) (mapped y Y)).
    rewrite <- (names x X), <- (names y Y). exact M.
  Qed.
End Two.
