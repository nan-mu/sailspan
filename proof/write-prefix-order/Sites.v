(** Static write sites on a fixed contract. A directory records the
    occurrences of each static site in its own chronological order.
    Its specification might be obtained by projecting a much longer
    execution. No new site is manufactured for a loop iteration. *)
From Stdlib Require Import List Sorting.Permutation.
From Sailspan.WritePrefix Require Import Order.
Import ListNotations.
Set Implicit Arguments.

Record directory (K V S E : Type) := Directory {
  timeline : history K E;
  payload : E -> V;
  visits : S -> list E
}.
Arguments Directory {K V S E} _ _ _.

Definition owns_sites {K V S E} (d : directory K V S E) :=
  valid (timeline d) /\
  (forall s e, In e (visits d s) -> In e (events (timeline d))) /\
  (forall e, In e (events (timeline d)) -> exists s, In e (visits d s)) /\
  (forall a b e, In e (visits d a) -> In e (visits d b) -> a = b).

Section Word.
  Context {K V S E : Type}.
  Variable test : K -> K -> bool.
  Hypothesis reflects : forall x y, test x y = true <-> x = y.
  Variable d : directory K V S E.
  Definition stamp e := (coordinate test (timeline d) e, payload d e).
  Definition word s := map stamp (visits d s).

  Theorem distinguishes a b :
    owns_sites d -> word a <> [] -> word a = word b -> a = b.
  Proof.
    intros [Vh [A [_ Own]]] Live Eq. unfold word in Live, Eq.
    destruct (visits d a) as [|x tail] eqn:X; [contradiction|].
    destruct (visits d b) as [|y rest] eqn:Y; [discriminate|].
    assert (U : In x (visits d a)) by (rewrite X; now left).
    assert (W : In y (visits d b)) by (rewrite Y; now left).
    assert (Sxy : stamp x = stamp y) by (simpl in Eq; congruence).
    assert (H : x = y).
    { apply (unique_event reflects Vh (A _ _ U) (A _ _ W)).
      exact (f_equal fst Sxy). }
    subst y. eapply Own; eauto.
  Qed.
End Word.

Definition live {X K V S E} (legal : X -> Prop) (D : X -> directory K V S E) :=
  forall s, exists x e, legal x /\ In e (visits (D x) s).

Section Pair.
  Context {K V S T E F : Type}.
  Variable test : K -> K -> bool.
  Hypothesis reflects : forall x y, test x y = true <-> x = y.
  Variables (d : directory K V S E) (r : directory K V T F).
  Variable m : S -> T.

  (** A semantic correspondence, stated without predecessor counts.
      The occurrence map may vary by execution. The chosen static map
      must apply to the entire word of each site. *)
  Definition aligned :=
    exists f : E -> F,
      Permutation (map f (events (timeline d))) (events (timeline r)) /\
      (forall e, In e (events (timeline d)) ->
        key (timeline d) e = key (timeline r) (f e)) /\
      respects (timeline d) (timeline r) f /\
      (forall e, In e (events (timeline d)) ->
        payload d e = payload r (f e)) /\
      (forall s, map f (visits d s) = visits r (m s)).

  Theorem preserved s :
    owns_sites d -> aligned -> word test d s = word test r (m s).
  Proof.
    intros [_ [InLog _]] [f [H [Keys [R [Values Sites]]]]].
    unfold word. rewrite <- Sites, map_map.
    apply map_ext_in. intros e He. unfold stamp.
    specialize (InLog s e He).
    rewrite (Values e InLog). f_equal.
    exact (@necessary K E F test reflects (timeline d) (timeline r) f
              H Keys R e InLog).
  Qed.

  Lemma reflected_site t y :
    owns_sites d -> owns_sites r -> aligned -> In y (visits r t) -> exists s, m s = t.
  Proof.
    intros [_ [_ [All _]]] [_ [Inc [_ Own]]]
           [f [P [_ [_ [_ Sites]]]]] Hy.
    pose proof (Permutation_in y (Permutation_sym P) (Inc t y Hy)) as H.
    apply in_map_iff in H. destruct H as [x [<- X]].
    destruct (All x X) as [s Sx]. exists s.
    apply (Own (m s) t (f x)); [rewrite <- Sites; now apply in_map|assumption].
  Qed.
End Pair.

Section Contract.
  Context {X K V S T E F : Type}.
  Variable test : K -> K -> bool.
  Hypothesis reflects : forall x y, test x y = true <-> x = y.
  Variable legal : X -> Prop.
  Variables (D : X -> directory K V S E) (R : X -> directory K V T F).

  Definition edge s t := forall x, legal x ->
      word test (D x) s = word test (R x) t.

  Hypothesis left_exact : forall x, legal x -> owns_sites (D x).
  Hypothesis right_exact : forall x, legal x -> owns_sites (R x).
  Hypothesis left_live : live legal D.
  Hypothesis right_live : live legal R.

  (** A concrete nonempty sample can only exclude candidates. *)
  Theorem sample_forces x s t u :
    legal x -> word test (D x) s <> [] ->
    word test (D x) s = word test (R x) t -> edge s u -> t = u.
  Proof.
    intros L N H C.
    apply (@distinguishes K V T F test reflects (R x) t u (@right_exact x L)).
    - now rewrite <- H.
    - now rewrite <- H, (@C x L).
  Qed.

  Theorem at_most_one_target s t u : edge s t -> edge s u -> t = u.
  Proof.
    intros A B. destruct (left_live s) as [x [e [L Vx]]].
    apply (@sample_forces x s t u L); [|apply A|apply B]; auto.
    intro M. apply (in_map (stamp test (D x))) in Vx.
    change (In (stamp test (D x) e) (word test (D x) s)) in Vx.
    rewrite M in Vx. inversion Vx.
  Qed.

  Theorem at_most_one_source s t u : edge s u -> edge t u -> s = t.
  Proof.
    intros A B. destruct (right_live u) as [x [e [L Vx]]].
    apply (@distinguishes K V S E test reflects (D x) s t (@left_exact x L)).
    - rewrite (@A x L). intro M. apply (in_map (stamp test (R x))) in Vx.
      change (In (stamp test (R x) e) (word test (R x) u)) in Vx.
      rewrite M in Vx. inversion Vx.
    - now rewrite (@A x L), (@B x L).
  Qed.

  Variable m : S -> T.
  Hypothesis joint : forall x, legal x -> aligned (D x) (R x) m.

  Theorem forced s t : edge s t <-> m s = t.
  Proof.
    assert (H : edge s (m s)).
    { intros x Xx. exact (@preserved K V S T E F test reflects
                              (D x) (R x) m s (@left_exact x Xx) (@joint x Xx)). }
    split; [exact (at_most_one_target H)|intro E1; now rewrite <- E1].
  Qed.

  Theorem both_unique :
    (forall s, exists! t, edge s t) /\ (forall t, exists! s, edge s t).
  Proof.
    split.
    - intro s. exists (m s). split.
      + now apply forced.
      + intros u M. now apply forced.
    - intro t. destruct (right_live t) as [x [y [L T0]]].
      destruct (@reflected_site K V S T E F (D x) (R x) m t y
          (@left_exact x L) (@right_exact x L) (@joint x L) T0) as [s H].
      apply forced in H. exists s. split; [exact H|].
      intros u M. exact (at_most_one_source H M).
  Qed.
End Contract.
