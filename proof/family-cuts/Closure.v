(** Build joint families before testing a proposed correspondence. Vertices
    on the two sides have already been injected into a disjoint sum.
    A link is a possible influence, candidate, or shared obligation. *)
From Stdlib Require Import Arith List.
Import ListNotations.

Definition links := list (nat * nat).
Definition respects (e : links) (f : nat -> nat) :=
  forall i j, In (i,j) e -> f i = f j.

Definition join (x y : nat) (f : nat -> nat) (i : nat) :=
  if Nat.eq_dec (f i) (f y) then f x else f i.

Fixpoint component (e : links) : nat -> nat :=
  match e with
  | [] => fun i => i
  | (x,y) :: tl => join x y (component tl)
  end.

Lemma join_links x y f : join x y f x = join x y f y.
Proof. unfold join. repeat destruct Nat.eq_dec; congruence. Qed.

Lemma join_keeps x y f a b : f a = f b -> join x y f a = join x y f b.
Proof. intro H. unfold join. now rewrite H. Qed.

Theorem component_respects e : respects e (component e).
Proof.
  induction e as [|[x y] e IH]; intros i j H.
  - inversion H.
  - simpl in H. simpl. destruct H as [E|H].
    + inversion E. apply join_links.
    + apply join_keeps, IH, H.
Qed.

Lemma join_factors x y (f g : nat -> nat) :
  g x = g y ->
  (forall i j, f i = f j -> g i = g j) ->
  forall i j, join x y f i = join x y f j -> g i = g j.
Proof.
  intros P R i j. unfold join.
  destruct (Nat.eq_dec (f i) (f y)) as [I|I];
    destruct (Nat.eq_dec (f j) (f y)) as [J|J]; intro E.
  - specialize (R i j ltac:(congruence)). exact R.
  - pose proof (R i y I). pose proof (R x j E). congruence.
  - pose proof (R j y J). pose proof (R i x E). congruence.
  - exact (R i j E).
Qed.

Theorem component_finest e g :
  respects e g -> forall i j, component e i = component e j -> g i = g j.
Proof.
  induction e as [|[x y] e IH]; intro H.
  - simpl. intros i j ->. reflexivity.
  - simpl. apply join_factors.
    + apply H. now left.
    + apply IH. intros i j E. apply H. now right.
Qed.

Theorem component_exact e i j :
  component e i = component e j <-> forall g, respects e g -> g i = g j.
Proof.
  split.
  - intros H g R. exact (component_finest e g R i j H).
  - intro H. apply H, component_respects.
Qed.

Theorem adding_edges e d : incl e d ->
  forall i j, component e i = component e j -> component d i = component d j.
Proof.
  intro LE. apply component_finest. intros i j H. apply component_respects, LE, H.
Qed.

(** An upper bound on possible correspondence is enough. Links connecting
    physically overlapping accesses are comparison obligations, not proof
    that a particular candidate succeeds. *)
Section Search.
Variable e : links.
Variables candidate refines : nat -> nat -> Prop.
Hypothesis covers : forall a b, refines a b -> candidate a b.
Hypothesis indexed : forall a b, candidate a b -> In (a,b) e.

Definition within a b := component e a = component e b /\ candidate a b /\ refines a b.

Lemma filter_exact a b : within a b <-> refines a b.
Proof.
  unfold within. split.
  - tauto.
  - intro R. split.
    + apply component_respects, indexed, covers, R.
    + split; auto.
Qed.

Theorem unique_left a :
  (exists! b, within a b) <-> (exists! b, refines a b).
Proof.
  unfold unique. split; intros [b [B U]]; exists b; split.
  - rewrite filter_exact in *. assumption.
  - intros k H. apply U. now rewrite filter_exact.
  - now rewrite filter_exact.
  - intros k H. apply U. now rewrite filter_exact in H.
Qed.

Theorem unique_right b :
  (exists! a, within a b) <-> (exists! a, refines a b).
Proof.
  unfold unique. split; intros [a [A U]]; exists a; split.
  - rewrite filter_exact in *. assumption.
  - intros k H. apply U. now rewrite filter_exact.
  - now rewrite filter_exact.
  - intros k H. apply U. now rewrite filter_exact in H.
Qed.
End Search.
