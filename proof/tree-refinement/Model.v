From Stdlib Require Import List.
Import ListNotations.
Set Implicit Arguments.

(* Each side has its own finite type of logical slots. Repeated contents
   need not identify slots. Enumeration order has no semantic role. *)
Record enumeration (A : Type) := {
  items : list A;
  complete : forall a, In a items;
  distinct : NoDup items;
  decide : forall x y : A, {x = y} + {x <> y}
}.

(* A row is the association of observations with ONE history. The guard
   of a slot is the domain of its partial value in valid rows. *)
Record forest (I C V A H : Type) := {
  kind : A -> C;
  valid : I -> H -> bool;
  cell : I -> H -> A -> option V
}.

Section Observations.
Context {I C V A B H K : Type}.
Variables (L : forest I C V A H) (R : forest I C V B K).

Definition possible {X Y} (F : forest I C V X Y) i x v :=
  exists h, valid F i h = true /\ cell F i h x = v.

Definition refines a b :=
  kind L a = kind R b /\
  forall i v, possible L i a v -> possible R i b v.

Lemma guarded a b :
  refines a b <->
  kind L a = kind R b /\
  (forall i, possible L i a None -> possible R i b None) /\
  (forall i v, possible L i a (Some v) -> possible R i b (Some v)).
Proof.
  split.
  - intros [E M]. auto.
  - intros [E [N S]]. split; [exact E|]. intros i [v|]; auto.
Qed.

Definition row_match (edge : A -> B -> Prop) i h k :=
  forall a b, edge a b -> cell L i h a = cell R i k b.

Definition joint (edge : A -> B -> Prop) :=
  forall i h, valid L i h = true ->
  exists k, valid R i k = true /\ row_match edge i h k.

(* A sufficient certificate for synchronized witnesses. A fiber may
   depend on the input and the whole source history. Only observations
   in the image must agree across the fiber. *)
Theorem common_witness (edge : A -> B -> Prop) (fiber : I -> H -> K -> Prop)
  (inhabited : forall i h, valid L i h = true ->
    exists k, valid R i k = true /\ fiber i h k)
  (local : forall i h a b, valid L i h = true -> edge a b ->
    exists k, valid R i k = true /\ fiber i h k /\ cell L i h a = cell R i k b)
  (stable : forall i h k k' a b, edge a b ->
    valid R i k = true -> valid R i k' = true ->
    fiber i h k -> fiber i h k' -> cell R i k b = cell R i k' b) :
  joint edge.
Proof.
  intros i h Hv. destruct (inhabited i h Hv) as (k & Vk & Fk).
  exists k. split; [exact Vk|]. intros a b E.
  destruct (local i h a b Hv E) as (k' & Vk' & Fk' & M).
  rewrite M. eapply stable; eauto.
Qed.

Corollary deterministic_target (edge : A -> B -> Prop)
  (sound : forall a b, edge a b -> refines a b)
  (total : forall i h, valid L i h = true -> exists k, valid R i k = true)
  (det : forall i k k' b, valid R i k = true -> valid R i k' = true ->
     cell R i k b = cell R i k' b) :
  joint edge.
Proof.
  apply (common_witness edge (fun _ _ _ => True)).
  - intros i h Hv. destruct (total i h Hv) as [k Vk]. now exists k.
  - intros i h a b Hv E.
    destruct (proj2 (sound a b E) i (cell L i h a) (ex_intro _ h (conj Hv eq_refl)))
      as (k & Vk & M). exists k. auto.
  - intros. now apply det.
Qed.
End Observations.

Section Matching.
Context {A B : Type}.
Variable edge : A -> B -> Prop.

Definition pointwise :=
  (forall a, exists! b, edge a b) /\ (forall b, exists! a, edge a b).

Definition bijective (f : A -> B) :=
  (forall x y, f x = f y -> x = y) /\ (forall b, exists a, f a = b).

Definition graph :=
  exists f : A -> B, bijective f /\ forall a b, edge a b <-> f a = b.

Definition perfect (f : A -> B) := bijective f /\ forall a, edge a (f a).
Definition unique_perfect :=
  exists f, perfect f /\ forall g, perfect g -> forall a, f a = g a.

(* Constructive finite choice. No function extensionality, decidability
   of edge, or distinguished element of B is required. *)
Lemma finite_selection (xs : enumeration A) :
  (forall a, exists b, edge a b) -> exists f, forall a, edge a (f a).
Proof.
  intro total.
  assert (pick : forall l : list A, exists f : forall a, In a l -> B,
    forall a p, edge a (f a p)).
  { induction l as [|x l [g Hg]].
    - exists (fun a p => False_rect B p). intros a p. contradiction.
    - destruct (total x) as [y Hy].
      assert (tail : forall a, a <> x -> In a (x :: l) -> In a l).
      { intros a E [Eq|Ha]; congruence. }
      exists (fun a p => match decide xs a x with
                         | left _ => y
                         | right n => g a (tail a n p)
                         end).
      intros a p. destruct (decide xs a x) as [->|n]; auto. }
  destruct (pick (items xs)) as [f Hf].
  exists (fun a => f a (complete xs a)). auto.
Qed.

Theorem pointwise_iff_graph (xs : enumeration A) : pointwise <-> graph.
Proof.
  split.
  - intros [out_inc in_inc].
    assert (total : forall a, exists b, edge a b).
    { intro a. destruct (out_inc a) as (b & E & _). now exists b. }
    destruct (finite_selection xs total) as [f F].
    assert (exact_graph : forall a b, edge a b <-> f a = b).
    { intros a b. split; [|intros <-; auto].
      intro E. destruct (out_inc a) as (c & _ & U).
      rewrite <- (U _ (F a)). auto. }
    exists f. split; [split|exact exact_graph].
    + intros x y Eq. destruct (in_inc (f y)) as (z & _ & U).
      rewrite <- (U y (F y)). symmetry. apply U. now apply exact_graph.
    + intro b. destruct (in_inc b) as (a & E & _).
      exists a. now apply exact_graph.
  - intros (f & [inj surj] & E). split.
    + intro a. exists (f a). split; [apply E; reflexivity|].
      intros b H. now apply E.
    + intro b. destruct (surj b) as [x X]. exists x. split; [now apply E|].
      intros y Y. apply inj. rewrite X. symmetry. now apply E.
Qed.

Theorem graph_unique_perfect : graph -> unique_perfect.
Proof.
  intros (f & bij & E). exists f. split.
  - split; [exact bij|]. intro a. now apply E.
  - intros g [_ G] a. now apply E.
Qed.
End Matching.

(* Observable behavior of a forest is a set of entire rows, keyed by
   the original input. Pull the specification back along the bijection. *)
Section Behavior.
Context {I C V A B H K : Type}.
Variables (L : forest I C V A H) (R : forest I C V B K).

Definition behavior {X Y} (F : forest I C V X Y) (p : A -> X) i (r : A -> C * option V) :=
  exists h, valid F i h = true /\ forall a, r a = (kind F (p a), cell F i h (p a)).

Lemma joint_iff_inclusion (edge : A -> B -> Prop) (f : A -> B)
  (G : forall a b, edge a b <-> f a = b)
  (kinds : forall a b, edge a b -> kind L a = kind R b) :
  joint L R edge <->
    forall i r, behavior L (fun a => a) i r -> behavior R f i r.
Proof.
  split.
  - intros sync i r (h & Hv & row). destruct (sync i h Hv) as (k & Vk & M).
    exists k. split; [exact Vk|]. intro a.
    pose proof (proj2 (G a (f a)) eq_refl) as E.
    now rewrite (row a), (M a _ E), (kinds a _ E).
  - intros incl i h Hv.
    destruct (incl i (fun a => (kind L a, cell L i h a))
      (ex_intro _ h (conj Hv (fun _ => eq_refl)))) as (k & Vk & M).
    exists k. split; [exact Vk|]. intros a b E.
    apply G in E. subst b. exact (f_equal snd (M a)).
Qed.

Theorem refinement_sound (xs : enumeration A) (edge : A -> B -> Prop)
  (matches : pointwise edge)
  (local : forall a b, edge a b -> refines L R a b)
  (sync : joint L R edge) :
  exists f, bijective f /\ (forall a b, edge a b <-> f a = b) /\
    forall i r, behavior L (fun a => a) i r -> behavior R f i r.
Proof.
  destruct (proj1 (pointwise_iff_graph edge xs) matches) as (f & bij & G).
  exists f. split; [assumption|]. split; [assumption|].
  apply (proj1 (joint_iff_inclusion edge f G (fun a b E => proj1 (local a b E)))).
  exact sync.
Qed.
End Behavior.
