From Sailspan.simulation Require Import Behavior.

Section Rules.
Context {I L R E V F : Type} (A : machine I L E V F) (B : machine I R E V F).
Variable rel : L -> R -> Prop.

(* A match may include silent work on both sides of the target emission. *)
Definition matches x y :=
  forall e x', step A x (Some e) x' ->
    exists u y', emits B y e u /\ silent B u y' /\ rel x' y'.

Definition stops x y :=
  forall o, terminal A x o -> finishes B y o.

Scheme All for or.

(* The induction is important. On every silent source branch we must
   eventually consume a target step, observe an event or reach a leaf.
   No relation at intermediate source states and no common bound are needed. *)
Inductive segment (x : L) (y : R) : Prop :=
| expand :
    stops x y ->
    matches x y ->
    (forall x', step A x None x' ->
      segment x' y \/ exists y', positive B y y' /\ rel x' y') ->
    segment x y.

Definition simulation := forall x y, rel x y -> segment x y.

(* Optional construction of segments by well-founded induction. Only steps
   matched by zero target steps have a decreasing-rank obligation. *)
Lemma ranked_simulation {D : Type} (ltD : D -> D -> Prop)
    (wf : well_founded ltD) (rank : L -> R -> D)
    (ends : forall x y, rel x y -> stops x y)
    (events : forall x y, rel x y -> matches x y)
    (internal : forall x y, rel x y -> forall x', step A x None x' ->
       (rel x' y /\ ltD (rank x' y) (rank x y)) \/
       exists y', positive B y y' /\ rel x' y') :
    simulation.
Proof.
  intros x y. remember (rank x y) as d. revert x Heqd.
  induction d as [d IH] using (well_founded_ind wf). intros x Heq Hr. subst d.
  constructor; [now apply ends|now apply events|].
  intros x' Hs. destruct (internal x y Hr x' Hs) as [[Hrel Hlt]|H].
  - left. exact (IH _ Hlt x' eq_refl Hrel).
  - now right.
Qed.

Hypothesis sim : simulation.

(* Keep an unconsumed target suffix in the invariant, so the next
   coinductive call can follow the observation constructor directly. *)
Definition aligned x y := exists u, silent B y u /\ segment x u.

Lemma at_cut x y : rel x y -> aligned x y.
Proof. intro H. exists y. split; [constructor|now apply sim]. Qed.

Lemma lift_silent x t (H : silent A x t) :
  forall y, aligned x y -> aligned t y.
Proof.
  induction H as [s|s u t Hs _ IH]; [auto|].
  intros y (v & Hv & [_ _ branch]). apply IH.
  destruct (branch u Hs) as [H|[w [[z [Hz Hw]] Hr]]].
  - now exists v.
  - exists w. split; [|now apply sim].
    eapply silent_trans; [exact Hv|exact (more Hz Hw)].
Qed.

Lemma lift_finish x y o : aligned x y -> finishes A x o -> finishes B y o.
Proof.
  intros H (u & Hu & Ho).
  destruct (lift_silent x u Hu y H) as (v & Hv & [ends _ _]).
  destruct (ends o Ho) as (w & Hw & Hstop).
  exists w. split; [eapply silent_trans; eauto|exact Hstop].
Qed.

Lemma lift_event x y e t : aligned x y -> emits A x e t ->
  exists u, emits B y e u /\ aligned t u.
Proof.
  intros H (s & Hs & He).
  destruct (lift_silent x s Hs y H) as (v & Hv & [_ events _]).
  destruct (events e t He) as (u & w & Hu & Hw & Hr).
  exists u. split; [eapply silent_emits; eauto|].
  exists w. split; [exact Hw|now apply sim].
Qed.

(* Structural descent through the segment pays for all zero-step matches
   before producing one actual target transition. *)
Lemma segment_progress : forall x y, segment x y -> spins A x ->
  exists u t, step B y None u /\ aligned t u /\ spins A t.
Proof.
  fix IH 3. intros x y [_ _ branch] Hspin.
  inversion Hspin as [s t Hs Ht]; subst.
  destruct (branch t Hs) as [H|[v [[u [Hu Hv]] Hr]]].
  - exact (IH t y H Ht).
  - exists u, t. split; [exact Hu|]. split; [|exact Ht].
    exists v. split; [exact Hv|now apply sim].
Qed.

Theorem lift_spin : forall x y, aligned x y -> spins A x -> spins B y.
Proof.
  cofix IH. intros x y (v & Hv & H) Hspin. destruct Hv as [s|s u t Hs Ht].
  - destruct (segment_progress x s H Hspin) as (u & t & Hu & Ha & Ht).
    exact (spin Hu (IH t u Ha Ht)).
  - apply (spin Hs). apply (IH x u); [now exists t|exact Hspin].
Qed.

Theorem lift_execution : forall x y b, aligned x y ->
  executes A x b -> executes B y b.
Proof.
  cofix IH. intros x y b H G. destruct G as [x o P|x P|x e t b P Q].
  - exact (finish (lift_finish x y o H P)).
  - exact (diverge (lift_spin x y H P)).
  - destruct (lift_event x y e t H P) as (u & Hu & Ha).
    exact (produce Hu (IH t u b Ha Q)).
Qed.

Definition covers (allowed : I -> Prop) :=
  forall i, allowed i -> forall x, entry A i x ->
    exists y, entry B i y /\ rel x y.

Theorem behavior_inclusion allowed :
  covers allowed -> included A B allowed.
Proof.
  intros H i Hi b (x & Hx & G).
  destruct (H i Hi x Hx) as (y & Hy & Hr).
  exists y. split; [exact Hy|]. eapply lift_execution; [apply at_cut; exact Hr|exact G].
Qed.
End Rules.

Theorem behavior_equivalence {I L R E V F}
    (A : machine I L E V F) (B : machine I R E V F)
    forward backward allowed :
  simulation A B forward -> covers A B forward allowed ->
  simulation B A backward -> covers B A backward allowed ->
  equivalent A B allowed.
Proof.
  intros Hf Cf Hb Cb i Hi b. split.
  - exact (behavior_inclusion A B forward Hf allowed Cf i Hi b).
  - exact (behavior_inclusion B A backward Hb allowed Cb i Hi b).
Qed.

Print Assumptions ranked_simulation.
Print Assumptions lift_spin.
Print Assumptions lift_execution.
Print Assumptions behavior_inclusion.
Print Assumptions behavior_equivalence.
