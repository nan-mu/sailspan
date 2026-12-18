From Sailspan.Quantifiers Require Import Paths Residual.

(* Only guard reachability matters for an unresolved prefix. An unchecked
   obligation can use an always-enabled unit branch. *)
Record exploration (X E R : Type) := Explore {
  finished : family X E R;
  pending : family X unit unit
}.
Arguments Explore {X E R} _ _.
Arguments finished {X E R}.
Arguments pending {X E R}.

Section Boundary.
Context {X E R : Type}.

Definition settled (s : exploration X E R) x :=
  covers (finished s) x /\ ~ covers (pending s) x.

(* An open prefix can stand for an arbitrary continuation, including
   divergence (None). A supported fault is a terminal of a complete word. *)
Definition meaning (s : exploration X E R)
    (rest : X -> option (word E R) -> Prop) x z :=
  (exists w, z = Some w /\ behaves (finished s) x w) \/
  (covers (pending s) x /\ rest x z).

Theorem settled_exact s x :
  settled s x <->
  forall rest, (exists w, meaning s rest x (Some w)) /\ ~ meaning s rest x None.
Proof.
  unfold settled. rewrite covers_exact. split.
  - intros [(w & H) Hnone] rest. split.
    + exists w. left. now exists w.
    + intros [(v & He & _)|[Hp _]]; [discriminate|contradiction].
  - intro H. split.
    + destruct (proj1 (H (fun _ _ => False))) as (w & [(v & _ & Hv)|[_ Hf]]).
      * now exists v.
      * contradiction.
    + intro Hp. apply (proj2 (H (fun _ _ => True))). right. auto.
Qed.

Lemma settled_meaning s x (ok : settled s x) rest z :
  meaning s rest x z <-> exists w, z = Some w /\ behaves (finished s) x w.
Proof. unfold meaning. destruct ok as [_ H]. tauto. Qed.

Variable C : X -> Prop.

Definition ready (s t : exploration X E R) :=
  (exists x, C x) /\ forall x, C x -> settled s x /\ settled t x.

Definition agree (s t : exploration X E R) a b :=
  forall x, C x -> forall z, meaning s a x z <-> meaning t b x z.

Theorem comparison_exact s t (ok : ready s t) a b :
  same C (finished s) (finished t) <-> agree s t a b.
Proof.
  destruct ok as [_ H]. split.
  - intros He x Hx z. destruct (H x Hx) as [Hs Ht].
    rewrite (settled_meaning s x Hs), (settled_meaning t x Ht).
    split; intros (w & -> & Hw); exists w; split; [reflexivity| |reflexivity|];
      now apply (He x Hx).
  - intros He x Hx w. specialize (He x Hx (Some w)).
    destruct (H x Hx) as [Hs Ht].
    rewrite (settled_meaning s x Hs), (settled_meaning t x Ht) in He.
    split; intro Hw.
    + destruct (proj1 He (ex_intro _ w (conj eq_refl Hw))) as (v & Heq & Hv).
      now injection Heq as ->.
    + destruct (proj2 He (ex_intro _ w (conj eq_refl Hw))) as (v & Heq & Hv).
      now injection Heq as ->.
Qed.

(* A difference must exclude every opposite continuation at the very
   same input. Coverage also supplies an actual opposing sample. *)
Theorem residual_meaning s t x w (ok : settled s x /\ settled t x) a b :
  residual C (finished s) (finished t) x w <->
  C x /\ meaning s a x (Some w) /\ ~ meaning t b x (Some w) /\
  (exists v, meaning t b x (Some v)).
Proof.
  destruct ok as [Hs Ht].
  assert (present : forall m rest, settled m x ->
    (meaning m rest x (Some w) <-> behaves (finished m) x w)).
  { intros m rest H. rewrite (settled_meaning m x H). split.
    - intros (v & He & Hv). now injection He as ->.
    - intro Hw. now exists w. }
  rewrite residual_exact, (present s a Hs), (present t b Ht).
  pose proof (proj1 (proj1 (settled_exact t x) Ht b)) as sample. tauto.
Qed.

Theorem empty_contract (empty : forall x, ~ C x) s t :
  same C (finished s) (finished t) /\ ~ ready s t.
Proof.
  split.
  - intros x Hx. contradiction (empty x Hx).
  - intros [(x & Hx) _]. exact (empty x Hx).
Qed.
End Boundary.
