From Sailspan.Quantifiers Require Import Paths Renaming.

(* Different branches, even on one side, may quantify over unrelated types. *)
Record family (X E R : Type) := Family {
  index : Type;
  branch : index -> path X E R
}.
Arguments Family {X E R} _ _.
Arguments index {X E R}.
Arguments branch {X E R}.

Section Comparison.
Context {X E R : Type}.

Definition behaves (s : family X E R) x w :=
  exists i u, run (branch s i) x u = Some w.

Definition matches (s : family X E R) x w :=
  exists i, joint (branch s i) x w.

Lemma matches_exact s x w : matches s x w <-> behaves s x w.
Proof.
  unfold matches, behaves. split; intros (i & H); exists i;
    now apply joint_exact.
Qed.

Definition covers (s : family X E R) x := exists i, enabled (branch s i) x.

Lemma covers_exact s x : covers s x <-> exists w, behaves s x w.
Proof.
  unfold covers. split.
  - intros (i & H). apply guard_coverage in H. destruct H as (w & H).
    exists w. apply matches_exact. now exists i.
  - intros (w & H). apply matches_exact in H. destruct H as (i & H).
    exists i. apply guard_coverage. now exists w.
Qed.

Variable C : X -> Prop.

(* The source choice supplies both the guard and the pinned word. The
   negation encloses the entire disjunction over opposite branches. *)
Definition residual (s t : family X E R) x w :=
  C x /\ exists i u, run (branch s i) x u = Some w /\ ~ matches t x w.

Theorem residual_exact s t x w :
  residual s t x w <-> C x /\ behaves s x w /\ ~ behaves t x w.
Proof.
  rewrite <- (matches_exact t x w). split.
  - intros (Hx & i & u & H & Hout). split; [assumption|].
    split; [now exists i, u|assumption].
  - intros (Hx & (i & u & H) & Hout). split; [assumption|]. now exists i, u.
Qed.

(* Positive quantified inclusion is constructive, even for infinite domains.
   The target branch and its private tuple can depend on the source tuple. *)
Definition includes (s t : family X E R) :=
  forall x, C x -> forall i u,
    let p := branch s i in
    let l := execute x u (bindings p) in
    eval x u l (guard p) = true ->
    exists j, joint (branch t j) x (emit p x u l).

Theorem includes_exact s t :
  includes s t <-> forall x, C x -> forall w, behaves s x w -> behaves t x w.
Proof.
  split.
  - intros H x Hx w (i & u & Hr). unfold run in Hr.
    specialize (H x Hx i u). cbv zeta in H.
    destruct (eval x u (execute x u (bindings (branch s i))) (guard (branch s i)))
      eqn:Hg; [|discriminate].
    injection Hr as <-. apply matches_exact. exact (H eq_refl).
  - intros H x Hx i u p l Hg. apply matches_exact, H; [assumption|].
    exists i, u. unfold run. unfold l, p in *. now rewrite Hg.
Qed.

Definition same (s t : family X E R) :=
  forall x, C x -> forall w, behaves s x w <-> behaves t x w.

Theorem mutual_inclusion s t : includes s t /\ includes t s <-> same s t.
Proof.
  rewrite !includes_exact. split.
  - intros [Hst Hts] x Hx w. split; [apply Hst|apply Hts]; assumption.
  - intro H. split; intros x Hx w Hw; now apply (H x Hx).
Qed.

Definition clear (s t : family X E R) := forall x w, ~ residual s t x w.

Theorem clear_exact s t :
  clear s t <-> forall x, C x -> forall w, behaves s x w -> ~ ~ behaves t x w.
Proof.
  split.
  - intros H x Hx w Hs Ht. apply (H x w), residual_exact. auto.
  - intros H x w Hr. apply residual_exact in Hr.
    destruct Hr as (Hx & Hs & Ht). exact (H x Hx w Hs Ht).
Qed.

(* Absence of a witness gives only double negation in general. A decision
   on target membership suffices to eliminate it. Search.v constructs it. *)
Definition decidable_at (s : family X E R) :=
  forall x, C x -> forall w, behaves s x w \/ ~ behaves s x w.

Theorem clear_inclusion s t (dec : decidable_at t) :
  clear s t <-> includes s t.
Proof.
  rewrite clear_exact, includes_exact. split.
  - intros H x Hx w Hs. destruct (dec x Hx w); [assumption|].
    now exfalso; apply (H x Hx w Hs).
  - intros H x Hx w Hs Hn. exact (Hn (H x Hx w Hs)).
Qed.

Theorem both_residuals s t (ds : decidable_at s) (dt : decidable_at t) :
  clear s t /\ clear t s <-> same s t.
Proof. now rewrite (clear_inclusion s t dt), (clear_inclusion t s ds), mutual_inclusion. Qed.

Definition renamed (s : family X E R)
    (r : forall i, choices (branch s i) -> choices (branch s i)) :=
  Family (index s) (fun i => rename (branch s i) (r i)).

Theorem rename_family s r (onto : forall i u, exists v, r i v = u) x w :
  behaves (renamed s r) x w <-> behaves s x w.
Proof.
  rewrite <- !matches_exact. split; intros (i & H); exists i;
    now apply (joint_rename (branch s i) (r i) (onto i)).
Qed.

Theorem rename_residual s t r q
    (rs : forall i u, exists v, r i v = u)
    (qt : forall j u, exists v, q j v = u) x w :
  residual (renamed s r) (renamed t q) x w <-> residual s t x w.
Proof.
  now rewrite !residual_exact, (rename_family s r rs), (rename_family t q qt).
Qed.
End Comparison.
