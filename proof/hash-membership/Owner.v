(** An alternative decision procedure for the legal domain. An owner is
    an existential witness only. It must not become an observation. *)
From Stdlib Require Import ZArith List Bool.
From Sailspan.membership Require Import Bits Table.
Import ListNotations.
Open Scope Z_scope.

Definition owns t (f : Z -> Z) :=
  forall c, In c t -> live c = true -> f (key c) = position c.
Definition finite_owner (f : Z -> Z) := forall k, slot (f k).
Definition lookup_owner t k :=
  match member t k with Some c => position c | None => 0 end.

Lemma owner_range t : layout t -> finite_owner (lookup_owner t).
Proof.
  intros [H _] k. unfold lookup_owner. destruct (member t k) as [c|] eqn:E.
  - apply member_some in E as [I _].
    exact (proj1 (proj1 (Forall_forall _ _) H c I)).
  - split; easy.
Qed.

Lemma legal_has_owner t : legal t -> owns t (lookup_owner t).
Proof.
  intros H c I L. unfold lookup_owner.
  rewrite (proj2 (member_exact _ _ c H)); [easy|].
  unfold binds. tauto.
Qed.

Lemma owner_implies_legal t f : layout t -> owns t f -> legal t.
Proof.
  induction t as [|c t IH]; [intros; constructor|].
  intros H F. destruct H as [V N]. inversion V; subst.
  simpl in N. apply NoDup_cons_iff in N as [P N].
  apply cons_legal. split.
  - apply IH; [now split|]. intros d I. now apply F; right.
  - intros L K. apply keys_in in K as [d [I [A E]]].
    apply P. rewrite <- (F c (or_introl eq_refl) L), <- E.
    rewrite (F d (or_intror I) A). now apply in_map.
Qed.

Theorem owner_exact t : layout t ->
  (legal t <-> exists f, finite_owner f /\ owns t f).
Proof.
  intro H. split.
  - intros L. exists (lookup_owner t). split.
    + now apply owner_range.
    + now apply legal_has_owner.
  - intros [f [_ F]]. exact (owner_implies_legal t f H F).
Qed.

(** One witness can be used under any formula which depends only on
    logical cells. In particular the guard of a missing branch must not
    be negated jointly with a free interpretation of ownership. *)
Theorem contract_extension (P : table -> Prop) t :
  layout t ->
  (legal t /\ P t <-> exists f, finite_owner f /\ owns t f /\ P t).
Proof.
  intros H. rewrite owner_exact by assumption. split.
  - intros [[f [F O]] A]. exists f. tauto.
  - intros [f [F [O A]]]. split; [now exists f|exact A].
Qed.

Theorem ownership_filter keep t f :
  (forall c, In c t -> live c = true -> keep c = true) ->
  (owns (filter keep t) f <-> owns t f).
Proof.
  intro K. unfold owns. split.
  - intros F c I L. apply F; [apply filter_In; split; auto|exact L].
  - intros F c I L. apply filter_In in I as [I _]. now apply F.
Qed.
