From Stdlib Require Import List Bool.
Import ListNotations.

Definition same {A} (l r : list A) := forall v, In v l <-> In v r.
Definition agrees {X A} (xs : list X) (l r : X -> list A) :=
  forall x, In x xs -> same (l x) (r x).

Inductive direction := LeftOnly | RightOnly.
Definition mismatch {A} (l r : list A) d v :=
  match d with
  | LeftOnly => In v l /\ ~ In v r
  | RightOnly => In v r /\ ~ In v l
  end.

Inductive verdict (X A : Type) :=
| Equal
| Different (x : X) (d : direction) (v : A)
| Pending.
Arguments Equal {X A}.
Arguments Different {X A}.
Arguments Pending {X A}.

Section Compare.
  Context {X A : Type} (eq : forall a b : A, {a = b} + {a <> b}).

  Definition missing (ys : list A) v := if in_dec eq v ys then false else true.

  Lemma missing_spec ys v : missing ys v = true <-> ~ In v ys.
  Proof. unfold missing. destruct (in_dec eq v ys); intuition discriminate. Qed.

  Definition gap (l r : list A) :=
    match find (missing r) l with
    | Some v => Some (LeftOnly, v)
    | None => option_map (pair RightOnly) (find (missing l) r)
    end.

  Lemma gap_some l r d v : gap l r = Some (d,v) -> mismatch l r d v.
  Proof.
    unfold gap. destruct (find (missing r) l) eqn:E.
    - inversion 1; subst. apply find_some in E as [Hin M].
      split; [assumption | now apply missing_spec].
    - destruct (find (missing l) r) eqn:F; [|discriminate].
      inversion 1; subst. apply find_some in F as [Hin M].
      split; [assumption | now apply missing_spec].
  Qed.

  Lemma no_missing l r : find (missing r) l = None -> incl l r.
  Proof.
    intros H v Hv. pose proof (find_none _ _ H v Hv) as E.
    unfold missing in E. destruct (in_dec eq v r); congruence.
  Qed.

  Lemma gap_none l r : gap l r = None <-> same l r.
  Proof.
    split.
    - unfold gap. destruct (find (missing r) l) eqn:E; [discriminate|].
      destruct (find (missing l) r) eqn:F; [discriminate|].
      intros _ v. split; [apply (no_missing _ _ E) | apply (no_missing _ _ F)].
    - intros H. destruct (gap l r) as [[d v]|] eqn:E; [|reflexivity].
      apply gap_some in E. specialize (H v). destruct d; cbn in E; tauto.
  Qed.

  Context (known : X -> bool) (l r : X -> list A).

  (* A checked counterexample remains decisive across gaps in the evidence. *)
  Fixpoint search (xs : list X) : option (X * (direction * A)) :=
    match xs with
    | [] => None
    | x :: tail =>
        match (if known x then gap (l x) (r x) else None) with
        | Some w => Some (x,w)
        | None => search tail
        end
    end.

  Definition assess (xs : list X) : verdict X A :=
    match search xs with
    | Some (x,(d,v)) => Different x d v
    | None => if forallb known xs then Equal else Pending
    end.

  Lemma search_some xs x d v :
    search xs = Some (x,(d,v)) ->
    In x xs /\ known x = true /\ mismatch (l x) (r x) d v.
  Proof.
    induction xs as [|y ys IH]; [discriminate|]. cbn.
    destruct (known y) eqn:K; [destruct (gap (l y) (r y)) eqn:G |].
    - inversion 1; subst. repeat split; auto. now apply gap_some.
    - intros H. specialize (IH H). tauto.
    - intros H. specialize (IH H). tauto.
  Qed.

  Lemma search_none xs :
    search xs = None <->
    forall x, In x xs -> known x = true -> same (l x) (r x).
  Proof.
    induction xs as [|y ys IH]; [cbn; tauto|].
    cbn. split.
    - intros H x [<- | Hin] K.
      + rewrite K in H. destruct (gap (l y) (r y)) eqn:G; [discriminate|].
        now apply gap_none.
      + apply IH; auto. destruct (known y); auto.
        destruct (gap (l y) (r y)); [discriminate | assumption].
    - intros H. assert (T : search ys = None) by (apply IH; intuition).
      destruct (known y) eqn:K; auto.
      rewrite (proj2 (gap_none _ _) (H y (or_introl eq_refl) K)). exact T.
  Qed.

  Theorem equal_iff xs :
    assess xs = Equal <->
    (forall x, In x xs -> known x = true) /\ agrees xs l r.
  Proof.
    unfold assess. rewrite <- forallb_forall.
    split.
    - destruct (search xs) as [[x [d v]]|] eqn:E; [discriminate|].
      destruct (forallb known xs) eqn:K; [|discriminate].
      intros _. split; auto. rewrite forallb_forall in K.
      intros x H. exact (proj1 (search_none xs) E x H (K x H)).
    - intros [K H]. rewrite K. rewrite (proj2 (search_none xs) (fun x I _ => H x I)).
      reflexivity.
  Qed.

  Theorem different_sound xs x d v :
    assess xs = Different x d v ->
    In x xs /\ known x = true /\ mismatch (l x) (r x) d v.
  Proof.
    unfold assess. destruct (search xs) as [[y [e a]]|] eqn:E.
    - inversion 1; subst. now apply search_some.
    - destruct (forallb known xs); discriminate.
  Qed.

  Theorem difference_iff xs :
    (exists x d v, assess xs = Different x d v) <->
    exists x, In x xs /\ known x = true /\ ~ same (l x) (r x).
  Proof.
    split.
    - intros (x & d & v & D). apply different_sound in D as [I [K M]].
      exists x. repeat split; auto. intros H. specialize (H v).
      destruct d; cbn [mismatch] in M; tauto.
    - intros (x & I & K & N). unfold assess.
      destruct (search xs) as [[y [d v]]|] eqn:E.
      + now exists y, d, v.
      + exfalso. exact (N (proj1 (search_none xs) E x I K)).
  Qed.

  Theorem pending_iff xs :
    assess xs = Pending <->
      ~ (forall x, In x xs -> known x = true) /\
      (forall x, In x xs -> known x = true -> same (l x) (r x)).
  Proof.
    unfold assess. rewrite <- search_none, <- forallb_forall.
    destruct (search xs) as [[x [d v]]|], (forallb known xs); intuition discriminate.
  Qed.
End Compare.
