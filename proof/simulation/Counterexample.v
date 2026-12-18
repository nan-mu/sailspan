From Sailspan.simulation Require Import Behavior Simulation.

(* Change just the progress obligation: any finite silent path, including
   the empty one, may re-establish the relation immediately. *)
Definition unranked {I L R E V F} (A : machine I L E V F) (B : machine I R E V F)
    (rel : L -> R -> Prop) :=
  forall x y, rel x y -> stops A B x y /\ plans A B rel x y /\
    forall x', step A x None x' -> exists y', silent B y y' /\ rel x' y'.

Inductive phase := Ready | Complete.

Inductive action (can_wait : bool) : phase -> option unit -> phase -> Prop :=
| send : action can_wait Ready (Some tt) Complete
| pause : can_wait = true -> action can_wait Ready None Ready.

Definition sender (can_wait : bool) : machine unit phase unit unit unit :=
  {| entry := fun _ x => x = Ready;
     step := action can_wait;
     readout := fun _ => Returned tt |}.

Definition any (_ : unit) := True.

Lemma same_entry p q : covers (sender p) (sender q) eq any.
Proof. intros i _ x ->. exists Ready. split; reflexivity. Qed.

Lemma no_progress_required p q : unranked (sender p) (sender q) eq.
Proof.
  intros x y ->. split.
  - intros o [Ho H]. destruct y.
    + exact (False_rect _ (H _ _ (send p))).
    + exists Complete. split; [constructor|].
      split; [exact Ho|intros a t G; inversion G].
  - split.
    + apply immediate. intros e u H. inversion H; subst.
      exists Complete, Complete. split.
      * exists Ready. split; [constructor|apply send].
      * split; [constructor|reflexivity].
    + intros t H. inversion H; subst. exists Ready. split; constructor.
Qed.

Lemma no_silent_change p x y : silent (sender p) x y -> x = y.
Proof.
  induction 1 as [s|s u t H _ IH]; [reflexivity|].
  inversion H; subst. reflexivity.
Qed.

Lemma completed p b :
  executes (sender p) Complete b -> b = Ended (Returned tt).
Proof.
  intro G. inversion G as [s o [u [H [Ho _]]]|s H|s e t tail [u [H Hu]] _]; subst.
  - reflexivity.
  - inversion H as [? ? Hs _]; inversion Hs.
  - apply no_silent_change in H. subst. inversion Hu.
Qed.

Definition sent : behavior unit unit unit := Event tt (Ended (Returned tt)).

Theorem sender_exact p b :
  exhibits (sender p) tt b <-> b = sent \/ (p = true /\ b = Diverged).
Proof.
  split.
  - intros (s & -> & G).
    inversion G as [x o [u [H [_ Hnone]]]|x H|x e t tail [u [H Hu]] Ht]; subst.
    + apply no_silent_change in H. subst. exact (False_rect _ (Hnone _ _ (send p))).
    + inversion H as [? ? Hs _]. inversion Hs; subst. now right.
    + apply no_silent_change in H. subst. inversion Hu; subst.
      apply completed in Ht. subst. now left.
  - intros [->|[-> ->]]; exists Ready; split; try reflexivity.
    + eapply produce.
      * exists Ready. split; [constructor|apply send].
      * apply finish. exists Complete. split; [constructor|].
        split; [reflexivity|intros a t H; inversion H].
    + apply diverge. cofix IH. eapply spin; [apply pause; reflexivity|exact IH].
Qed.

Theorem strict_inclusion :
  included (sender false) (sender true) any /\
  ~ included (sender true) (sender false) any.
Proof.
  split.
  - eapply behavior_inclusion; [|apply same_entry].
    intros x y H. destruct (no_progress_required false true x y H) as (K & M & _).
    constructor; [exact K|exact M|]. intros u G. inversion G; discriminate.
  - intro H.
    assert (G : exhibits (sender true) tt Diverged) by (apply sender_exact; now right).
    apply (H tt I Diverged) in G. apply sender_exact in G.
    destruct G as [G|[G _]]; discriminate.
Qed.

Theorem dropping_progress_is_unsound :
  covers (sender true) (sender false) eq any /\
  covers (sender false) (sender true) eq any /\
  unranked (sender true) (sender false) eq /\
  unranked (sender false) (sender true) eq /\
  ~ equivalent (sender true) (sender false) any.
Proof.
  repeat apply conj; try apply same_entry; try apply no_progress_required.
  intro H. apply (proj2 strict_inclusion). intros i Hi b. apply (H i Hi b).
Qed.

Print Assumptions sender_exact.
Print Assumptions strict_inclusion.
Print Assumptions dropping_progress_is_unsound.
