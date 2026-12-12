From Sailspan.simulation Require Import Behavior Simulation.

(* One machine chooses a bit after announcing a round. The other must
   already have chosen it when announcing the round. They can repeat
   forever, with a fresh nondeterministic choice every time. *)
Inductive token := Announce | Bit (b : bool).
Inductive late_state := Start | Select.
Inductive early_state := Begin | Chosen (b : bool).

Inductive late_step : late_state -> option token -> late_state -> Prop :=
| announce : late_step Start (Some Announce) Select
| select b : late_step Select (Some (Bit b)) Start.

Inductive early_step : early_state -> option token -> early_state -> Prop :=
| choose b : early_step Begin (Some Announce) (Chosen b)
| reveal b : early_step (Chosen b) (Some (Bit b)) Begin.

Definition late : machine unit late_state token unit unit :=
  {| entry := fun _ x => x = Start;
     step := late_step;
     readout := fun _ => Stuck |}.

Definition early : machine unit early_state token unit unit :=
  {| entry := fun _ x => x = Begin;
     step := early_step;
     readout := fun _ => Stuck |}.

Definition boundary x y := x = Start /\ y = Begin.
Definition unrestricted (_ : unit) := True.

Lemma late_to_early : simulation late early boundary.
Proof.
  intros x y [-> ->]. constructor.
  - intros o [_ H]. exact (False_rect _ (H _ _ announce)).
  - intros e t H. inversion H; subst. apply inspect.
    + intros o [_ G]. exact (False_rect _ (G _ _ (select true))).
    + intros u G. inversion G.
    + intros a u G. inversion G; subst.
      apply commit with (u := Begin) (y := Begin).
      * exists (Chosen b). split.
        -- exists Begin. split; [constructor|apply choose].
        -- exists (Chosen b). split; [constructor|apply reveal].
      * constructor.
      * split; reflexivity.
  - intros u H. inversion H.
Qed.

Lemma early_to_late : simulation early late (fun y x => boundary x y).
Proof.
  intros y x [-> ->]. constructor.
  - intros o [_ H]. exact (False_rect _ (H _ _ (choose true))).
  - intros e t H. inversion H; subst. apply inspect.
    + intros o [_ G]. exact (False_rect _ (G _ _ (reveal b))).
    + intros u G. inversion G.
    + intros a u G. inversion G; subst.
      apply commit with (u := Start) (y := Start).
      * exists Select. split.
        -- exists Start. split; [constructor|apply announce].
        -- exists Select. split; [constructor|apply select].
      * constructor.
      * split; reflexivity.
  - intros u H. inversion H.
Qed.

Theorem choice_equivalence : equivalent late early unrestricted.
Proof.
  eapply behavior_equivalence; [exact late_to_early| |exact early_to_late|].
  - intros i _ x ->. exists Begin. split; [reflexivity|split; reflexivity].
  - intros i _ y ->. exists Start. split; [reflexivity|split; reflexivity].
Qed.

CoFixpoint messages (bits : nat -> bool) n : behavior token unit unit :=
  Event Announce (Event (Bit (bits n)) (messages bits (S n))).

Lemma send_bits bits : forall n, executes late Start (messages bits n).
Proof.
  cofix IH. intro n.
  assert (H : messages bits n = Event Announce (Event (Bit (bits n)) (messages bits (S n)))).
  { exact (unfold_behavior (messages bits n)). }
  rewrite H. eapply produce; [exists Start; split; [constructor|apply announce]|].
  eapply produce; [exists Select; split; [constructor|apply select]|apply IH].
Qed.

Theorem every_bit_stream bits :
  exhibits late tt (messages bits 0) /\ exhibits early tt (messages bits 0).
Proof.
  assert (H : exhibits late tt (messages bits 0)).
  { exists Start. split; [reflexivity|apply send_bits]. }
  split; [exact H|exact (proj1 (choice_equivalence tt I _) H)].
Qed.

Lemma early_silent x y : silent early x y -> x = y.
Proof. intros H. destruct H as [s|s u t H _]; [reflexivity|inversion H]. Qed.

Lemma early_event x e t : emits early x e t -> early_step x (Some e) t.
Proof. intros (u & H & G). apply early_silent in H. now subst. Qed.

(* Quantify over every possible relation, not just [boundary]. Even the
   event obligation alone would force one fixed choice to support both bits. *)
Theorem immediate_impossible :
  ~ exists rel, covers late early rel unrestricted /\
                forall x y, rel x y -> matches late early rel x y.
Proof.
  intros (rel & cover & local).
  destruct (cover tt I Start eq_refl) as (y & -> & H).
  destruct (local _ _ H _ _ announce) as (u & v & Hu & Hv & Hr).
  apply early_silent in Hv. subst v. apply early_event in Hu. inversion Hu; subst.
  destruct (local _ _ Hr _ _ (select (negb b))) as (t & w & Ht & _).
  apply early_event in Ht. destruct b; inversion Ht.
Qed.

Print Assumptions choice_equivalence.
Print Assumptions every_bit_stream.
Print Assumptions immediate_impossible.
