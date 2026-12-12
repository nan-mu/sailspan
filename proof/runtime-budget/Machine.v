From Stdlib Require Import List Arith Lia.
Import ListNotations.

(* The input stays fixed. State includes any persistent external store.
   Each ordinary step commits an ordered batch of effects, even on return. *)
Inductive point (State Value : Type) :=
| Live (s : State)
| Halt (s : State) (v : Value).
Arguments Live {State Value} _.
Arguments Halt {State Value} _ _.

Inductive outcome (State Value : Type) :=
| Normal (s : State) (v : Value)
| Forced (s : State).
Arguments Normal {State Value} _ _.
Arguments Forced {State Value} _.

Record tick (State Value Effect : Type) := Tick {
  charge : nat;
  commits : list Effect;
  target : point State Value
}.
Arguments Tick {State Value Effect} _ _ _.
Arguments charge {State Value Effect} _.
Arguments commits {State Value Effect} _.
Arguments target {State Value Effect} _.

Section Machine.
Context {Input State Value Effect : Type}.
Local Abbreviation pc := (point State Value).
Local Abbreviation event := (tick State Value Effect).
Local Abbreviation history := (list event).

(* A finite list of possible ordinary steps. The price is known before
   consulting the list. Zero extra cost gives unit charging. *)
Variable next : Input -> State -> list (list Effect * pc).
Variable extra : Input -> State -> nat.
Definition price i s := S (extra i s).
Definition choices i s : history :=
  map (fun a => Tick (price i s) (fst a) (snd a)) (next i s).

Lemma chosen_price i s a : In a (choices i s) -> charge a = price i s.
Proof.
  unfold choices. intros H. apply in_map_iff in H as [b [<- _]]. reflexivity.
Qed.

Fixpoint spent (h : history) : nat :=
  match h with [] => 0 | a :: t => charge a + spent t end.
Definition effects (h : history) := flat_map commits h.

Lemma spent_app (h k : history) : spent (h ++ k) = spent h + spent k.
Proof. induction h; simpl; lia. Qed.

Lemma effects_app (h k : history) : effects (h ++ k) = effects h ++ effects k.
Proof. apply flat_map_app. Qed.

(* Unmetered finite prefixes include both live and terminal destinations. *)
Inductive path (i : Input) : pc -> history -> pc -> Prop :=
| here p : path i p [] p
| more s a h q : In a (choices i s) -> path i (target a) h q ->
    path i (Live s) (a :: h) q.

Lemma path_app i p h q k r :
  path i p h q -> path i q k r -> path i p (h ++ k) r.
Proof. induction 1; simpl; eauto using path. Qed.

Lemma path_progress i p h q : path i p h q -> length h <= spent h.
Proof.
  induction 1; simpl; [lia|]. rewrite (chosen_price _ _ _ H). unfold price. lia.
Qed.

(* Only Live performs a precheck. A terminal step may spend the last unit. *)
Inductive run (i : Input) : nat -> pc -> history -> outcome State Value -> Prop :=
| returned f s v : run i f (Halt s v) [] (Normal s v)
| exhausted f s : f < price i s -> run i f (Live s) [] (Forced s)
| paid f s a h o : price i s <= f -> In a (choices i s) ->
    run i (f - price i s) (target a) h o ->
    run i f (Live s) (a :: h) o.

Definition stop i f (q : pc) (o : outcome State Value) :=
  match q with
  | Halt s v => o = Normal s v
  | Live s => f < price i s /\ o = Forced s
  end.

Theorem run_exact i f p h o :
  run i f p h o <->
  exists q, path i p h q /\ spent h <= f /\ stop i (f - spent h) q o.
Proof.
  split.
  - induction 1.
    + exists (Halt s v). simpl. auto using path, Nat.le_0_l.
    + exists (Live s). simpl. rewrite Nat.sub_0_r. auto using path, Nat.le_0_l.
    + destruct IHrun as [q [P [B T]]]. exists q. split; [eauto using path|].
      simpl. rewrite (chosen_price _ _ _ H0), Nat.sub_add_distr. split; [lia|exact T].
  - intros [q [P [B T]]]. revert f B T.
    induction P; intros f B T; simpl in *.
    + destruct p; simpl in T; rewrite ?Nat.sub_0_r in T.
      * destruct T as [L ->]. now constructor.
      * subst. constructor.
    + rewrite (chosen_price _ _ _ H) in B, T.
      eapply paid; [lia|eassumption|]. apply IHP; [lia|].
      now rewrite <- Nat.sub_add_distr.
Qed.

Theorem normal_iff i f p h s v :
  run i f p h (Normal s v) <-> path i p h (Halt s v) /\ spent h <= f.
Proof.
  rewrite run_exact. split.
  - intros [[t|t w] [P [B T]]]; simpl in T.
    + destruct T as [_ T]. discriminate.
    + inversion T; subst. auto.
  - intros [P B]. exists (Halt s v). simpl. auto.
Qed.

Theorem forced_iff i f p h s :
  run i f p h (Forced s) <->
  path i p h (Live s) /\ spent h <= f /\ f < spent h + price i s.
Proof.
  rewrite run_exact. split.
  - intros [[t|t w] [P [B T]]]; simpl in T.
    + destruct T as [L T]. inversion T; subst. intuition lia.
    + discriminate.
  - intros [P [B L]]. exists (Live s). simpl. intuition lia.
Qed.

Theorem run_progress i f p h o : run i f p h o -> length h <= spent h /\ spent h <= f.
Proof.
  rewrite run_exact. intros [q [P [B _]]]. eauto using path_progress.
Qed.

(* Any affordable prefix can be replayed unchanged before a continuation. *)
Lemma resume i p h q : path i p h q -> forall f k o,
  spent h <= f -> run i (f - spent h) q k o -> run i f p (h ++ k) o.
Proof.
  intros P f k o B R. apply run_exact in R as [r [K [C T]]].
  apply run_exact. exists r. rewrite spent_app, Nat.sub_add_distr.
  split; [eauto using path_app|]. intuition lia.
Qed.

(* An exact criterion over all live prefixes, including branches that
   never produce an unmetered return. *)
Definition sufficient i f p :=
  forall h s, path i p h (Live s) -> spent h + price i s <= f.

Lemma safe_iff i f p :
  sufficient i f p <-> forall h s, ~ run i f p h (Forced s).
Proof.
  split.
  - intros A h s R. apply forced_iff in R as [P [_ L]]. specialize (A h s P). lia.
  - intros A h s P. remember (Live s) as r eqn:E in P. revert f A.
    induction P as [p|t a h q C P IH]; intros f A; subst.
    + simpl. apply Nat.nlt_ge. intros L. eapply A. now constructor.
    + assert (B : price i t <= f).
      { apply Nat.nlt_ge. intros L. apply (A [] t). now constructor. }
      simpl. rewrite (chosen_price _ _ _ C).
      assert (D : forall k u, ~ run i (f - price i t) (target a) k (Forced u)).
      { intros k u R. apply (A (a :: k) u). eauto using run. }
      specialize (IH eq_refl _ D). lia.
Qed.

Lemma safe_step i f s a :
  sufficient i f (Live s) -> In a (choices i s) ->
  sufficient i (f - price i s) (target a).
Proof.
  intros A C h t P. specialize (A (a :: h) t (more i s a h _ C P)).
  simpl in A. rewrite (chosen_price _ _ _ C) in A. lia.
Qed.

Lemma safe_path i p h q : path i p h q ->
  forall f, sufficient i f p -> spent h <= f.
Proof.
  induction 1; intros f A; simpl; [lia|].
  pose proof (A [] s (here i (Live s))) as B. simpl in B.
  specialize (IHpath _ (safe_step _ _ _ _ A H)). rewrite (chosen_price _ _ _ H). lia.
Qed.

Definition unmetered i p h (o : outcome State Value) :=
  match o with
  | Normal s v => path i p h (Halt s v)
  | Forced _ => False
  end.

Theorem correspondence i f p :
  sufficient i f p <-> forall h o, run i f p h o <-> unmetered i p h o.
Proof.
  split.
  - intros A h [s v|s]; simpl.
    + rewrite normal_iff. intuition eauto using safe_path.
    + specialize (proj1 (safe_iff _ _ _) A h s). tauto.
  - intros E. apply safe_iff. intros h s. rewrite E. simpl. tauto.
Qed.

(* An arbitrary observation can retain the complete history or project
   ordered external effects and the exit. Sets are compared pointwise. *)
Definition behaviors {Obs : Type} (observe : history -> outcome State Value -> Obs)
    (runs : history -> outcome State Value -> Prop) (b : Obs) :=
  exists h o, runs h o /\ observe h o = b.

Corollary behavior_correspondence {Obs : Type} (observe : history -> outcome State Value -> Obs)
    i f p b : sufficient i f p ->
  (behaviors observe (run i f p) b <-> behaviors observe (unmetered i p) b).
Proof.
  intros A. pose proof (proj1 (correspondence _ _ _) A) as C. unfold behaviors.
  split; intros [h [o [R E]]]; exists h, o; split; [apply C| |apply C|]; assumption.
Qed.

Lemma unit_spent (unit_cost : forall i s, extra i s = 0) i p h q :
  path i p h q -> spent h = length h.
Proof.
  induction 1; simpl; [reflexivity|].
  rewrite (chosen_price _ _ _ H), IHpath. unfold price. now rewrite unit_cost.
Qed.

(* Nonempty ordinary choices are needed only for existence. *)
Definition enabled := forall i s, next i s <> [].
Lemma run_exists : enabled -> forall f i p, exists h o, run i f p h o.
Proof.
  intros E f. induction f using lt_wf_ind. intros i [s|s v].
  - destruct (le_lt_dec (price i s) f) as [B|L].
    + destruct (choices i s) as [|a rest] eqn:C.
      * unfold choices in C. apply map_eq_nil in C. contradiction (E i s).
      * assert (D : f - price i s < f) by (unfold price in *; lia).
        destruct (H _ D i (target a)) as [h [o R]].
        exists (a :: h), o. eapply paid; [exact B|rewrite C; now left|exact R].
    + exists [], (Forced s). now constructor.
  - exists [], (Normal s v). constructor.
Qed.

Lemma path_upper_bound i p h q bound :
  (forall t, price i t <= bound) -> path i p h q -> spent h <= length h * bound.
Proof.
  intros M P. induction P; simpl; [lia|].
  rewrite (chosen_price _ _ _ H). specialize (M s). lia.
Qed.

(* A forced run has paid for as many whole steps as this branch permits. *)
Theorem forced_minimum i f p h s bound :
  (forall t, price i t <= bound) -> run i f p h (Forced s) ->
  f < S (length h) * bound.
Proof.
  intros M R. apply forced_iff in R as [P [_ L]].
  pose proof (path_upper_bound _ _ _ _ _ M P) as B.
  simpl. specialize (M s). lia.
Qed.

Corollary forced_unit (unit_cost : forall i s, extra i s = 0) i f p h s :
  run i f p h (Forced s) -> length h = f.
Proof.
  intros R. apply forced_iff in R as [P [B L]].
  rewrite (unit_spent unit_cost _ _ _ _ P) in B, L. unfold price in L. rewrite unit_cost in L. lia.
Qed.

Theorem exact_last_step i s a t v :
  In a (choices i s) -> target a = Halt t v ->
  run i (price i s) (Live s) [a] (Normal t v) /\
  (forall o, run i (price i s) (Live s) [a] o -> o = Normal t v).
Proof.
  intros C T. split.
  - eapply paid; [lia|exact C|]. rewrite T. constructor.
  - intros o R. inversion R; subst. rewrite T in *. match goal with
    | H : run _ _ (Halt _ _) _ _ |- _ => now inversion H
    end.
Qed.

(* An a priori depth bound must cover every live prefix. *)
Corollary depth_suffices i f p depth bound :
  (forall s, price i s <= bound) ->
  (forall h s, path i p h (Live s) -> length h < depth) ->
  depth * bound <= f -> sufficient i f p.
Proof.
  intros M D F h s P. specialize (D _ _ P).
  pose proof (path_upper_bound _ _ _ _ _ M P) as B.
  specialize (M s). pose proof (Nat.mul_le_mono_r _ _ bound D). simpl in *. lia.
Qed.

(* Increasing fuel can change an exit, but the same branch can always
   retain its entire committed prefix. Normal exits persist unchanged. *)
Theorem extend_budget (E : enabled) i f g p h o :
  f <= g -> run i f p h o ->
  exists k u, run i g p (h ++ k) u /\ effects (h ++ k) = effects h ++ effects k /\
    ((exists s, o = Forced s) \/ (k = [] /\ u = o)).
Proof.
  intros B R. destruct o as [s v|s].
  - apply normal_iff in R as [P C]. exists [], (Normal s v).
    split; [rewrite app_nil_r; apply normal_iff; split; [exact P|lia]|].
    split; [apply effects_app|auto].
  - apply forced_iff in R as [P [C L]].
    destruct (run_exists E (g - spent h) i (Live s)) as [k [u K]].
    exists k, u. split; [eapply resume; [exact P|lia|exact K]|].
    split; [apply effects_app|left; eauto].
Qed.

(* Bounding just returning histories is enough if every live prefix
   admits some terminating continuation. The loop example tests this
   extra premise separately from the bound. *)
Theorem returning_bound i f p :
  (forall u s, path i p u (Live s) ->
     exists k t v, path i (Live s) k (Halt t v)) ->
  (sufficient i f p <->
   forall h t v, path i p h (Halt t v) -> spent h <= f).
Proof.
  intros completes. split.
  - intros A h t v P. eapply safe_path; eauto.
  - intros B u s P. destruct (completes u s P) as [k [t [v K]]].
    specialize (B _ _ _ (path_app _ _ _ _ _ _ P K)). rewrite spent_app in B.
    inversion K as [|s' a h q C T]; subst. simpl in B.
    rewrite (chosen_price _ _ _ C) in B. lia.
Qed.

End Machine.
