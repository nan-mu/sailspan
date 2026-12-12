From Stdlib Require Import List Arith Lia.
From RuntimeBudget Require Import Machine.
Import ListNotations.

Inductive leaf (Input State Value : Type) :=
| Finished (o : outcome State Value)
| Pending (i : Input) (s : State) (remaining : nat).
Arguments Finished {Input State Value} _.
Arguments Pending {Input State Value} _ _ _.

Section Explorer.
Context {Input State Value Effect : Type}.
Local Abbreviation pc := (point State Value).
Local Abbreviation event := (tick State Value Effect).
Local Abbreviation history := (list event).
Local Abbreviation report := (history * leaf Input State Value)%type.
Variable next : Input -> State -> list (list Effect * pc).
Variable extra : Input -> State -> nat.
Local Abbreviation step := (choices next extra).
Local Abbreviation cost := (price extra).
Local Abbreviation machine := (run next extra).
Local Abbreviation prefix := (path next extra).

Definition prepend (a : event) (r : report) : report := (a :: fst r, snd r).

(* Depth counts ordinary expansions along each branch. Already terminal
   states and failed machine prechecks need no further expansion. *)
Fixpoint explore (depth : nat) (i : Input) (fuel : nat) (p : pc) : list report :=
  match p with
  | Halt s v => [([], Finished (Normal s v))]
  | Live s =>
      if cost i s <=? fuel then
        match depth with
        | 0 => [([], Pending i s fuel)]
        | S d => flat_map (fun a =>
            map (prepend a) (explore d i (fuel - cost i s) (target a))) (step i s)
        end
      else [([], Finished (Forced s))]
  end.

Lemma branch_iff (xs : history) (k : event -> list report) h l :
  In (h,l) (flat_map (fun a => map (prepend a) (k a)) xs) <->
  exists a t, In a xs /\ h = a :: t /\ In (t,l) (k a).
Proof.
  rewrite in_flat_map. split.
  - intros [a [C M]]. apply in_map_iff in M as [[t u] [D P]].
    inversion D; subst. eauto.
  - intros [a [t [C [-> P]]]]. exists a. split; [exact C|].
    apply in_map_iff. exists (t,l). auto.
Qed.

Lemma expand_iff d i f s h l : cost i s <= f ->
  (In (h,l) (explore (S d) i f (Live s)) <->
   exists a t, In a (step i s) /\ h = a :: t /\
      In (t,l) (explore d i (f - cost i s) (target a))).
Proof.
  intros B. cbn [explore]. rewrite (proj2 (Nat.leb_le _ _) B). apply branch_iff.
Qed.

Theorem finished_iff d i f p h o :
  In (h, Finished o) (explore d i f p) <-> machine i f p h o /\ length h <= d.
Proof.
  revert f p h o. induction d as [|d IH]; intros f [s|s v] h o.
  - cbn [explore]. destruct (cost i s <=? f) eqn:B; cbn [In].
    + apply Nat.leb_le in B. split; [intros [E|E]; [discriminate|contradiction]|].
      intros [R L]. inversion R; subst; simpl in L; lia.
    + apply Nat.leb_gt in B. split.
      * intros [E|E]; [inversion E; subst|contradiction]. split; [apply exhausted; exact B|simpl; lia].
      * intros [R L]. inversion R; subst; auto; lia.
  - simpl. split.
    + intros [E|E]; [inversion E; subst|contradiction]. split; [apply returned|simpl; lia].
    + intros [R L]. inversion R; auto.
  - destruct (le_lt_dec (cost i s) f) as [B|B].
    + rewrite expand_iff by exact B. split.
      * intros [a [t [C [-> P]]]]. apply IH in P as [R L].
        split; [eauto using paid|simpl; lia].
      * intros [R L]. inversion R; subst; [lia|].
        simpl in L. eexists _, _. split; [eassumption|]. split; [reflexivity|].
        apply IH. split; [assumption|lia].
    + cbn [explore]. rewrite (proj2 (Nat.leb_gt _ _) B). simpl. split.
      * intros [E|E]; [inversion E; subst|contradiction]. split; [apply exhausted; exact B|simpl; lia].
      * intros [R L]. inversion R; subst; auto; lia.
  - simpl. split.
    + intros [E|E]; [inversion E; subst|contradiction]. split; [apply returned|simpl; lia].
    + intros [R L]. inversion R; auto.
Qed.

Theorem pending_iff d i f p h j t r :
  In (h, Pending j t r) (explore d i f p) <->
  j = i /\ prefix i p h (Live t) /\ length h = d /\
  spent h <= f /\ r = f - spent h /\ cost i t <= r.
Proof.
  revert f p h. induction d as [|d IH]; intros f [s|s v] h.
  - cbn [explore]. destruct (cost i s <=? f) eqn:B; cbn [In].
    + apply Nat.leb_le in B. split.
      * intros [E|E]; [inversion E; subst|contradiction].
        simpl. rewrite Nat.sub_0_r. auto 8 using here, Nat.le_0_l.
      * intros [-> [P [L [_ [-> _]]]]]. apply length_zero_iff_nil in L.
        subst. inversion P; subst. simpl. rewrite Nat.sub_0_r. auto.
    + apply Nat.leb_gt in B. split; [intros [E|E]; [discriminate|contradiction]|].
      intros [_ [P [L [_ [D A]]]]]. apply length_zero_iff_nil in L.
      subst. inversion P; subst. simpl in *. lia.
  - simpl. split; [intros [E|E]; [discriminate|contradiction]|].
    intros [_ [P _]]. inversion P.
  - destruct (le_lt_dec (cost i s) f) as [B|B].
    + rewrite expand_iff by exact B. split.
      * intros [a [k [C [-> W]]]]. apply IH in W as [J [P [L [K [D A]]]]].
        simpl. rewrite (chosen_price _ _ _ _ _ C), Nat.sub_add_distr.
        repeat split; eauto using more; lia.
      * intros [J [P [L [K [D A]]]]]. inversion P; subst; [discriminate|].
        eexists _, _. split; [eassumption|]. split; [reflexivity|]. apply IH.
        simpl in *. match goal with
        | C : In ?a (step _ _) |- _ => rewrite (chosen_price _ _ _ _ _ C) in *
        end. repeat split; auto; lia.
    + cbn [explore]. rewrite (proj2 (Nat.leb_gt _ _) B). simpl.
      split; [intros [E|E]; [discriminate|contradiction]|].
      intros [_ [P [L [K _]]]]. inversion P; subst; [discriminate|].
      simpl in K. match goal with
      | C : In ?a (step _ _) |- _ => rewrite (chosen_price _ _ _ _ _ C) in K
      end. lia.
  - simpl. split; [intros [E|E]; [discriminate|contradiction]|].
    intros [_ [P _]]. inversion P.
Qed.

(* Cutting a longer run computes a genuine residual configuration. *)
Lemma split_run d i f p h o : machine i f p h o -> d < length h ->
  exists u k t r, h = u ++ k /\ In (u, Pending i t r) (explore d i f p) /\
                   machine i r (Live t) k o.
Proof.
  revert f p h. induction d as [|d IH]; intros f p h R L;
    inversion R as [| |f' s a tail o' B C T]; subst; try (simpl in L; lia).
  - exists [], (a :: tail), s, f. split; [reflexivity|]. split; [|assumption].
    apply pending_iff. simpl. rewrite Nat.sub_0_r. auto 8 using here, Nat.le_0_l.
  - simpl in L. destruct (IH _ _ _ T (ltac:(lia))) as [u [k [t [r [-> [P K]]]]]].
    exists (a :: u), k, t, r. split; [reflexivity|]. split; [|assumption].
    rewrite expand_iff by exact B. exists a, u. auto.
Qed.

(* Every frontier record can be resumed with precisely its own input,
   concrete state and residual fuel. Concatenation preserves effect order. *)
Lemma resume_pending d i f p u j t r k o :
  In (u, Pending j t r) (explore d i f p) -> machine j r (Live t) k o ->
  machine i f p (u ++ k) o /\ effects (u ++ k) = effects u ++ effects k.
Proof.
  rewrite pending_iff. intros [-> [P [_ [B [-> _]]]]] R.
  split; [eauto using resume|apply effects_app].
Qed.

Definition residual (rs : list report) (h : history) (o : outcome State Value) :=
  exists u j t r k, In (u, Pending j t r) rs /\ machine j r (Live t) k o /\ h = u ++ k.

Theorem residual_iff d i f p h o :
  residual (explore d i f p) h o <-> machine i f p h o /\ d < length h.
Proof.
  split.
  - intros [u [j [t [r [k [P [K ->]]]]]]]. split.
    + exact (proj1 (resume_pending _ _ _ _ _ _ _ _ _ _ P K)).
    + apply pending_iff in P as [-> [_ [L [_ [_ A]]]]].
      rewrite length_app, L. inversion K; subst; simpl; lia.
  - intros [R L]. destruct (split_run _ _ _ _ _ _ R L) as [u [k [t [r [E [P K]]]]]].
    exists u, i, t, r, k. auto.
Qed.

Theorem history_decomposition d i f p h o :
  machine i f p h o <->
  In (h, Finished o) (explore d i f p) \/ residual (explore d i f p) h o.
Proof. rewrite finished_iff, residual_iff. destruct (le_lt_dec (length h) d); tauto. Qed.

Theorem behavior_decomposition {Obs : Type} (observe : history -> outcome State Value -> Obs)
    d i f p b :
  behaviors observe (machine i f p) b <->
  behaviors observe (fun h o => In (h, Finished o) (explore d i f p)) b \/
  behaviors observe (residual (explore d i f p)) b.
Proof.
  unfold behaviors. split.
  - intros [h [o [R E]]]. apply (history_decomposition d) in R as [D|P]; [left|right]; exists h, o; auto.
  - intros [[h [o [D E]]]|[h [o [P E]]]]; exists h, o; split;
      try exact E; apply (history_decomposition d); auto.
Qed.

Theorem pending_extends : enabled next -> forall d i f p u j t r,
  In (u, Pending j t r) (explore d i f p) ->
  exists a k o, machine i f p (u ++ a :: k) o.
Proof.
  intros E d i f p u j t r P.
  destruct (run_exists next extra E r j (Live t)) as [k [o K]].
  pose proof (proj1 (resume_pending _ _ _ _ _ _ _ _ _ _ P K)) as R.
  apply pending_iff in P as [-> [_ [_ [_ [_ B]]]]].
  inversion K; subst; [lia|]. eauto.
Qed.

Corollary enough_depth d i f p : f <= d ->
  (forall h j s r, ~ In (h, Pending j s r) (explore d i f p)) /\
  (forall h o, In (h, Finished o) (explore d i f p) <-> machine i f p h o).
Proof.
  intros B. split.
  - intros h j s r W. apply pending_iff in W as [_ [P [L [K [D A]]]]].
    pose proof (path_progress _ _ _ _ _ _ P). unfold price in A. lia.
  - intros h o. rewrite finished_iff. split; [tauto|]. intros R.
    pose proof (run_progress _ _ _ _ _ _ _ R). intuition lia.
Qed.

(* For a total machine, any unresolved record witnesses a missing complete
   history. A coarse observation could already coincide with another exit. *)
Theorem closed_iff (E : enabled next) d i f p :
  (forall h j s r, ~ In (h, Pending j s r) (explore d i f p)) <->
  (forall h o, In (h, Finished o) (explore d i f p) <-> machine i f p h o).
Proof.
  split.
  - intros N h o. rewrite (history_decomposition d). split; [auto|].
    intros [D|[u [j [s [r [k [P _]]]]]]]; [exact D|].
    contradiction (N _ _ _ _ P).
  - intros C h j s r P.
    destruct (pending_extends E _ _ _ _ _ _ _ _ P) as [a [k [o R]]].
    apply C in R. apply finished_iff in R as [_ B].
    apply pending_iff in P as [_ [_ [L _]]]. rewrite length_app in B. simpl in B. lia.
Qed.

(* Finite branching and nonempty choices ensure that even a zero-depth
   verification produces a report for every input. *)
Theorem report_exists (E : enabled next) d i f p :
  exists h l, In (h,l) (explore d i f p).
Proof.
  destruct (run_exists next extra E f i p) as [h [o R]].
  apply (history_decomposition d) in R as [F|[u [j [s [r [k [P _]]]]]]]; eauto.
Qed.

Theorem minimum_progress d i f p h l bound :
  (forall s, cost i s <= bound) ->
  In (h,l) (explore d i f p) ->
  length h <= Nat.min d f /\
  ((exists s v, l = Finished (Normal s v)) \/ Nat.min d (f / bound) <= length h).
Proof.
  intros M. destruct l as [[s v|s]|j t r].
  - rewrite finished_iff. intros [R D]. pose proof (run_progress _ _ _ _ _ _ _ R).
    split; [lia|left; eauto].
  - rewrite finished_iff. intros [R D]. pose proof (run_progress _ _ _ _ _ _ _ R).
    pose proof (forced_minimum _ _ _ _ _ _ _ _ M R) as L.
    assert (f / bound < S (length h)).
    { apply Nat.Div0.div_lt_upper_bound. rewrite Nat.mul_comm. exact L. }
    split; [lia|right; lia].
  - rewrite pending_iff. intros [_ [P [D [C _]]]].
    pose proof (path_progress _ _ _ _ _ _ P). split; [lia|right; lia].
Qed.

Corollary unit_progress (unit_cost : forall i s, extra i s = 0) d i f p h l :
  In (h,l) (explore d i f p) ->
  (exists s v, l = Finished (Normal s v)) \/ length h = Nat.min d f.
Proof.
  intros R. assert (M : forall s, cost i s <= 1) by
    (intros s; unfold price; rewrite unit_cost; lia).
  destruct (minimum_progress _ _ _ _ _ _ 1 M R) as [B [N|A]].
  - now left.
  - rewrite Nat.div_1_r in A. right. lia.
Qed.

(* Executable resumption keeps completed reports in place and only
   expands the concrete states saved at unresolved leaves. *)
Definition extend (d : nat) (r : report) : list report :=
  match snd r with
  | Finished _ => [r]
  | Pending j t remaining =>
      map (fun w => (fst r ++ fst w, snd w)) (explore d j remaining (Live t))
  end.

Lemma extend_prepend d a rs :
  flat_map (extend d) (map (prepend a) rs) = map (prepend a) (flat_map (extend d) rs).
Proof.
  induction rs as [|[h [o|j s r]] rs IH]; [reflexivity| |].
  - cbn [map flat_map extend prepend fst snd app]. now rewrite IH.
  - cbn [map flat_map extend prepend fst snd]. rewrite map_app, map_map, IH. reflexivity.
Qed.

Theorem resume_exact d n i f p :
  flat_map (extend n) (explore d i f p) = explore (d + n) i f p.
Proof.
  revert f p. induction d as [|d IH]; intros f [s|s v].
  - cbn [explore Nat.add]. destruct (cost i s <=? f) eqn:B.
    + cbn [flat_map extend fst snd]. rewrite app_nil_r.
      generalize (explore n i f (Live s)). intros rs. induction rs as [|[h l] rs IHrs].
      * reflexivity.
      * cbn [map fst snd app] in *. now rewrite IHrs.
    + destruct n; cbn [explore]; rewrite B; reflexivity.
  - destruct n; reflexivity.
  - cbn [explore Nat.add]. destruct (cost i s <=? f); [|reflexivity].
    induction (step i s) as [|a xs K]; [reflexivity|].
    cbn [flat_map]. rewrite flat_map_app, extend_prepend, IH, K. reflexivity.
  - reflexivity.
Qed.

End Explorer.
