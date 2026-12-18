(** Global path admission. A live work item is represented by its exact
    visit marked Open Steps. Stopping the scheduler leaves those items
    unresolved. A step may pick any such occurrence, including one of
    several identical occurrences. Completed paths remain charged. *)
From Sailspan.replay Require Export Depth.
Import ListNotations.
Set Implicit Arguments.

Section Pool.
Context {V E : Type} (M : semantics V E) (default : V) (P : program).

Definition decision (ready : bool) cap :=
  if ready then Limit cap else match cap with 0 => Limit 0 | S _ => Postpone end.

(** cap is the number of slots available for the selected item including
    its own. Rejecting a fork preserves the entry slot for other admitted
    work. If there is no outcome, keep the stalled visit as a pending row. *)
Definition charge (ready : bool) cap k :=
  if ready then
    match cap,k with
    | 0,_ | _,0 => cap
    | S _,S _ => S (cap - k)
    end
  else cap.

Lemma admit_charge cap k :
  permit (Limit (S cap)) (S k) = true ->
  charge true (S cap) (S k) + k = S cap.
Proof.
  change ((S k <=? S cap) = true -> S (cap - k + k) = S cap).
  rewrite Nat.leb_le. intro H. now rewrite Nat.sub_add by (now apply le_S_n).
Qed.

Lemma refused_charge cap k :
  permit (Limit (S cap)) (S k) = false ->
  charge true (S cap) (S k) = 1.
Proof.
  change ((S k <=? S cap) = false -> S (cap - k) = 1).
  rewrite Nat.leb_gt. intro H.
  assert (L : cap <= k) by (apply Nat.lt_le_incl; now apply le_S_n).
  now rewrite (proj2 (Nat.sub_0_le cap k) L).
Qed.

Definition chunk (out : producer V E) ready cap a :=
  explore (fun _ => decision ready cap) 1 out a.

(** Only a scheduling hint can be taken from a different history. The
    offer and the requested interfaces may vary at every selection. *)
Definition selection := (visit V E * bool)%type.
Definition advisor := (visit V E -> profile) * (visit V E -> option proposal) : Type.
Definition choose (adv : advisor) := selected M default P (fst adv) (snd adv).

Inductive expand_pool (pick : selection) (adv : advisor)
    (cap : nat) (xs : list (result V E)) :
    nat -> list (result V E) -> Prop :=
| replace_visit rest ys :
    Permutation xs (Open Steps (fst pick)::rest) ->
    Permutation (chunk (choose adv) (snd pick) cap (fst pick) ++ rest) ys ->
    expand_pool pick adv cap xs
      (charge (snd pick) cap (length (choose adv (fst pick)))) ys.

Inductive schedule : list (selection * advisor) -> nat -> list (result V E) ->
    nat -> list (result V E) -> Prop :=
| idle cap xs : schedule [] cap xs cap xs
| dispatch pick adv rest cap xs next ys last zs :
    expand_pool pick adv cap xs next ys ->
    schedule rest next ys last zs ->
    schedule ((pick,adv)::rest) cap xs last zs.

Lemma same_choices u v a :
  Permutation (choose u a) (choose v a).
Proof.
  unfold choose. eapply Permutation_trans; [apply Permutation_sym|]; apply selection_permutation.
Qed.

Lemma same_dispatch pick u v cap xs next ys :
  expand_pool pick u cap xs next ys ->
  expand_pool pick v cap xs next ys.
Proof.
  intro H. destruct H as [rest ys A B].
  rewrite (Permutation_length (same_choices u v (fst pick))).
  apply replace_visit with (rest:=rest); auto.
  eapply Permutation_trans; [|exact B].
  apply Permutation_app; [|auto]. apply exploration_equiv. apply same_choices.
Qed.

(** The same sequence of visits and resource decisions is feasible after
    any change to the policy for retaining, evicting or looking up offers.
    The rule permits the same row order to be chosen after each expansion. *)
Theorem schedule_reuse path other cap xs next ys :
  map fst path = map fst other ->
  schedule path cap xs next ys -> schedule other cap xs next ys.
Proof.
  intros A H. induction H in A,other |- *.
  - destruct other; [constructor|discriminate].
  - destruct other as [|[k h] tl]; [discriminate|].
    simpl in A. inversion A; subst.
    eapply dispatch; [eapply same_dispatch; eauto|auto].
Qed.

Definition explains (t : terminal) (h : history V E) (z : result V E) : Prop :=
  match z with
  | Ended u g => t = u /\ h = g
  | Open _ b => behavior M default P b t h
  end.

Definition potential (xs : list (result V E)) t h :=
  exists z, In z xs /\ explains t h z.

Lemma potential_perm xs ys t h :
  Permutation xs ys -> (potential xs t h <-> potential ys t h).
Proof.
  intros Q. unfold potential. split; intros [z [I O]]; exists z;
    now split; [apply (in_both z Q)|].
Qed.

Lemma potential_app xs ys t h :
  potential (xs ++ ys) t h <-> potential xs t h \/ potential ys t h.
Proof.
  unfold potential. split.
  - intros [z [I O]]. apply in_app_or in I as [I|I]; [left|right]; now exists z.
  - intros [[z [I O]]|[z [I O]]]; exists z; rewrite in_app_iff; auto.
Qed.

Lemma potential_cons z xs t h :
  potential (z::xs) t h <-> explains t h z \/ potential xs t h.
Proof.
  unfold potential. split.
  - intros [w [[<-|I] O]]; [now left|right; now exists w].
  - intros [O|[w [I O]]]; [exists z|exists w]; simpl; auto.
Qed.

Lemma potential_chunk adv ready cap a t h :
  potential (chunk (choose adv) ready cap a) t h <-> behavior M default P a t h.
Proof.
  unfold potential, chunk, choose. split.
  - intros [[u g|d b] [I O]]; simpl in O.
    + destruct O as [-> ->]. eapply finite_sound. exact I.
    + eapply reconnect; [eapply frontier_sound; exact I|exact O].
  - intro B.
    destruct (frontier_complete (fun _ => decision ready cap) (fst adv) (snd adv) 1 B)
      as [I|[d [b [I [_ F]]]]].
    + exists (Ended t h). simpl. auto.
    + now exists (Open d b).
Qed.

Theorem dispatch_exact pick adv cap xs next ys t h :
  expand_pool pick adv cap xs next ys ->
  (potential xs t h <-> potential ys t h).
Proof.
  intro D. destruct D as [rest ys X Y].
  rewrite (potential_perm t h X), <- (potential_perm t h Y).
  now rewrite potential_cons, potential_app, potential_chunk.
Qed.

Theorem pool_exact path cap xs next ys t h :
  schedule path cap xs next ys -> (potential xs t h <-> potential ys t h).
Proof.
  intro S. induction S; [tauto|].
  rewrite <- IHS. eapply dispatch_exact; exact H.
Qed.

Theorem pool_behavior path cap root next ys t h :
  schedule path cap [Open Steps root] next ys ->
  (behavior M default P root t h <-> potential ys t h).
Proof.
  intro S. rewrite <- (pool_exact t h S), potential_cons.
  split; [now left|intros [B|[z [[] _]]]; exact B].
Qed.

Corollary pool_closed path cap root next ys :
  schedule path cap [Open Steps root] next ys -> closed ys ->
  forall t h, In (Ended t h) ys <-> behavior M default P root t h.
Proof.
  intros S C t h. rewrite (pool_behavior t h S). split.
  - intro H. exists (Ended t h). simpl. auto.
  - intros [[u g|d b] [I O]].
    + destruct O as [-> ->]. exact I.
    + exfalso. exact (C d b I).
Qed.

(** A prefix with no terminating continuation need not contribute to
    potential. Track its reachability independently of that equality. *)
Lemma reaches_trans a b c :
  reaches M default P a b -> reaches M default P b c -> reaches M default P a c.
Proof. intro H. induction H; [auto|intro C; eapply later; eauto]. Qed.

Definition grounded root (xs : list (result V E)) :=
  forall x, In x xs -> supported M default P root x.

Lemma grounding pick adv cap xs next ys root :
  expand_pool pick adv cap xs next ys -> grounded root xs -> grounded root ys.
Proof.
  intros S G x I. destruct S as [rest ys A B].
  assert (R : reaches M default P root (fst pick)).
  { apply (G (Open Steps (fst pick))). apply (in_both _ A). now left. }
  apply (in_both x B) in I. apply in_app_or in I as [I|I].
  - destruct x as [t h|d b]; simpl.
    + eapply reconnect; [exact R|]. eapply finite_sound; exact I.
    + eapply reaches_trans; [exact R|]. eapply frontier_sound; exact I.
  - apply G. apply (in_both _ A). now right.
Qed.

Theorem pool_sound path cap root next ys :
  schedule path cap [Open Steps root] next ys -> grounded root ys.
Proof.
  assert (G : grounded root [Open Steps root]).
  { intros x [<-|[]]. apply here. }
  generalize dependent [Open Steps root].
  intros xs A S. induction S; auto. apply IHS. eapply grounding; eauto.
Qed.

(** A closed final pool rules out silent divergence of any branch.
    Each live visit must settle within the remaining dispatch count. *)
Definition paid n (xs : list (result V E)) :=
  forall d b, In (Open d b) xs -> d = Steps /\ settles M default P n b.

Lemma longer n a : settles M default P n a -> settles M default P (S n) a.
Proof.
  induction n as [|n IH] in a |- *; [contradiction|].
  intros [R C]. split; [exact R|]. intros r j F D. apply IH. now apply C.
Qed.

Lemma enough_credit adv ready cap a n :
  paid n (chunk (choose adv) ready cap a) -> settles M default P (S n) a.
Proof.
  intro A. destruct cap as [|k].
  { destruct ready; discriminate (proj1 (A Capacity a (or_introl eq_refl))). }
  destruct ready; [|discriminate (proj1 (A Solver a (or_introl eq_refl)))].
  change (paid n (spread (explore (fun _ => Limit (S k)) 0 (choose adv))
                                 a (Limit (S k)) (choose adv a))) in A.
  split.
  - destruct (choose adv a) as [|r rs] eqn:O.
    + discriminate (proj1 (A Stalled a (or_introl eq_refl))).
    + exists r. apply (selected_spec M default P (fst adv) (snd adv)).
      change (In r (choose adv a)). rewrite O. now left.
  - intros r j F D.
    assert (Y : In r (choose adv a)) by (apply selected_spec; exact F).
    pose proof (included (explore (fun _ => Limit (S k)) 0 (choose adv)) a
                             (Limit (S k)) (choose adv a) r Y) as I.
    unfold follow in I. rewrite D in I.
    destruct (permit (Limit (S k)) (length (choose adv a))).
    + apply (proj2 (A Steps (arrive a r j) (I _ (or_introl eq_refl)))).
    + discriminate (proj1 (A Capacity (arrive a r j) (I _ (or_introl eq_refl)))).
Qed.

Lemma discharge pick adv cap xs next ys n :
  expand_pool pick adv cap xs next ys -> paid n ys -> paid (S n) xs.
Proof.
  intros D Y d b I. destruct D as [rest ys A B]. apply (in_both _ A) in I.
  destruct I as [H|J].
  - inversion H; subst. split; [reflexivity|].
    apply (enough_credit adv (snd pick) cap). intros u v K.
    apply Y. apply (in_both _ B). now apply in_or_app; left.
  - assert (K : In (Open d b) ys).
    { apply (in_both _ B). now apply in_or_app; right. }
    destruct (Y d b K) as [U W]. now split; [|apply longer].
Qed.

Lemma charges_paid path cap xs next ys :
  schedule path cap xs next ys -> closed ys -> paid (length path) xs.
Proof.
  intros S C. induction S.
  - intros d b I. exfalso. exact (C d b I).
  - simpl. eapply discharge; [exact H|now apply IHS].
Qed.

Theorem pool_progress path cap root next ys :
  schedule path cap [Open Steps root] next ys -> closed ys ->
  settles M default P (length path) root.
Proof.
  intros S C. exact (proj2 (charges_paid S C Steps root (or_introl eq_refl))).
Qed.

Theorem pool_nonempty path cap root next ys :
  schedule path cap [Open Steps root] next ys -> closed ys ->
  exists t h, In (Ended t h) ys.
Proof.
  intros Run C. pose proof (pool_progress Run C) as G.
  assert (K : forall n a, settles M default P n a -> exists t h, behavior M default P a t h).
  { induction n as [|n IH]; [intros a B; contradiction|].
    intros a [[r R] A]. destruct (destination r) as [j|t] eqn:D.
    - destruct (IH _ (A r j R D)) as [t [h [m B]]].
      exists t,h,(S m). eapply advance; eauto.
    - exists t,(extend a r),1. now apply stop. }
  destruct (K _ _ G) as [t [h B]]. exists t,h. now apply (pool_closed Run C).
Qed.
End Pool.
