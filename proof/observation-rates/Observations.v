From Stdlib Require Import List PeanoNat Bool.
From Rates Require Import Domain Compare.
Import ListNotations.

(* A key is a logical coordinate fixed across both sides. None records
   non-occurrence in a complete outcome. Trailing absent cells are immaterial. *)
Definition cell := option nat.
Definition row := list cell.
Definition read (k : nat) (r : row) := nth k r None.
Definition view (ks : list nat) (r : row) := map (fun k => read k r) ks.
Definition cell_dec : forall a b : cell, {a = b} + {a <> b}.
Proof. decide equality. apply Nat.eq_dec. Defined.

(* Every legal input has at least one complete outcome on either side. *)
Definition model := input -> row * list row.
Definition runs (m : model) (x : input) := fst (m x) :: snd (m x).
Definition outcomes {A} (observe : row -> A) (m : model) x :=
  map observe (runs m x).

Record study := {
  space : scope;
  declared : list nat;
  lhs : model;
  rhs : model;
  item_known : nat -> input -> bool;
  joint_known : input -> bool
}.

Definition instances (e : study) := inputs (space e).
Definition both (e : study) x := runs (lhs e) x ++ runs (rhs e) x.
Definition catalogue (e : study) := nodup Nat.eq_dec (declared e).
Definition occurs k r := exists v, read k r = Some v.
Definition reachable e k :=
  exists x r, In x (instances e) /\ In r (both e x) /\ occurs k r.

Definition occursb k r := match read k r with Some _ => true | None => false end.
Definition reached e k :=
  existsb (fun x => existsb (occursb k) (both e x)) (instances e).
Definition active e := filter (reached e) (catalogue e).

Lemma occurs_spec k r : occursb k r = true <-> occurs k r.
Proof.
  unfold occursb, occurs. destruct (read k r); split; eauto; try discriminate.
  intros [? H]. discriminate.
Qed.

Lemma reached_spec e k : reached e k = true <-> reachable e k.
Proof.
  unfold reached, reachable. rewrite existsb_exists. split.
  - intros (x & Hx & H). rewrite existsb_exists in H.
    destruct H as (r & Hr & H). exists x, r. now rewrite <- occurs_spec.
  - intros (x & r & Hx & Hr & H). exists x. split; auto.
    rewrite existsb_exists. exists r. now rewrite occurs_spec.
Qed.

Theorem denominator e k :
  In k (active e) <-> In k (declared e) /\ reachable e k.
Proof. unfold active, catalogue. now rewrite filter_In, nodup_In, reached_spec. Qed.

Theorem one_vote e : NoDup (active e).
Proof. apply NoDup_filter, NoDup_nodup. Qed.

Definition complete e := forall k, reachable e k -> In k (declared e).
Definition listed (ks : list nat) k := if in_dec Nat.eq_dec k ks then true else false.
Definition row_covered ks (r : row) :=
  forallb (fun k => negb (occursb k r) || listed ks k) (seq 0 (length r)).
Definition covered e :=
  forallb (fun x => forallb (row_covered (catalogue e)) (both e x)) (instances e).

Lemma listed_spec ks k : listed ks k = true <-> In k ks.
Proof. unfold listed. destruct (in_dec Nat.eq_dec k ks); intuition discriminate. Qed.

Lemma row_covered_spec ks r :
  row_covered ks r = true <-> forall k, occurs k r -> In k ks.
Proof.
  unfold row_covered. rewrite forallb_forall. split.
  - intros H k Hk. assert (B : k < length r).
    { destruct (Nat.lt_ge_cases k (length r)); auto.
      destruct Hk as [v Hv]. unfold read in Hv. rewrite nth_overflow in Hv; congruence. }
    specialize (H k (proj2 (in_seq _ _ _) (conj (Nat.le_0_l k) B))).
    rewrite (proj2 (occurs_spec _ _) Hk) in H. now apply listed_spec.
  - intros H k _. destruct (occursb k r) eqn:K; [|reflexivity].
    apply listed_spec, H, occurs_spec, K.
Qed.

Theorem covered_iff e : covered e = true <-> complete e.
Proof.
  unfold covered, complete, reachable, catalogue. rewrite forallb_forall. split.
  - intros H k (x & r & Hx & Hr & Hk). specialize (H x Hx).
    rewrite forallb_forall in H. specialize (H r Hr).
    rewrite row_covered_spec in H. apply (proj1 (nodup_In Nat.eq_dec _ _)), H, Hk.
  - intros H x Hx. rewrite forallb_forall. intros r Hr.
    rewrite row_covered_spec. intros k Hk. apply nodup_In, H. now exists x, r.
Qed.

Corollary denominator_complete e :
  complete e -> forall k, In k (active e) <-> reachable e k.
Proof. intros C k. rewrite denominator. unfold complete in C. intuition. Qed.

Definition item e k :=
  assess cell_dec (item_known e k)
    (outcomes (read k) (lhs e)) (outcomes (read k) (rhs e)) (instances e).

Definition joint e :=
  let ks := active e in
  assess (list_eq_dec cell_dec) (joint_known e)
    (outcomes (view ks) (lhs e)) (outcomes (view ks) (rhs e)) (instances e).

Definition item_agrees e k := agrees (instances e)
  (outcomes (read k) (lhs e)) (outcomes (read k) (rhs e)).
Definition joint_agrees e := agrees (instances e)
  (outcomes (view (active e)) (lhs e)) (outcomes (view (active e)) (rhs e)).

Lemma view_spec ks r s :
  view ks r = view ks s <-> forall k, In k ks -> read k r = read k s.
Proof.
  unfold view. split; [|apply map_ext_in].
  induction ks as [|i ks IH]; cbn; [tauto|].
  intros E k [<- | H]; injection E; auto.
Qed.

Lemma projected_inclusion (m n : model) x ks k :
  In k ks -> incl (outcomes (view ks) m x) (outcomes (view ks) n x) ->
  incl (outcomes (read k) m x) (outcomes (read k) n x).
Proof.
  intros Hk H v Hv. apply in_map_iff in Hv as (r & <- & Hr).
  specialize (H _ (in_map (view ks) _ _ Hr)).
  apply in_map_iff in H as (s & E & Hs).
  apply in_map_iff. exists s. split; auto. now apply (proj1 (view_spec _ _ _) E).
Qed.

Theorem joint_projects e k :
  joint_agrees e -> In k (active e) -> item_agrees e k.
Proof.
  intros H K x I v. split.
  - apply (projected_inclusion _ _ _ _ _ K). intros w. apply (H x I w).
  - apply (projected_inclusion _ _ _ _ _ K). intros w. apply (H x I w).
Qed.

Theorem joint_equal_item e k :
  joint e = Equal -> In k (active e) ->
  (forall x, In x (instances e) -> item_known e k x = true) ->
  item e k = Equal.
Proof.
  unfold joint, item. rewrite !equal_iff. intros [_ H] K E.
  split; auto. now apply joint_projects.
Qed.

Theorem item_difference e k x d v :
  In k (active e) -> item e k = Different x d v -> ~ joint_agrees e.
Proof.
  intros K D J. apply different_sound in D as [I [_ M]].
  pose proof (joint_projects _ _ J K x I v). destruct d; cbn [mismatch] in M; tauto.
Qed.

(* Full matching allows a different responding row for each source row,
   but the same responding row must match every coordinate. *)
Definition matches (e : study) (m n : model) :=
  forall x, In x (instances e) -> forall r, In r (runs m x) ->
    exists s, In s (runs n x) /\ forall k, read k s = read k r.
Definition equivalent e := matches e (lhs e) (rhs e) /\ matches e (rhs e) (lhs e).

Lemma matching_inclusion e m n {A} (obs : row -> A) :
  (forall r s, (forall k, read k s = read k r) -> obs s = obs r) ->
  matches e m n -> forall x, In x (instances e) ->
  incl (outcomes obs m x) (outcomes obs n x).
Proof.
  intros F H x I v V. apply in_map_iff in V as (r & <- & R).
  destruct (H x I r R) as (s & S & E). apply in_map_iff. exists s. auto.
Qed.

Theorem equivalent_projects e k : equivalent e -> item_agrees e k.
Proof.
  intros [L R] x I v. split; eapply matching_inclusion; eauto.
Qed.

Lemma active_view_complete e x r s :
  complete e -> In x (instances e) -> In r (both e x) -> In s (both e x) ->
  view (active e) s = view (active e) r -> forall k, read k s = read k r.
Proof.
  intros C I R S E k. destruct (in_dec Nat.eq_dec k (active e)) as [K | K].
  - now apply (proj1 (view_spec _ _ _) E).
  - assert (H : forall t, In t (both e x) -> read k t = None).
    { intros t T. destruct (read k t) eqn:V; auto. exfalso. apply K.
      apply (denominator_complete _ C). exists x,t. repeat split; auto. eexists; exact V. }
    now rewrite (H s S), (H r R).
Qed.

Theorem joint_exact e : complete e -> (joint_agrees e <-> equivalent e).
Proof.
  intros C. split.
  - intros J. split; intros x I r R.
    + pose proof (proj1 (J x I _) (in_map (view (active e)) _ _ R)) as H.
      apply in_map_iff in H as (s & E & S). exists s. split; auto.
      apply (active_view_complete e x); auto; apply in_or_app; auto.
    + pose proof (proj2 (J x I _) (in_map (view (active e)) _ _ R)) as H.
      apply in_map_iff in H as (s & E & S). exists s. split; auto.
      apply (active_view_complete e x); auto; apply in_or_app; auto.
  - intros [L R] x I v. split; eapply matching_inclusion; eauto;
      intros r s H; apply view_spec; auto.
Qed.

Theorem verified_difference e k x d v :
  item e k = Different x d v -> ~ equivalent e.
Proof.
  intros D H. apply different_sound in D as [I [_ M]].
  pose proof (equivalent_projects e k H x I v).
  destruct d; cbn [mismatch] in M; tauto.
Qed.

(* Closure under recombining coordinates at one fixed input. *)
Definition rectangular e (m : model) :=
  forall x, In x (instances e) -> forall r,
    (forall k, In k (active e) -> In (read k r) (outcomes (read k) m x)) ->
    In (view (active e) r) (outcomes (view (active e)) m x).

Definition deterministic e (m : model) :=
  forall x, In x (instances e) -> forall r s, In r (runs m x) -> In s (runs m x) ->
    forall k, In k (active e) -> read k r = read k s.

Lemma deterministic_rectangular e m : deterministic e m -> rectangular e m.
Proof.
  intros D x I r H. apply in_map_iff. exists (fst (m x)). split; [|now left].
  apply view_spec. intros k K. specialize (H k K).
  apply in_map_iff in H as (s & <- & S). apply (D x I); auto. now left.
Qed.

Lemma assemble e m n :
  rectangular e n ->
  (forall k, In k (active e) -> forall x, In x (instances e) ->
    incl (outcomes (read k) m x) (outcomes (read k) n x)) ->
  forall x, In x (instances e) ->
    incl (outcomes (view (active e)) m x) (outcomes (view (active e)) n x).
Proof.
  intros R H x I v V. apply in_map_iff in V as (r & <- & Hr).
  apply R; auto. intros k K. apply (H k K x I), in_map, Hr.
Qed.

Theorem items_suffice e :
  rectangular e (lhs e) -> rectangular e (rhs e) ->
  (forall k, In k (active e) -> item_agrees e k) -> joint_agrees e.
Proof.
  intros L R H x I v. split.
  - apply (assemble e _ _ R); auto. intros k K y Y w. apply (H k K y Y w).
  - apply (assemble e _ _ L); auto. intros k K y Y w. apply (H k K y Y w).
Qed.
