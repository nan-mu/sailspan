(** The ranking theorem talks about a single joint execution. Here its
    occurrences are interpreted as full transfers or barriers in a fixed
    shared environment. Their payloads may differ from visit to visit. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From Sailspan.commutation Require Import Traces Occurrences Memory Events Replay Visits.
Import ListNotations.

Definition event_word w (at_visit : visit -> event) := map at_visit (enumerate w).
Definition license (p : policy) (f : visit -> event) x y :=
  independent p (f x) (f y).

Lemma license_sym p f x y : license p f x y = license p f y x.
Proof. apply independent_sym. Qed.
Lemma license_self p f x : license p f x x = false.
Proof. apply independent_self. Qed.

Lemma interpret_swaps p f u v : swaps (license p f) u v ->
  swaps (independent p) (map f u) (map f v).
Proof.
  induction 1; simpl.
  - apply unchanged.
  - now apply under.
  - now apply cross.
  - eapply chain; eauto.
Qed.

Theorem rank_to_trace p u v (f g : visit -> event) :
  agree u v ->
  (forall x, seen u x -> f x = g x) ->
  checked (license p f) u v ->
  compare_trace p (event_word u f) (event_word v g) = true.
Proof.
  intros C Payload H. rewrite compare_swaps.
  unfold event_word. replace (map g (enumerate v)) with (map f (enumerate v)).
  - apply interpret_swaps, prior_swaps; auto using license_sym, license_self.
  - apply map_ext_in. intros x X. apply Payload, (proj2 (agree_seen _ _ C x)).
    now apply enumerate_in.
Qed.

Theorem rank_to_replay {E} (external : @contract E) p u v (f g : visit -> event) :
  agree u v ->
  (forall x, seen u x -> f x = g x) ->
  checked (license p f) u v ->
  forall s t, replay external s (event_word u f) t <->
              replay external s (event_word v g) t.
Proof. intros C H T. apply (compare_replay external p), rank_to_trace; assumption. Qed.

(** Evaluate the preceding theorem at a common input, including any external
    choices required to determine a unique observed word. No enumeration of
    that input space and no agreement of control-flow histories is needed. *)
Theorem joint_words {X E} (C : X -> Prop) (external : @contract E) p
  (U V : X -> list nat) (F G : X -> visit -> event) :
  (forall x, C x -> agree (U x) (V x)) ->
  (forall x t, C x -> seen (U x) t -> F x t = G x t) ->
  (forall x, C x -> checked (license p (F x)) (U x) (V x)) ->
  forall x s t, C x ->
    replay external s (event_word (U x) (F x)) t <->
    replay external s (event_word (V x) (G x)) t.
Proof.
  intros Count Fields Order x s t H. apply (rank_to_replay external p); auto.
Qed.

Definition pure_read id r := Transfer id (Access Read r [] []).
Definition pure_write id r := Transfer id (Access Write r [] []).

Lemma allow_single p r d : In (owner r) p -> allowed p (Access d r [] []).
Proof. intros H b B. destruct d; simpl in B; intuition congruence. Qed.

Theorem read_pair p i j r s :
  In (owner r) p -> In (owner s) p ->
  pure_read i r <> pure_read j s ->
  independent p (pure_read i r) (pure_read j s) = true.
Proof.
  intros A B D. apply independent_spec. split; [assumption|].
  split; [split; now apply allow_single|].
  split; intros w t H; inversion H.
Qed.

Lemma range_disjoint r s : (limit r <= offset s \/ limit s <= offset r) ->
  disjoint r s.
Proof.
  intro H. apply separate_spec. unfold separate.
  destruct (instance_dec (owner r) (owner s)); auto.
  rewrite orb_true_iff, !Nat.leb_le. exact H.
Qed.

Theorem write_pair p i j r s :
  In (owner r) p -> In (owner s) p ->
  (limit r <= offset s \/ limit s <= offset r) ->
  independent p (pure_write i r) (pure_write j s) = true.
Proof.
  intros A B D. apply independent_spec. split.
  - unfold pure_write. intro K. injection K as _ Eq. subst. pose proof (positive s). lia.
  - split; [split; now apply allow_single|].
    split; intros w t Hw Ht; simpl in Hw,Ht;
      destruct Hw as [<-|[]]; destruct Ht as [<-|[]]; apply range_disjoint; tauto.
Qed.

Theorem no_barrier_exchange p id detail e :
  independent p (Barrier id detail) e = false.
Proof. unfold independent. destruct (event_dec _ _); reflexivity. Qed.

(** Normalization is partial and carries the checked native address, not
    merely a statement that the source offset happens to be zero or four. *)
Inductive role := Data | DataEnd.
Definition slot r := match r with Data => 0 | DataEnd => 4 end.
Definition address base size r := match r with Data => base | DataEnd => base + size end.
Definition decode (base size off width value : nat) :=
  let r := if off =? 0 then Data else DataEnd in
  if (off =? slot r) && (width =? 4) && (value =? address base size r)
  then Some r else None.

Theorem decode_exact base size off width value r :
  decode base size off width value = Some r <->
  off = slot r /\ width = 4 /\ value = address base size r.
Proof.
  unfold decode. remember (if off =? 0 then Data else DataEnd) as candidate.
  split.
  - destruct ((_ =? _) && (_ =? _) && (_ =? _)) eqn:H; [|discriminate].
    intro E. injection E as <-. rewrite !andb_true_iff, !Nat.eqb_eq in H. tauto.
  - intros [-> [-> ->]]. destruct r; simpl in Heqcandidate; subst;
      simpl; rewrite Nat.eqb_refl; reflexivity.
Qed.

Theorem layout_change base base' size r :
  decode base size (slot r) 4 (address base size r) =
  decode base' size (slot r) 4 (address base' size r).
Proof. rewrite (proj2 (decode_exact _ _ _ _ _ r) (conj eq_refl (conj eq_refl eq_refl))).
       symmetry. now apply decode_exact. Qed.

Theorem entry_diamond {E} (external : @contract E) p i j a b rest :
  In (owner a) p -> In (owner b) p -> offset a = 0 -> offset b = 4 ->
  forall s t, replay external s (pure_read i a :: pure_read j b :: rest) t <->
              replay external s (pure_read j b :: pure_read i a :: rest) t.
Proof.
  intros A B O P. apply (compare_replay external p).
  apply compare_swaps, cross, read_pair; auto.
  unfold pure_read. intro K. injection K as _ Eq. subst. lia.
Qed.

Theorem mixed_pair p i j r s :
  In (owner r) p -> In (owner s) p ->
  (limit r <= offset s \/ limit s <= offset r) ->
  independent p (pure_write i r) (pure_read j s) = true.
Proof.
  intros A B D. apply independent_spec. split; [discriminate|].
  split; [split; now apply allow_single|].
  split; intros w t Hw Ht; simpl in Hw,Ht.
  - destruct Hw as [<-|[]]. destruct Ht as [<-|[]]. now apply range_disjoint.
  - contradiction.
Qed.
