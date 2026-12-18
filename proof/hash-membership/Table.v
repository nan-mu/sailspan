(** Logical membership and a finite encoding of its legal domain. *)
From Stdlib Require Import ZArith List Bool Lia.
From Sailspan.membership Require Import Bits.
Import ListNotations.
Open Scope Z_scope.

Record cell := Cell { position: Z; live: bool; key: Z; contents: Z }.
Definition table := list cell.
Definition valid c := slot (position c) /\ word (key c).
Definition layout t := Forall valid t /\ NoDup (map position t).
Definition keys t := map key (filter live t).
Definition legal t := NoDup (keys t).
Definition binds t q c := In c t /\ live c = true /\ key c = q.
Definition member t q := find (fun c => live c && (key c =? q)) t.

Lemma keys_in t q : In q (keys t) <-> exists c, binds t q c.
Proof.
  unfold keys, binds. rewrite in_map_iff. split.
  - intros [c [E I]]. apply filter_In in I. exists c. tauto.
  - intros [c [I [L E]]]. exists c. rewrite filter_In. tauto.
Qed.

Lemma cons_legal c t :
  legal (c::t) <-> legal t /\ (live c = true -> ~ In (key c) (keys t)).
Proof.
  unfold legal, keys. simpl. destruct (live c).
  - simpl. rewrite NoDup_cons_iff. tauto.
  - split; [intros H; split; [exact H|discriminate]|tauto].
Qed.

Lemma unique_binding t q c d :
  legal t -> binds t q c -> binds t q d -> c = d.
Proof.
  induction t as [|a t IH]; [intros _ [[] _]|].
  rewrite cons_legal. intros [L Fresh] [[E|I] [A K]] [[F|J] [B R]].
  - congruence.
  - subst c. exfalso. apply (Fresh A). apply keys_in. exists d.
    unfold binds. intuition congruence.
  - subst d. exfalso. apply (Fresh B). apply keys_in. exists c.
    unfold binds. intuition congruence.
  - apply IH; unfold binds; tauto.
Qed.

Lemma member_some t q c : member t q = Some c -> binds t q c.
Proof.
  intros H. apply find_some in H. now rewrite andb_true_iff, Z.eqb_eq in H.
Qed.

Lemma member_none t q : member t q = None <-> ~ In q (keys t).
Proof.
  rewrite keys_in. destruct (member t q) as [c|] eqn:E.
  - pose proof (member_some _ _ _ E). split; [discriminate|].
    intro F. exfalso. apply F. now exists c.
  - split; [|reflexivity]. intros _ [c [I [L K]]].
    apply (find_none _ _ E) in I. now rewrite L,K,Z.eqb_refl in I.
Qed.

Theorem member_exact t q c : legal t ->
  (member t q = Some c <-> binds t q c).
Proof.
  intros H. split; [apply member_some|]. intros B.
  destruct (member t q) as [d|] eqn:E.
  - f_equal. eapply unique_binding; [exact H|apply member_some; exact E|exact B].
  - apply member_none in E. exfalso. apply E. apply keys_in. now exists c.
Qed.

(** Active keys inhabit the high half of a 33-bit word. A hole carries
    only its original position, even if its stale key matches a live key. *)
Definition tag c := if live c then 2^32 + key c else position c.

Lemma tag_bounds c : valid c -> 0 <= tag c < 2^33.
Proof. unfold valid, word, slot, tag. destruct (live c); lia. Qed.

Lemma tag_conflict c d : valid c -> valid d -> position c <> position d ->
  (tag c = tag d <-> live c = true /\ live d = true /\ key c = key d).
Proof.
  unfold valid, word, slot, tag.
  destruct (live c), (live d); intuition (try discriminate; lia).
Qed.

Lemma tag_member c t : layout (c::t) ->
  (In (tag c) (map tag t) <-> live c = true /\ In (key c) (keys t)).
Proof.
  intros [V D]. inversion V as [| ? ? W V']; subst.
  simpl in D. apply NoDup_cons_iff in D as [Fresh _].
  rewrite in_map_iff,keys_in. split.
  - intros [d [E I]].
    assert (position d <> position c).
    { intro F. apply Fresh. rewrite <- F. now apply in_map. }
    apply (proj1 (tag_conflict d c (proj1 (Forall_forall _ _) V' _ I) W H)) in E.
    split; [tauto|exists d;unfold binds; tauto].
  - intros [A [d [I [B K]]]]. exists d. split; [|exact I].
    unfold tag. now rewrite A,B,K.
Qed.

Theorem tagged_exact t : layout t -> (NoDup (map tag t) <-> legal t).
Proof.
  induction t as [|c t IH].
  - intros _. split; intros; constructor.
  - intro H. simpl. rewrite NoDup_cons_iff, cons_legal, tag_member by assumption.
    assert (layout t).
    { destruct H as [V D]. inversion V. inversion D. now split. }
    rewrite IH by assumption. tauto.
Qed.

Lemma layout_filter keep t : layout t -> layout (filter keep t).
Proof.
  induction t as [|c t IH]; [easy|].
  intros [V D]. inversion V; subst. simpl in D. apply NoDup_cons_iff in D.
  specialize (IH ltac:(split; tauto)). simpl. destruct (keep c); [|exact IH].
  destruct IH as [V' D']. split; constructor; try assumption.
  intro M. apply (proj1 D). apply in_map_iff in M as [x [E I]].
  apply filter_In in I. rewrite <- E. apply in_map. tauto.
Qed.

Lemma keys_filter keep t :
  (forall c, In c t -> live c = true -> keep c = true) ->
  keys (filter keep t) = keys t.
Proof.
  induction t as [|c t IH]; [easy|].
  intro K. specialize (IH ltac:(intros;apply K;[now right|assumption])).
  unfold keys in *. simpl. destruct (keep c) eqn:E; simpl.
  - destruct (live c); simpl; congruence.
  - destruct (live c) eqn:L; [rewrite (K c (or_introl eq_refl) L) in E;discriminate|exact IH].
Qed.

Theorem known_holes_exact keep t :
  layout t -> (forall c, In c t -> live c = true -> keep c = true) ->
  (NoDup (map tag (filter keep t)) <-> legal t).
Proof.
  intros H K. rewrite tagged_exact by (now apply layout_filter).
  unfold legal. now rewrite keys_filter by assumption.
Qed.
