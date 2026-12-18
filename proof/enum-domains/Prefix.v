From Stdlib Require Import Arith List Lia.
From Sailspan.Enums Require Import Registry.
Import ListNotations.

Definition declarations := list (nat * nat).

(* The table persists between prefixes. The list d authorizes uses at
   this cut only. Process declarations in forward order. *)
Fixpoint load (a : nat) (d : declarations) (t : table) : option table :=
  match d with
  | [] => Some t
  | (k,n) :: rest =>
      match declare t (a,k) n with
      | None => None
      | Some (u,_) => load a rest u
      end
  end.

Definition recorded (a : nat) (d : declarations) (u : table) :=
  forall k n, In (k,n) d -> 0 < n /\ exists i, lookup u (a,k) = Some (i,n).

Theorem loaded a d t u :
  load a d t = Some u -> extends t u /\ recorded a d u.
Proof.
  revert t. induction d as [|[k n] ds IH]; intros t H; simpl in H.
  - inversion H; subst. split; [unfold extends; auto|].
    intros ? ? F. inversion F.
  - destruct (declare t (a,k) n) as [[v i]|] eqn:D; [|discriminate].
    destruct (declare_sound _ _ _ _ _ D) as [P [L E]].
    destruct (IH v H) as [F R]. split; [eapply extends_trans; eauto|].
    intros j m [A|I]; [injection A as -> ->|now apply R].
    split; [assumption|]. exists i. now apply F.
Qed.

Theorem load_valid a d t u :
  valid t -> load a d t = Some u -> valid u.
Proof.
  revert t. induction d as [|[j n] ds IH]; intros t V L; simpl in L.
  - inversion L; subst; assumption.
  - destruct (declare t (a,j) n) as [[v i]|] eqn:D; [|discriminate].
    apply (IH v); [eapply valid_declare; eauto|assumption].
Qed.

Theorem untouched a d t u k :
  load a d t = Some u ->
  (forall j n, In (j,n) d -> k <> (a,j)) -> lookup u k = lookup t k.
Proof.
  revert t. induction d as [|[j n] ds IH]; intros t L N; simpl in L.
  - inversion L; reflexivity.
  - destruct (declare t (a,j) n) as [[v i]|] eqn:D; [|discriminate].
    rewrite (IH _ L); [|intros; eapply N; simpl; eauto].
    unfold declare in D. destruct (Nat.eq_dec n 0); [discriminate|].
    destruct (lookup t (a,j)) as [[h m]|].
    + destruct (Nat.eq_dec n m); [|discriminate]. inversion D; reflexivity.
    + inversion D; subst. simpl. destruct (key_eq k (a,j)); [|reflexivity].
      exfalso. apply (N j n); [now left|assumption].
Qed.

Corollary separate_owners a b d t u j :
  a <> b -> load a d t = Some u -> lookup u (b,j) = lookup t (b,j).
Proof.
  intros D L. eapply untouched; [exact L|]. intros; congruence.
Qed.

Definition consistent (d : declarations) :=
  (forall k n, In (k,n) d -> 0 < n) /\
  (forall k n m, In (k,n) d -> In (k,m) d -> n = m).

Definition agrees (a : nat) (d : declarations) (t : table) :=
  forall k n i m, In (k,n) d -> lookup t (a,k) = Some (i,m) -> n = m.

Lemma recorded_consistent a d t : recorded a d t -> consistent d.
Proof.
  intro R. split.
  - intros k n I. exact (proj1 (R k n I)).
  - intros k n m I J. destruct (R _ _ I) as [_ [i A]].
    destruct (R _ _ J) as [_ [j B]]. congruence.
Qed.

Theorem load_exact a d t :
  (exists u, load a d t = Some u) <-> consistent d /\ agrees a d t.
Proof.
  split.
  - intros [u L]. destruct (loaded _ _ _ _ L) as [E R].
    split; [now apply (recorded_consistent a d u)|].
    intros k n i m I M. destruct (R _ _ I) as [_ [j A]].
    specialize (E _ _ _ M). congruence.
  - revert t. induction d as [|[k n] ds IH]; intros t [[P F] A]; simpl; [eauto|].
    assert (G : exists v i, declare t (a,k) n = Some (v,i)).
    { apply declare_exact. split; [apply (P k n); now left|].
      intros i m L. eapply A; [now left|eassumption]. }
    destruct G as [v [i D]]. rewrite D.
    apply IH. split.
    + split.
      * intros j m I. apply (P j m). now right.
      * intros j m l I J. apply (F j m l); now right.
    + intros j m h l I H.
      destruct (Nat.eq_dec j k) as [->|N].
      * destruct (declare_sound _ _ _ _ _ D) as [_ [K _]].
        assert (m = n) by (apply (F k m n); [now right|now left]). congruence.
      * assert (L : load a [(k,n)] t = Some v) by (simpl; now rewrite D).
        rewrite (untouched _ _ _ _ _ L) in H.
        -- apply (A j m h l); [now right|assumption].
        -- intros x y [B|B]; [inversion B; congruence|inversion B].
Qed.

Theorem repeat_load a d t : recorded a d t -> load a d t = Some t.
Proof.
  intro R. induction d as [|[k n] ds IH]; [reflexivity|].
  simpl. destruct (R k n (or_introl eq_refl)) as [P [i L]].
  rewrite (redeclare _ _ _ _ P L). apply IH. intros j m I. apply R. now right.
Qed.

Lemma later_recorded a d t u :
  recorded a d t -> extends t u -> recorded a d u.
Proof.
  intros R H k n I. destruct (R _ _ I) as [P [i L]].
  split; [assumption|]. exists i. now apply H.
Qed.

(* Loading a disjoint producer cannot change acceptance of this prefix.
   The global slots can differ between the two orders. *)
Theorem order_independent a b d e t u :
  a <> b -> load a d t = Some u ->
  ((exists v, load b e u = Some v) <-> (exists v, load b e t = Some v)).
Proof.
  intros D L. rewrite !load_exact. unfold agrees.
  split; intros [C F]; split; [assumption| |assumption|]; intros k n i m I H.
  - apply (F k n i m I). now rewrite (separate_owners _ _ _ _ _ _ D L).
  - apply (F k n i m I). now rewrite (separate_owners _ _ _ _ _ _ D L) in H.
Qed.
