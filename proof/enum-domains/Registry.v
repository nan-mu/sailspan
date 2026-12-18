From Stdlib Require Import Arith List Lia.
Import ListNotations.

(* An owner is one copy of one producer. Each owner has its own type
   names. A slot counts from the oldest entry and never moves. *)
Definition key := (nat * nat)%type.
Definition key_eq (k j : key) : {k = j} + {k <> j}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition table := list (key * nat).
Definition entry (t : table) (slot : nat) := nth_error (rev t) slot.

Fixpoint lookup (t : table) (k : key) : option (nat * nat) :=
  match t with
  | [] => None
  | (j, n) :: older =>
      if key_eq k j then Some (length older,n) else lookup older k
  end.

Lemma lookup_in t k i n :
  lookup t k = Some (i,n) -> In (k,n) t.
Proof.
  induction t as [|[j m] t IH]; simpl; [discriminate|].
  destruct (key_eq k j) as [->|D]; intro H; [inversion H; auto|auto].
Qed.

Lemma lookup_absent t k :
  lookup t k = None <-> ~In k (map fst t).
Proof.
  induction t as [|[j m] t IH]; simpl; [tauto|].
  destruct (key_eq k j) as [->|D]; [split; [discriminate|tauto]|].
  rewrite IH. intuition congruence.
Qed.

Theorem lookup_spec t k i n :
  lookup t k = Some (i,n) -> entry t i = Some (k,n).
Proof.
  unfold entry. induction t as [|[j m] t IH]; simpl; [discriminate|].
  destruct (key_eq k j) as [->|D].
  - intro H. inversion H; subst.
    rewrite nth_error_app2, length_rev, Nat.sub_diag; [reflexivity|].
    now rewrite length_rev.
  - intro H. specialize (IH H).
    rewrite nth_error_app1; [exact IH|].
    apply nth_error_Some. congruence.
Qed.

Theorem slot_unique t k j i n m :
  lookup t k = Some (i,n) -> lookup t j = Some (i,m) -> k = j /\ n = m.
Proof.
  intros H F. apply lookup_spec in H, F. split; congruence.
Qed.

Corollary owner_separation t a b k l i j n m :
  a <> b -> lookup t (a,k) = Some (i,n) -> lookup t (b,l) = Some (j,m) ->
  i <> j.
Proof.
  intros D H F ->. destruct (slot_unique _ _ _ _ _ _ H F). congruence.
Qed.

Definition extends (t u : table) : Prop :=
  forall k i n, lookup t k = Some (i,n) -> lookup u k = Some (i,n).

Lemma extends_trans t u v : extends t u -> extends u v -> extends t v.
Proof. unfold extends. auto. Qed.

Definition declare (t : table) (k : key) (n : nat) : option (table * nat) :=
  if Nat.eq_dec n 0 then None else
  match lookup t k with
  | Some (i,m) => if Nat.eq_dec n m then Some (t,i) else None
  | None => Some ((k,n)::t, length t)
  end.

Theorem declare_sound t k n u i :
  declare t k n = Some (u,i) ->
  0 < n /\ lookup u k = Some (i,n) /\ extends t u.
Proof.
  unfold declare. destruct (Nat.eq_dec n 0); [discriminate|].
  destruct (lookup t k) as [[j m]|] eqn:H.
  - destruct (Nat.eq_dec n m); [|discriminate].
    intro E. inversion E; subst. split; [lia|]. split; [assumption|].
    unfold extends; auto.
  - intro E. inversion E; subst. split; [lia|]. split.
    + simpl. destruct (key_eq k k); congruence.
    + intros l d c L. simpl. destruct (key_eq l k); congruence.
Qed.

Theorem declare_exact t k n :
  (exists u i, declare t k n = Some (u,i)) <->
  0 < n /\ (forall i m, lookup t k = Some (i,m) -> n = m).
Proof.
  split.
  - intros (u & i & D). destruct (declare_sound _ _ _ _ _ D) as [P [L E]].
    split; [assumption|]. intros j m H. specialize (E _ _ _ H). congruence.
  - intros [P F]. unfold declare. destruct (Nat.eq_dec n 0); [lia|].
    destruct (lookup t k) as [[j m]|] eqn:H.
    + specialize (F j m eq_refl). destruct (Nat.eq_dec n m); [eauto|congruence].
    + eauto.
Qed.

Theorem fresh_slot t k n :
  0 < n -> lookup t k = None ->
  declare t k n = Some ((k,n)::t, length t) /\
  (forall j m i, lookup t j = Some (i,m) -> i < length t).
Proof.
  intros P H. split.
  - unfold declare. destruct (Nat.eq_dec n 0); [lia|]. now rewrite H.
  - intros j m i L. apply lookup_spec in L. unfold entry in L.
    rewrite <- length_rev. apply nth_error_Some. congruence.
Qed.

Lemma redeclare t k n i :
  0 < n -> lookup t k = Some (i,n) -> declare t k n = Some (t,i).
Proof.
  intros P H. unfold declare. destruct (Nat.eq_dec n 0); [lia|].
  rewrite H. destruct (Nat.eq_dec n n); congruence.
Qed.

Definition valid (t : table) :=
  NoDup (map fst t) /\ Forall (fun p => 0 < snd p) t.

Lemma empty_valid : valid [].
Proof. split; constructor. Qed.

Lemma valid_declare t k n u i :
  valid t -> declare t k n = Some (u,i) -> valid u.
Proof.
  intro V. unfold declare. destruct (Nat.eq_dec n 0); [discriminate|].
  destruct (lookup t k) as [[j m]|] eqn:H.
  - destruct (Nat.eq_dec n m); [|discriminate]. intro E; inversion E; subst; assumption.
  - intro E. inversion E; subst. destruct V as [U P].
    apply lookup_absent in H. split; constructor; simpl; auto; lia.
Qed.
