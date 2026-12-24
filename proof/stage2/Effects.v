(* A barrier label includes its role and complete logical payload. Read
   stands only for a validated pure read. Writes carry bytes in increasing
   address order. Observations are stated pointwise at every address. *)
From Stdlib Require Import List Arith Bool.
Import ListNotations.

Definition memory := nat -> nat.
Definition put (m : memory) a v : memory :=
  fun i => if i =? a then v else m i.

Fixpoint write (m : memory) a (bytes : list nat) : memory :=
  match bytes with
  | [] => m
  | v :: rest => write (put m a v) (S a) rest
  end.

Lemma disjoint m a b v w i : a <> b ->
  put (put m a v) b w i = put (put m b w) a v i.
Proof.
  unfold put. destruct (i =? a) eqn:A, (i =? b) eqn:B; try reflexivity.
  apply Nat.eqb_eq in A, B. congruence.
Qed.

Lemma split_write xs ys m a :
  write m a (xs ++ ys) = write (write m a xs) (a + length xs) ys.
Proof.
  revert m a. induction xs; intros; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite IHxs. now rewrite Nat.add_succ_r.
Qed.

Lemma overwritten m a v w i : put (put m a v) a w i = put m a w i.
Proof. unfold put. now destruct (i =? a). Qed.

Lemma same_value m a i : put m a (m a) i = m i.
Proof. unfold put. destruct (i =? a) eqn:H; auto. now apply Nat.eqb_eq in H; subst. Qed.

Inductive event := Read | Store (a : nat) (bytes : list nat) | Barrier (label : nat).

Fixpoint observe (h : list event) (m : memory) i : list (nat * nat) :=
  match h with
  | [] => []
  | Read :: t => observe t m i
  | Store a vs :: t => observe t (write m a vs) i
  | Barrier k :: t => (k,m i) :: observe t m i
  end.

Definition erase := filter (fun e => match e with Read => false | _ => true end).
Theorem erase_reads h m i : observe (erase h) m i = observe h m i.
Proof.
  unfold erase. revert m. induction h as [|[|a vs|k] t IH]; intros; simpl;
    try rewrite IH; reflexivity.
Qed.

(* A sparse last-writer table. The fallback never changes across barriers. *)
Definition table := nat -> option nat.
Fixpoint fold_bytes (s : table) a (vs : list nat) : table :=
  match vs with
  | [] => s
  | v :: rest =>
      fold_bytes (fun i => if i =? a then Some v else s i) (S a) rest
  end.
Definition effective (entry : memory) (s : table) i :=
  match s i with Some v => v | None => entry i end.

Lemma fold_correct vs a s entry m i :
  effective entry s i = m i ->
  effective entry (fold_bytes s a vs) i = write m a vs i.
Proof.
  revert a s m. induction vs as [|v vs IHvs]; intros; simpl; auto.
  apply IHvs. unfold effective, put in *. now destruct (i =? a).
Qed.

Fixpoint projected (h : list event) entry (s : table) i : list (nat * nat) :=
  match h with
  | [] => []
  | Read :: t => projected t entry s i
  | Store a vs :: t => projected t entry (fold_bytes s a vs) i
  | Barrier k :: t => (k,effective entry s i) :: projected t entry s i
  end.

Lemma every_barrier h entry s m i :
  effective entry s i = m i -> projected h entry s i = observe h m i.
Proof.
  revert s m. induction h as [|[|a vs|k] t IH]; intros s m H; simpl; auto.
  - apply IH. now apply fold_correct.
  - now rewrite H, (IH s m H).
Qed.

Theorem projection h entry i :
  projected (erase h) entry (fun _ => None) i = observe h entry i.
Proof. rewrite <- erase_reads. apply every_barrier. reflexivity. Qed.

(* At a fixed input, the lists contain exactly the active histories.
   Equality of effects may select a different peer for every source. *)
Section Coverage.
Variable history : Type.
Variable same : history -> history -> bool.
Implicit Types xs ys : list history.

Definition missing xs ys :=
  existsb (fun p => negb (existsb (same p) ys)) xs.
Definition covered xs ys :=
  forall p, In p xs -> exists q, In q ys /\ same p q = true.
Definition witness xs ys :=
  exists p, In p xs /\ forall q, In q ys -> same p q = false.

Lemma missing_spec xs ys : missing xs ys = true <-> witness xs ys.
Proof.
  unfold missing, witness. rewrite existsb_exists. split.
  - intros [p [Hp H]]. exists p. split; auto. intros q Hq.
    apply negb_true_iff in H. destruct (same p q) eqn:E; auto.
    assert (existsb (same p) ys = true) by (apply existsb_exists; eauto).
    congruence.
  - intros [p [Hp H]]. exists p. split; auto. apply negb_true_iff.
    destruct (existsb (same p) ys) eqn:E; auto.
    apply existsb_exists in E as [q [Hq E]]. now rewrite (H q Hq) in E.
Qed.

Lemma covered_spec xs ys : missing xs ys = false <-> covered xs ys.
Proof.
  unfold missing, covered. split.
  - intros H p Hp. apply existsb_exists.
    destruct (existsb (same p) ys) eqn:E; auto.
    enough (missing xs ys = true) by (unfold missing in *; congruence).
    unfold missing. apply existsb_exists. exists p. split; auto. now rewrite E.
  - intros H. destruct (existsb _ xs) eqn:E; auto.
    apply existsb_exists in E as [p [Hp E]].
    specialize (H p Hp). apply existsb_exists in H. now rewrite H in E.
Qed.

Definition different xs ys := missing xs ys || missing ys xs.
Theorem different_iff xs ys :
  different xs ys = true <-> witness xs ys \/ witness ys xs.
Proof. unfold different. now rewrite orb_true_iff, !missing_spec. Qed.
Theorem equivalent_iff xs ys :
  negb (different xs ys) = true <-> covered xs ys /\ covered ys xs.
Proof. unfold different. now rewrite negb_true_iff, orb_false_iff, !covered_spec. Qed.

Variable input : Type.
Variables left right : input -> list history.

Theorem equivalent_on_domain :
  (forall i, negb (different (left i) (right i)) = true) <->
  (forall i, covered (left i) (right i) /\ covered (right i) (left i)).
Proof. split; intros H i; apply equivalent_iff; apply H. Qed.

Theorem counterexample_on_domain :
  (exists i, different (left i) (right i) = true) <->
  (exists i, witness (left i) (right i) \/ witness (right i) (left i)).
Proof. split; intros [i H]; exists i; apply different_iff; exact H. Qed.
End Coverage.

Print Assumptions disjoint.
Print Assumptions split_write.
Print Assumptions overwritten.
Print Assumptions same_value.
Print Assumptions erase_reads.
Print Assumptions projection.
Print Assumptions different_iff.
Print Assumptions equivalent_iff.
Print Assumptions equivalent_on_domain.
Print Assumptions counterexample_on_domain.
