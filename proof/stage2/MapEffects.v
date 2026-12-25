(* A fixed legal input supplies stable map membership. A slot number
   identifies one physical value of [width] little-endian bytes. Barrier
   labels encode the complete non-map payload and packet snapshot, including
   the helper arguments and result. The native producer must supply those
   labels, terminal coverage and the external isolation grant. *)
From Stdlib Require Import List Arith Bool Lia.
From Sailspan.commutation Require Effects.
Import ListNotations.

Record grant := Grant { exclusive : bool; single : bool; stable : bool }.
Definition permitted g := exclusive g && single g && stable g.

Inductive authority :=
| Revoked
| Requested (id key : nat)
| Live (id key slot : nat).

Inductive operation :=
| Call (label id key : nat)
| Lookup (label id key : nat) (result : option nat)
| Load (id key slot offset : nat) (bytes : list nat)
| Save (id key slot offset : nat) (bytes : list nat)
| Cut (label : nat)
| Finish (label : nat).

Section MapSemantics.
Variable width slots : nat.
Variable resolve : nat -> nat -> option nat.
Variable entry : Effects.memory.

Definition address slot off := slot * width + off.
Definition source (m : Effects.memory) slot off len :=
  map m (seq (address slot off) len).

Definition access p id key slot off bs :=
  match p with
  | Live a k s => (a =? id) && (k =? key) && (s =? slot) &&
                  (slot <? slots) && (0 <? length bs) &&
                  (off + length bs <=? width) && forallb (fun b => b <? 256) bs
  | _ => false
  end.

Definition result_ok id key (r : option nat) :=
  match r, resolve id key with
  | None, None => true
  | Some a, Some b => (a =? b) && (a <? slots)
  | _, _ => false
  end.

Definition pending p := match p with Requested _ _ => true | _ => false end.

(* Explicit successful lookups are the only source of authority. A public
   key read between call and result is an ordered Cut. A miss is observable
   and never licenses an access. *)
Fixpoint valid p (m : Effects.memory) h :=
  match h with
  | [] => false
  | Call _ id key :: t => negb (pending p) && valid (Requested id key) m t
  | Lookup _ id key r :: t =>
      match p with
      | Requested a k =>
          (a =? id) && (k =? key) && result_ok id key r &&
          valid (match r with Some s => Live id key s | None => Revoked end) m t
      | _ => false
      end
  | Load id k s a bs :: t =>
      access p id k s a bs &&
      (if list_eq_dec Nat.eq_dec bs (source m s a (length bs)) then true else false)
      && valid p m t
  | Save id k s a bs :: t =>
      access p id k s a bs && valid p (Effects.write m (address s a) bs) t
  | Cut _ :: t => valid p m t
  | Finish _ :: [] => negb (pending p)
  | Finish _ :: _ => false
  end.

Definition licensed g h := permitted g && valid Revoked entry h.

Lemma grant_required g h : licensed g h = true ->
  exclusive g = true /\ single g = true /\ stable g = true.
Proof. unfold licensed, permitted. rewrite !andb_true_iff. tauto. Qed.

Theorem reject_shared g h :
  exclusive g = false \/ single g = false \/ stable g = false -> licensed g h = false.
Proof.
  intros U. destruct (licensed g h) eqn:H; auto.
  apply grant_required in H. intuition congruence.
Qed.

Lemma access_spec p id k s a bs : access p id k s a bs = true ->
  p = Live id k s /\ s < slots /\ 0 < length bs /\
  a + length bs <= width /\ Forall (fun b => b < 256) bs.
Proof.
  destruct p; simpl; try discriminate.
  rewrite !andb_true_iff, !Nat.eqb_eq, !Nat.ltb_lt, Nat.leb_le.
  intros [[[[[[-> ->] ->] S] N] B] H]. repeat split; auto.
  apply Forall_forall. intros x I. apply Nat.ltb_lt.
  now apply (proj1 (forallb_forall _ _) H).
Qed.

Theorem read_source p m id k s a bs t :
  valid p m (Load id k s a bs :: t) = true ->
  p = Live id k s /\ a + length bs <= width /\
  bs = source m s a (length bs) /\ valid p m t = true.
Proof.
  simpl. rewrite !andb_true_iff.
  intros [[A B] T]. apply access_spec in A.
  destruct (list_eq_dec _ _ _) in B; [tauto|discriminate].
Qed.

Theorem write_bound p m id k s a bs t :
  valid p m (Save id k s a bs :: t) = true ->
  p = Live id k s /\ s < slots /\ a + length bs <= width /\
  valid p (Effects.write m (address s a) bs) t = true.
Proof. simpl. rewrite andb_true_iff. intros [A T]. apply access_spec in A. tauto. Qed.

Theorem lookup_binding p m label id k s t :
  valid p m (Lookup label id k (Some s) :: t) = true ->
  p = Requested id k /\ resolve id k = Some s /\ s < slots /\
  valid (Live id k s) m t = true.
Proof.
  destruct p; simpl; try discriminate. destruct (resolve id k) eqn:R;
    rewrite !andb_true_iff, !Nat.eqb_eq; try intuition discriminate.
  rewrite Nat.ltb_lt. intros [[[-> ->] [-> B]] T]. auto.
Qed.

Theorem miss_revokes p m l id k t :
  valid p m (Lookup l id k None :: t) = true ->
  resolve id k = None /\ valid Revoked m t = true.
Proof.
  destruct p; simpl; try discriminate. destruct (resolve id k);
    rewrite !andb_true_iff; intuition discriminate.
Qed.

Theorem revoked_cannot_access m id k s a bs t :
  valid Revoked m (Load id k s a bs :: t) = false /\
  valid Revoked m (Save id k s a bs :: t) = false.
Proof. split; reflexivity. Qed.

Theorem cannot_borrow_another_key m id k k' s a bs t : k <> k' ->
  valid (Live id k s) m (Save id k' s a bs :: t) = false.
Proof.
  intro H. simpl. apply Nat.eqb_neq in H. now rewrite H, andb_false_r.
Qed.

(* Pointwise concrete execution, before any folding. *)
Fixpoint run h (m : Effects.memory) i : list (nat * nat) :=
  match h with
  | [] => []
  | Load _ _ _ _ _ :: t => run t m i
  | Save _ _ s a bs :: t => run t (Effects.write m (address s a) bs) i
  | (Call l _ _ | Lookup l _ _ _ | Cut l | Finish l) :: t =>
      (l, m i) :: run t m i
  end.

Definition expand e :=
  match e with
  | Load _ _ _ _ _ => Effects.Read
  | Save _ _ s a bs => Effects.Store (address s a) bs
  | Call l _ _ | Lookup l _ _ _ | Cut l | Finish l => Effects.Barrier l
  end.

Definition folded h i :=
  Effects.projected (Effects.erase (map expand h)) entry (fun _ => None) i.

Theorem every_map_barrier h i : folded h i = run h entry i.
Proof.
  unfold folded. rewrite Effects.projection. generalize entry.
  induction h as [|e t IH]; intros m; [reflexivity|].
  destruct e; simpl; now rewrite IH.
Qed.

Lemma outside_write bs m a i :
  i < a \/ a + length bs <= i -> Effects.write m a bs i = m i.
Proof.
  revert m a. induction bs as [|b bs IH]; intros m a H; simpl in *; auto.
  rewrite IH by lia. unfold Effects.put.
  destruct (i =? a) eqn:T; auto. apply Nat.eqb_eq in T. lia.
Qed.

Theorem other_slot_unchanged m s a bs r i :
  s <> r -> i < width -> a + length bs <= width ->
  Effects.write m (address s a) bs (address r i) = m (address r i).
Proof.
  intros. apply outside_write. unfold address.
  destruct (Nat.lt_trichotomy s r) as [L|[L|L]]; try contradiction.
  - right. assert (Hbound : S s * width <= r * width) by (apply Nat.mul_le_mono_r; lia).
    simpl in Hbound. lia.
  - left. assert (Hbound : S r * width <= s * width) by (apply Nat.mul_le_mono_r; lia).
    simpl in Hbound. lia.
Qed.

(* In one input, the resolver is functional and every occupied slot
   carries exactly one business key. Thus equality of live keys is an
   exact alias test, even for a symbolic key and repeated lookups. *)
Definition unique_owner :=
  forall id k id' k' s, resolve id k = Some s -> resolve id' k' = Some s ->
    id = id' /\ k = k'.

Theorem alias_iff id k id' k' s r :
  unique_owner -> resolve id k = Some s -> resolve id' k' = Some r ->
  ((id =? id') && (k =? k') = true <-> s = r).
Proof.
  intros U A B. rewrite andb_true_iff, !Nat.eqb_eq.
  split; [intros [-> ->]; congruence|intros ->; eauto].
Qed.

Lemma write_byte m a bs j v : nth_error bs j = Some v ->
  Effects.write m a bs (a+j) = v.
Proof.
  revert m a j. induction bs as [|b rest IH]; intros m a [|j] H;
    simpl in *; try discriminate.
  - rewrite Nat.add_0_r, outside_write by lia.
    unfold Effects.put. rewrite Nat.eqb_refl. congruence.
  - rewrite Nat.add_succ_r. exact (IH _ (S a) _ H).
Qed.

(* Each lookup creates a view. A write overwrites byte j of *every*
   view carrying the same (id,key), preserving all unrelated bytes. *)
Definition update_view old (same : bool) a (bs : list nat) i :=
  if same && (a <=? i) then
    match nth_error bs (i-a) with Some v => v | None => old end
  else old.

Theorem view_update m id k id' k' s r a bs i :
  unique_owner -> resolve id k = Some s -> resolve id' k' = Some r ->
  a + length bs <= width -> i < width ->
  update_view (m (address r i)) ((id =? id') && (k =? k')) a bs i =
  Effects.write m (address s a) bs (address r i).
Proof.
  intros U A B L I. pose proof (alias_iff _ _ _ _ _ _ U A B) as E.
  unfold update_view. destruct ((id =? id') && (k =? k')) eqn:K; simpl.
  - assert (s = r) by tauto. subst r. destruct (a <=? i) eqn:J.
    + apply Nat.leb_le in J. destruct (nth_error bs (i-a)) eqn:D.
      * symmetry. replace (address s i) with (address s a + (i-a)) by (unfold address; lia).
        now apply write_byte.
      * apply nth_error_None in D. symmetry. apply outside_write. unfold address. lia.
    + apply Nat.leb_gt in J. symmetry. apply outside_write. unfold address. lia.
  - symmetry. apply other_slot_unchanged; try assumption. intuition discriminate.
Qed.

(* The checker stores all successful lookup references, never a physical
   256-slot snapshot. A slot absent from the prefix and not already live
   must still equal its initial value at every cut of that prefix. *)
Definition recorded s h := exists label id k, In (Lookup label id k (Some s)) h.
Definition unbound s p :=
  match p with Live _ _ r => r <> s | _ => True end.

Fixpoint labels h : list nat :=
  match h with
  | [] => []
  | (Load _ _ _ _ _ | Save _ _ _ _ _) :: t => labels t
  | (Call l _ _ | Lookup l _ _ _ | Cut l | Finish l) :: t => l :: labels t
  end.

Lemma no_record_tail s e t : ~ recorded s (e :: t) -> ~ recorded s t.
Proof.
  intros N (b & id & k & H). apply N. exists b,id,k. now right.
Qed.

Theorem untouched s i h p m :
  i < width -> valid p m h = true -> unbound s p -> ~ recorded s h ->
  run h m (address s i) = map (fun l => (l, m (address s i))) (labels h).
Proof.
  revert p m. induction h as [|e t IH]; intros p m I V U N; [reflexivity|].
  pose proof (no_record_tail _ _ _ N) as F.
  destruct e as [l id k|l id k r|id k r a bs|id k r a bs|l|l]; cbn [run labels map].
  - simpl in V. apply andb_true_iff in V as [_ T]. f_equal.
    apply (IH (Requested id k)); auto. exact Logic.I.
  - destruct p; simpl in V; try discriminate.
    apply andb_true_iff in V as [_ T]. f_equal. eapply IH; eauto.
    destruct r as [r|]; simpl; auto. intros ->. apply N.
    exists l,id,k. now left.
  - apply read_source in V as [_ [_ [_ T]]]. eapply IH; eauto.
  - apply write_bound in V as [-> [_ [B T]]].
    rewrite (IH _ _ I T U F).
    now rewrite (other_slot_unchanged _ _ _ _ _ _ U I B).
  - f_equal. apply (IH p); auto.
  - destruct t; [reflexivity|discriminate].
Qed.

(* A sparse snapshot needs only the slots observed so far. Even a slot
   first selected on a later suffix must still use its entry bytes here. *)
Definition registered p (seen : list nat) :=
  match p with Live _ _ s => In s seen | _ => True end.
Definition pristine (m : Effects.memory) (seen : list nat) :=
  forall s i, ~ In s seen -> i < width -> m (address s i) = entry (address s i).

Definition visible (m : Effects.memory) seen s i :=
  if in_dec Nat.eq_dec s seen then m (address s i) else entry (address s i).

Lemma visible_exact m seen s i :
  pristine m seen -> i < width -> visible m seen s i = m (address s i).
Proof.
  intros H I. unfold visible. destruct (in_dec _ _ _); auto. symmetry. now apply H.
Qed.

Theorem save_preserves_pristine m seen s a bs :
  pristine m seen -> In s seen -> a + length bs <= width ->
  pristine (Effects.write m (address s a) bs) seen.
Proof.
  intros H M B r i N I. assert (D : s <> r) by congruence.
  rewrite (other_slot_unchanged _ _ _ _ _ _ D I B). now apply H.
Qed.

Fixpoint snapshots h (m : Effects.memory) seen s i : list (nat * nat) :=
  match h with
  | [] => []
  | Load _ _ _ _ _ :: t => snapshots t m seen s i
  | Save _ _ r a bs :: t => snapshots t (Effects.write m (address r a) bs) seen s i
  | Lookup l _ _ (Some r) :: t =>
      (l, visible m (r::seen) s i) :: snapshots t m (r::seen) s i
  | (Call l _ _ | Lookup l _ _ None | Cut l | Finish l) :: t =>
      (l, visible m seen s i) :: snapshots t m seen s i
  end.

Theorem each_prefix h p m seen s i :
  valid p m h = true -> registered p seen -> pristine m seen -> i < width ->
  snapshots h m seen s i = run h m (address s i).
Proof.
  revert p m seen. induction h as [|e t IH]; intros p m seen V R P I; [reflexivity|].
  destruct e as [l id k|l id k [r|]|id k r a bs|id k r a bs|l|l];
    cbn [snapshots run]; try rewrite (visible_exact _ _ _ _ P I).
  - simpl in V. apply andb_true_iff in V as [_ T].
    f_equal. exact (IH _ _ _ T Logic.I P I).
  - apply lookup_binding in V as [_ [_ [_ T]]].
    assert (W : pristine m (r::seen)).
    { intros b j N J. apply P; auto. intro A. apply N. now right. }
    rewrite (visible_exact _ _ _ _ W I). f_equal.
    apply (IH (Live id k r)); auto. now left.
  - apply miss_revokes in V as [_ T]. f_equal. exact (IH _ _ _ T Logic.I P I).
  - apply read_source in V as [_ [_ [_ T]]]. exact (IH _ _ _ T R P I).
  - apply write_bound in V as [-> [_ [B T]]]. apply (IH (Live id k r)); auto.
    now apply save_preserves_pristine.
  - f_equal. exact (IH _ _ _ V R P I).
  - destruct t; [reflexivity|discriminate].
Qed.

(* A later overwrite cannot repair an earlier visible difference. *)
Theorem barrier_separates m s a bs i label id k t u :
  Effects.write m (address s a) bs i <> m i ->
  run (Save id k s a bs :: Cut label :: t) m i <>
  run (Cut label :: u) m i.
Proof. simpl. congruence. Qed.

Theorem lookup_separates m s a bs i label id k r t u :
  Effects.write m (address s a) bs i <> m i ->
  run (Save id k s a bs :: Call label id k :: Lookup label id k r :: t) m i <>
  run (Call label id k :: Lookup label id k r :: u) m i.
Proof. simpl. congruence. Qed.

(* Only admitted histories enter the two covers. Each input has its own
   lists of active histories. No single-candidate shortcut is used. *)
Variable g : grant.
Definition history := {h : list operation | licensed g h = true}.
Definition view (x : history) := proj1_sig x.
Definition pair_dec (x y : nat * nat) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition trace_eq (x y : list (nat * nat)) :=
  if list_eq_dec pair_dec x y then true else false.
Definition snapshot (x : history) a :=
  snapshots (view x) entry [] (a / width) (a mod width).

Theorem snapshot_fold x a : a < slots * width ->
  snapshot x a = folded (view x) a.
Proof.
  intro B. assert (W : width <> 0) by (intros ->; lia).
  assert (R : a mod width < width) by (apply Nat.mod_upper_bound; auto).
  assert (V : valid Revoked entry (view x) = true).
  { exact (proj2 (proj1 (andb_true_iff _ _) (proj2_sig x))). }
  assert (P : pristine entry []) by (intros s i _ _; reflexivity).
  unfold snapshot. rewrite (each_prefix _ _ _ _ _ _ V Logic.I P R), every_map_barrier.
  unfold address. rewrite Nat.mul_comm, <- (Nat.div_mod a width W). reflexivity.
Qed.

Definition same (x y : history) :=
  forallb (fun i => trace_eq (snapshot x i) (snapshot y i))
          (seq 0 (slots * width)).
Definition agrees (x y : history) :=
  forall i, i < slots * width -> run (view x) entry i = run (view y) entry i.

(* Agreement on the union of recorded logical slots and equal labels is
   sufficient for pointwise equality on the entire physical map. *)
Definition sparse (x y : history) :=
  labels (view x) = labels (view y) /\
  forall s i, s < slots -> i < width ->
    recorded s (view x) \/ recorded s (view y) ->
    run (view x) entry (address s i) = run (view y) entry (address s i).

Lemma recorded_dec s h : {recorded s h}+{~ recorded s h}.
Proof.
  induction h as [|e t [Y|N]].
  - right. intros (? & ? & ? & F). contradiction.
  - left. destruct Y as (l & id & k & Y). exists l,id,k. now right.
  - destruct e as [|l id k [r|]| | | |];
      try (right; intros (b & m & j & [E|T]); [discriminate|apply N; now exists b,m,j]).
    destruct (Nat.eq_dec r s) as [->|D].
    + left. exists l,id,k. now left.
    + right. intros (b & m & j & [E|T]); [congruence|apply N; now exists b,m,j].
Qed.

Theorem sparse_sound x y : sparse x y -> agrees x y.
Proof.
  intros [L S] a B. assert (W : width <> 0) by (intros ->; lia).
  assert (R : a mod width < width) by (apply Nat.mod_upper_bound; auto).
  assert (Q : a / width < slots).
  { apply Nat.Div0.div_lt_upper_bound. now rewrite Nat.mul_comm. }
  assert (A : a = address (a / width) (a mod width)).
  { unfold address. rewrite Nat.mul_comm. now apply Nat.div_mod. }
  rewrite A. destruct (recorded_dec (a / width) (view x)) as [X|X]; [apply S; auto|].
  destruct (recorded_dec (a / width) (view y)) as [Y|Y]; [apply S; auto|].
  assert (V : forall z : history, valid Revoked entry (view z) = true).
  { intros [h H]. change (valid Revoked entry h = true).
    exact (proj2 (proj1 (andb_true_iff _ _) H)). }
  rewrite (untouched _ _ _ _ _ R (V x) Logic.I X).
  rewrite (untouched _ _ _ _ _ R (V y) Logic.I Y). now rewrite L.
Qed.

Lemma visible_labels h m i : map fst (run h m i) = labels h.
Proof.
  revert m. induction h as [|e t IH]; intro m; [reflexivity|].
  destruct e; simpl; now rewrite IH.
Qed.

Theorem sparse_iff x y : 0 < slots * width ->
  sparse x y <-> agrees x y.
Proof.
  intros P. split; [apply sparse_sound|].
  intro A. split.
  - rewrite <- (visible_labels (view x) entry 0), <- (visible_labels (view y) entry 0).
    now rewrite (A 0 P).
  - intros s i S I _. apply A. unfold address.
    pose proof (Nat.mul_le_mono_r _ _ width S) as B. simpl in B. lia.
Qed.

Lemma same_iff x y : same x y = true <-> agrees x y.
Proof.
  unfold same, agrees. rewrite forallb_forall. split.
  - intros H i I. assert (M : In i (seq 0 (slots * width))) by (apply in_seq; lia).
    specialize (H i M).
    unfold trace_eq in H. rewrite !snapshot_fold, !every_map_barrier in H by assumption.
    destruct (list_eq_dec _ _ _) in H; congruence.
  - intros H i I. apply in_seq in I. unfold trace_eq.
    rewrite !snapshot_fold, !every_map_barrier, H by lia.
    destruct (list_eq_dec _ _ _); congruence.
Qed.

Definition inclusion xs ys :=
  forall x, In x xs -> exists y, In y ys /\ agrees x y.
Definition refutation xs ys :=
  exists x, In x xs /\ forall y, In y ys -> ~ agrees x y.

Lemma inclusion_iff xs ys :
  Effects.covered history same xs ys <-> inclusion xs ys.
Proof.
  unfold Effects.covered, inclusion. split; intros H x X;
    destruct (H x X) as [y [Y A]]; exists y; split; auto; now apply same_iff.
Qed.

Lemma refutation_iff xs ys :
  Effects.witness history same xs ys <-> refutation xs ys.
Proof.
  unfold Effects.witness, refutation. split.
  - intros [x [X H]]. exists x. split; auto.
    intros y Y A. apply same_iff in A. rewrite (H y Y) in A. discriminate.
  - intros [x [X H]]. exists x. split; auto.
    intros y Y. destruct (same x y) eqn:E; auto.
    exfalso. apply (H y Y). now apply same_iff.
Qed.

Theorem equivalent_iff xs ys :
  negb (Effects.different history same xs ys) = true <->
  inclusion xs ys /\ inclusion ys xs.
Proof. now rewrite Effects.equivalent_iff, !inclusion_iff. Qed.

Theorem different_iff xs ys :
  Effects.different history same xs ys = true <->
  refutation xs ys \/ refutation ys xs.
Proof. now rewrite Effects.different_iff, !refutation_iff. Qed.
End MapSemantics.

Print Assumptions reject_shared.
Print Assumptions read_source.
Print Assumptions write_bound.
Print Assumptions lookup_binding.
Print Assumptions miss_revokes.
Print Assumptions revoked_cannot_access.
Print Assumptions cannot_borrow_another_key.
Print Assumptions every_map_barrier.
Print Assumptions other_slot_unchanged.
Print Assumptions alias_iff.
Print Assumptions write_byte.
Print Assumptions view_update.
Print Assumptions untouched.
Print Assumptions save_preserves_pristine.
Print Assumptions each_prefix.
Print Assumptions snapshot_fold.
Print Assumptions sparse_sound.
Print Assumptions sparse_iff.
Print Assumptions barrier_separates.
Print Assumptions lookup_separates.
Print Assumptions equivalent_iff.
Print Assumptions different_iff.
