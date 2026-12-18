(** Concrete nonempty regions. Offsets are mathematical naturals after
    address resolution. An instance identifies backing storage and lifetime. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
Import ListNotations.

Inductive space :=
| Packet | ContextBytes | Stack | MapValue (map_id : nat)
| Register | Control | Metadata.

Record instance := Instance {
  kind : space;
  identity : nat;
  generation : nat
}.

Definition cell := (instance * nat)%type.
Definition memory := cell -> byte.

Record block := Bytes {
  owner : instance;
  offset : nat;
  first_byte : byte;
  remaining : list byte
}.

Definition space_dec (x y : space) : {x = y} + {x <> y}.
Proof. decide equality. apply Nat.eq_dec. Defined.
Definition instance_dec (x y : instance) : {x = y} + {x <> y}.
Proof. decide equality; auto using space_dec, Nat.eq_dec. Defined.
Definition block_dec (x y : block) : {x = y} + {x <> y}.
Proof.
  decide equality; auto using instance_dec, Nat.eq_dec, byte_eq_dec, list_eq_dec.
Defined.

Definition payload r := first_byte r :: remaining r.
Definition limit r := offset r + length (payload r).

Definition byte_at r (q : cell) :=
  if instance_dec (fst q) (owner r) then
    if offset r <=? snd q then nth_error (payload r) (snd q - offset r)
    else None
  else None.

Lemma byte_index r i :
  byte_at r (owner r, offset r + i) = nth_error (payload r) i.
Proof.
  unfold byte_at. simpl. destruct (instance_dec (owner r) (owner r)); [|contradiction].
  rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)). now replace (offset r + i - offset r) with i by lia.
Qed.

Lemma byte_range r q :
  byte_at r q <> None <-> fst q = owner r /\ offset r <= snd q < limit r.
Proof.
  unfold byte_at, limit. destruct (instance_dec (fst q) (owner r)); [|tauto].
  destruct (offset r <=? snd q) eqn:B.
  - apply Nat.leb_le in B. rewrite nth_error_Some. intuition lia.
  - apply Nat.leb_gt in B. intuition lia.
Qed.

Definition separate a b :=
  if instance_dec (owner a) (owner b) then
    (limit a <=? offset b) || (limit b <=? offset a)
  else true.

Definition disjoint a b :=
  forall q, byte_at a q <> None -> byte_at b q = None.

Lemma positive r : offset r < limit r.
Proof. unfold limit, payload. simpl. lia. Qed.

Theorem separate_spec a b : separate a b = true <-> disjoint a b.
Proof.
  unfold separate, disjoint. split.
  - intros S q A. apply byte_range in A.
    destruct (byte_at b q) eqn:B; [|reflexivity].
    assert (H : byte_at b q <> None) by congruence. apply byte_range in H.
    destruct (instance_dec (owner a) (owner b)); [|destruct A, H; congruence].
    rewrite orb_true_iff, !Nat.leb_le in S. lia.
  - intros D. destruct (instance_dec (owner a) (owner b)) as [E|N]; auto.
    rewrite orb_true_iff, !Nat.leb_le.
    pose proof (positive a). pose proof (positive b).
    destruct (Nat.le_gt_cases (limit a) (offset b)); [auto|].
    destruct (Nat.le_gt_cases (limit b) (offset a)); [auto|].
    exfalso. set (q := (owner a, Nat.max (offset a) (offset b))).
    assert (A : byte_at a q <> None) by (apply byte_range; unfold q; simpl; intuition lia).
    assert (B : byte_at b q <> None) by (apply byte_range; unfold q; simpl; intuition lia).
    exact (B (D q A)).
Qed.

Definition separated xs ys :=
  forallb (fun a => forallb (separate a) ys) xs.

Lemma separated_spec xs ys : separated xs ys = true <->
  forall a b, In a xs -> In b ys -> disjoint a b.
Proof.
  unfold separated. rewrite forallb_forall. split.
  - intros H a b A B. apply separate_spec. apply (proj1 (forallb_forall _ _) (H a A) b B).
  - intros H a A. apply forallb_forall. intros b B. now apply separate_spec, H.
Qed.

(** Reads check all recorded bytes in the pre-state. Writes commit in list
    order, so the last covering block supplies each updated byte. *)
Definition matches (rs : list block) (m : memory) :=
  forall r q b, In r rs -> byte_at r q = Some b -> m q = b.

Fixpoint effect (ws : list block) (q : cell) : option byte :=
  match ws with
  | [] => None
  | r :: tail => match effect tail q with
                 | Some b => Some b
                 | None => byte_at r q
                 end
  end.

Definition update ws (m : memory) (q : cell) :=
  match effect ws q with Some b => b | None => m q end.
Definition committed ws (m n : memory) := forall q, n q = update ws m q.

Lemma effect_origin ws q b : effect ws q = Some b ->
  exists r, In r ws /\ byte_at r q = Some b.
Proof.
  induction ws as [|r ws IH]; simpl; [discriminate|].
  destruct (effect ws q) eqn:E.
  - intro H. destruct (IH H) as [t [T B]]. exists t. auto.
  - intro H. exists r. auto.
Qed.

Lemma exclusive xs ys q : separated xs ys = true ->
  effect xs q = None \/ effect ys q = None.
Proof.
  intros D. rewrite separated_spec in D.
  destruct (effect xs q) eqn:X, (effect ys q) eqn:Y; auto.
  destruct (effect_origin _ _ _ X) as [a [A Ha]].
  destruct (effect_origin _ _ _ Y) as [b' [B Hb]].
  pose proof (D a b' A B q ltac:(congruence)). congruence.
Qed.

Lemma reads_frame rs ws m n :
  separated ws rs = true -> committed ws m n ->
  (matches rs m <-> matches rs n).
Proof.
  intros D C. rewrite separated_spec in D.
  assert (F : forall r q b, In r rs -> byte_at r q = Some b -> n q = m q).
  { intros r q b R B. rewrite C. unfold update.
    destruct (effect ws q) eqn:E; auto.
    destruct (effect_origin _ _ _ E) as [a [A H]].
    pose proof (D a r A R q ltac:(congruence)). congruence. }
  split; intros H r q b R B.
  - rewrite (F r q b R B). eauto.
  - rewrite <- (F r q b R B). eauto.
Qed.

Theorem write_diamond xs ys m n f :
  separated xs ys = true -> committed xs m n -> committed ys n f ->
  committed xs (update ys m) f.
Proof.
  intros D X Y q. rewrite Y. unfold update at 1. rewrite X.
  unfold update. destruct (exclusive xs ys q D) as [E|E]; rewrite E; reflexivity.
Qed.

Fixpoint check_bytes (m : memory) o i (bs : list byte) :=
  match bs with
  | [] => true
  | b :: tail =>
      if byte_eq_dec (m (o,i)) b then check_bytes m o (S i) tail else false
  end.

Lemma check_bytes_spec m o i bs :
  check_bytes m o i bs = true <->
  forall j b, nth_error bs j = Some b -> m (o, i + j) = b.
Proof.
  revert i. induction bs as [|a bs IH]; intros i; simpl.
  - split; [intros H [] b B; discriminate|auto].
  - destruct (byte_eq_dec (m (o,i)) a) as [E|N].
    + rewrite IH. split.
      * intros H [|j] b B; simpl in B.
        -- rewrite Nat.add_0_r. congruence.
        -- rewrite Nat.add_succ_r. exact (H j b B).
      * intros H j b B. specialize (H (S j) b B). now rewrite Nat.add_succ_r in H.
    + split; [discriminate|]. intro H. specialize (H 0 a eq_refl).
      rewrite Nat.add_0_r in H. contradiction.
Qed.

Definition check_reads rs m :=
  forallb (fun r => check_bytes m (owner r) (offset r) (payload r)) rs.

Theorem check_reads_spec rs m : check_reads rs m = true <-> matches rs m.
Proof.
  unfold check_reads. rewrite forallb_forall. split.
  - intros H r [o i] b R B. specialize (H r R). rewrite check_bytes_spec in H.
    unfold byte_at in B. simpl in B.
    destruct (instance_dec o (owner r)) as [->|N]; [|discriminate].
    destruct (offset r <=? i) eqn:L; [|discriminate].
    apply Nat.leb_le in L. specialize (H _ _ B).
    now replace (offset r + (i - offset r)) with i in H by lia.
  - intros H r R. apply check_bytes_spec. intros j b B.
    apply (H r _ _ R). now rewrite byte_index.
Qed.
