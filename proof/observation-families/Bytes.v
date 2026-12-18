From Stdlib Require Import List Bool Arith.PeanoNat Lia Strings.Byte.
From Families Require Import Families Segments.
Import ListNotations.
Set Implicit Arguments.

(* One finite, exclusive object per logical key. Permissions are immutable.
   A fault freezes that key and reports its committed prefix. *)
Record bank := Bank { data : list byte; failed : bool }.
Definition memory := nat -> bank.
Definition access := nat -> bool.
Inductive command :=
| Store (pos : nat) (bs : list byte)
| Load (pos : nat)
| Mark (label : nat)
| Conditional (gate pos : nat) (bs : list byte).
Record op := At { key : nat; cmd : command }.
Inductive observation :=
| Sample (k pos : nat) (b : byte)
| Snapshot (k label : nat) (bs : list byte)
| Fault (k pos : nat) (committed : list byte).

(* An atomic update checks the whole interval once. The value formula
   uses a slice of the old object, independently of single-byte steps. *)
Definition overwrite (pos : nat) (bs old : list byte) :=
  firstn pos old ++ bs ++ skipn (pos + length bs) old.

Definition effect (e : access) (a : op) (s : memory) : option observation * bank :=
  let k := key a in
  let old := s k in
  let xs := data old in
  let fault := fun p => (Some (Fault k p xs), Bank xs true) in
  let store := fun p bs =>
    if e k && (p + length bs <=? length xs)%nat
    then (None, Bank (overwrite p bs xs) false) else fault p in
  if failed old then (None, old) else
  match cmd a with
  | Store p bs => store p bs
  | Load p => match nth_error xs p with
              | Some b => (Some (Sample k p b), old)
              | None => fault p
              end
  | Mark l => (Some (Snapshot k l xs), old)
  | Conditional g p bs =>
      match data (s g) with
      | [] | x00 :: _ => (None, old)
      | _ => store p bs
      end
  end.

Definition put (s : memory) k b : memory :=
  fun j => if Nat.eqb j k then b else s j.

Definition transfer (e : access) : step op nat bank observation :=
  fun a s o t => o = fst (effect e a s) /\ t = put s (key a) (snd (effect e a s)).

Fixpoint execute (e : access) (xs : list op) (s : memory) :=
  match xs with
  | [] => ([], s)
  | a :: rest =>
      let r := effect e a s in
      let '(tr,t) := execute e rest (put s (key a) (snd r)) in
      (emit a (fst r) tr, t)
  end.

Lemma run_execute e xs s tr t :
  run (transfer e) xs s tr t <-> execute e xs s = (tr,t).
Proof.
  split.
  - intros R. induction R as [s|a xs s o u tr t [-> ->] R IH]; auto.
    cbn [execute]. now rewrite IH.
  - revert s tr t. induction xs as [|a xs IH]; intros s tr t H; cbn [execute] in H.
    + inversion H. constructor.
    + destruct (execute e xs _) as [rest u] eqn:E. inversion H; subst.
      econstructor; [split; reflexivity|]. now apply IH.
Qed.

Definition writes (a : op) k := Nat.eqb (key a) k.
Definition reads (a : op) k :=
  writes a k ||
    match cmd a with Conditional g _ _ => Nat.eqb g k | _ => false end.

Lemma effect_reads e a s u :
  (forall k, reads a k = true -> s k = u k) ->
  effect e a s = effect e a u.
Proof.
  intros H. assert (K : s (key a) = u (key a)).
  { apply H. unfold reads, writes. now rewrite Nat.eqb_refl. }
  unfold effect. rewrite K. destruct (cmd a) eqn:E; auto.
  rewrite (H gate); auto. unfold reads. now rewrite E, Nat.eqb_refl, orb_true_r.
Qed.

Theorem byte_footprints e : footprints (transfer e) reads writes.
Proof.
  intros a s o t [-> ->]. split.
  - intros c W. unfold put, writes in *. now rewrite Nat.eqb_sym, W.
  - intros u H. rewrite (effect_reads e a s u H).
    eexists. split; [split; reflexivity|].
    intros c W. unfold put, writes in *. now rewrite Nat.eqb_sym, W.
Qed.

Definition simple (a : op) :=
  match cmd a with Conditional _ _ _ => False | _ => True end.

Lemma by_key e xs :
  Forall simple xs -> Forall (local_step (transfer e) key (fun k => k)) xs.
Proof.
  intros H. apply (local_from_footprints (@byte_footprints e)).
  intros [k c] Hin j J. apply Forall_forall with (x:=At k c) in H; auto.
  unfold simple in H. unfold reads, writes in J. cbn [key cmd] in *.
  destruct c; try contradiction; rewrite orb_false_r, orb_diag in J;
    symmetry; now apply Nat.eqb_eq.
Qed.

Definition same (s t : memory) := forall k, s k = t k.
Definition valid (e : access) k p (bs : list byte) (s : memory) :=
  e k = true /\ failed (s k) = false /\ p + length bs <= length (data (s k)).
Definition updated k p bs (s t : memory) :=
  t k = Bank (overwrite p bs (data (s k))) false /\
  forall j, j <> k -> t j = s j.

Fixpoint scatter k p (bs : list byte) :=
  match bs with
  | [] => []
  | b :: tail => At k (Store p [b]) :: scatter k (S p) tail
  end.

Lemma overwrite_empty p xs :
  p <= length xs -> overwrite p [] xs = xs.
Proof. intros _. unfold overwrite. rewrite Nat.add_0_r. apply firstn_skipn. Qed.

Lemma overwrite_cons p b bs xs :
  p + S (length bs) <= length xs ->
  overwrite (S p) bs (overwrite p [b] xs) = overwrite p (b :: bs) xs.
Proof.
  revert p. induction xs as [|x xs IH]; intros [|p] H; cbn in H; try lia.
  - reflexivity.
  - unfold overwrite in *. cbn. f_equal. apply IH. lia.
Qed.

Lemma overwrite_length p bs xs :
  p + length bs <= length xs -> length (overwrite p bs xs) = length xs.
Proof.
  intros H. unfold overwrite. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma atomic e k p bs s : valid e k p bs s ->
  exists t, run (transfer e) [At k (Store p bs)] s [] t /\ updated k p bs s t.
Proof.
  intros (W & F & B). apply Nat.leb_le in B.
  exists (put s k (Bank (overwrite p bs (data (s k))) false)).
  split.
  - apply run_execute. cbn [execute]. unfold effect. cbn [key cmd]. now rewrite F, W, B.
  - unfold updated, put. rewrite Nat.eqb_refl. split; auto.
    intros j N. now rewrite (proj2 (Nat.eqb_neq _ _) N).
Qed.

Lemma scattered e k p bs s : valid e k p bs s ->
  exists t, run (transfer e) (scatter k p bs) s [] t /\ updated k p bs s t.
Proof.
  revert p s. induction bs as [|b bs IH]; intros p s (W & F & B); cbn in B.
  - exists s. split; [constructor|]. split; auto. rewrite overwrite_empty by lia.
    destruct (s k). cbn in *. now subst.
  - destruct (@atomic e k p [b] s) as (u & R & K & J).
    { unfold valid. cbn. intuition lia. }
    destruct (IH (S p) u) as (t & R' & K' & J').
    { unfold valid. rewrite K. cbn [data failed]. rewrite overwrite_length; cbn; intuition lia. }
    exists t. split.
    + change (run (transfer e) ([At k (Store p [b])] ++ scatter k (S p) bs) s [] t).
      apply run_app. exists [], [], u. auto.
    + split.
      * rewrite K', K. cbn [data]. now rewrite overwrite_cons.
      * intros j N. now rewrite J', J.
Qed.

Lemma overwrite_tail_first p b bs xs :
  p + S (length bs) <= length xs ->
  overwrite p [b] (overwrite (S p) bs xs) = overwrite p (b :: bs) xs.
Proof.
  revert p. induction xs as [|x xs IH]; intros [|p] H; cbn in H; try lia.
  - reflexivity.
  - unfold overwrite in *. cbn. f_equal. apply IH. lia.
Qed.

Lemma descending e k p bs s : valid e k p bs s ->
  exists t, run (transfer e) (rev (scatter k p bs)) s [] t /\ updated k p bs s t.
Proof.
  revert p s. induction bs as [|b bs IH]; intros p s V.
  - exact (scattered V).
  - destruct V as (W & F & B). cbn in B.
    destruct (IH (S p) s) as (u & R & K & J).
    { unfold valid. intuition lia. }
    destruct (@atomic e k p [b] u) as (t & R' & K' & J').
    { unfold valid. rewrite K. cbn [data failed]. rewrite overwrite_length; cbn; intuition lia. }
    exists t. split.
    + cbn [scatter rev]. apply run_app. exists [], [], u. auto.
    + split.
      * rewrite K', K. cbn [data]. now rewrite overwrite_tail_first.
      * intros j N. now rewrite J', J.
Qed.

Inductive order := Whole | Forward | Backward.

Definition region w k p bs :=
  match w with
  | Whole => [At k (Store p bs)]
  | Forward => scatter k p bs
  | Backward => rev (scatter k p bs)
  end.

Lemma region_correct w e k p bs s : valid e k p bs s ->
  exists t, run (transfer e) (region w k p bs) s [] t /\ updated k p bs s t.
Proof. destruct w; [apply atomic|apply scattered|apply descending]. Qed.

Theorem width_change e k p bs i w w' :
  segment (transfer e) (transfer e) key i
    (fun s u => same s u /\ valid e k p bs s) same
    (region w k p bs) (region w' k p bs).
Proof.
  apply silent with (spec:=updated k p bs).
  - intros s u [_ V] tr t R. destruct (region_correct w V) as (v & X & U).
    apply run_execute in R, X. rewrite X in R. inversion R; subst; auto.
  - intros s u [E V] t [K J].
    assert (Vu : valid e k p bs u) by (unfold valid; rewrite <- E; exact V).
    destruct (region_correct w' Vu) as (v & X & K' & J').
    exists v. split; auto. intros j. destruct (Nat.eq_dec j k) as [->|N].
    + now rewrite K, K', E.
    + now rewrite J, J', E.
Qed.

Lemma same_action e i a :
  segment (transfer e) (transfer e) key i same same [a] [a].
Proof.
  apply synchronize; auto. intros s u H o t [-> ->].
  rewrite (effect_reads e a s u) by auto.
  eexists. split; [split; reflexivity|].
  intros j. unfold put. now rewrite H.
Qed.

Theorem width_at_cut e k p bs label w w' :
  segment (transfer e) (transfer e) key k
    (fun s u => same s u /\ valid e k p bs s) same
    (region w k p bs ++ [At k (Mark label)])
    (region w' k p bs ++ [At k (Mark label)]).
Proof. eapply compose; [apply width_change|apply same_action]. Qed.

(* A direct consequence for different keys, including loads, marks and
   object-local faults. Conditional accesses require an explicit grouping. *)
Theorem distinct_keys e a b s logs last :
  simple a -> simple b -> key a <> key b ->
  (joint (transfer e) key [a;b] s logs last <->
   joint (transfer e) key [b;a] s logs last).
Proof.
  intros A B N.
  assert (H : forall i, select key i [a;b] = select key i [b;a]).
  { intros i. cbn [select filter]. destruct (Nat.eqb (key a) i) eqn:X,
      (Nat.eqb (key b) i) eqn:Y; auto.
    apply Nat.eqb_eq in X, Y. congruence. }
  assert (L : Forall simple [a;b]) by auto using Forall.
  assert (R : Forall simple [b;a]) by auto using Forall.
  rewrite (factor s logs last (by_key e L)), (factor s logs last (by_key e R)).
  split; intros F i; [rewrite <- H|rewrite H]; apply F.
Qed.

(* A load can itself be the cut. A read of the first byte cannot see
   whether the tail of this same object's update has already committed. *)
Lemma at_front p b bs xs :
  p <= length xs -> nth_error (overwrite p (b :: bs) xs) p = Some b.
Proof.
  revert p. induction xs as [|x xs IH]; intros [|p] H; cbn in H; try lia;
    try reflexivity. unfold overwrite in *. cbn. apply IH. lia.
Qed.

Lemma store_load e k p b bs s : valid e k p (b :: bs) s ->
  exists t, run (transfer e) [At k (Store p (b :: bs)); At k (Load p)] s
    [(At k (Load p), Sample k p b)] t /\ updated k p (b :: bs) s t.
Proof.
  intros V. destruct (atomic V) as (u & R & K & J).
  exists (put u k (u k)). split.
  - change (run (transfer e) ([At k (Store p (b :: bs))] ++ [At k (Load p)]) s
      [(At k (Load p), Sample k p b)] (put u k (u k))).
    apply run_app. exists [], [(At k (Load p), Sample k p b)], u.
    split; auto. split; [|reflexivity]. apply run_execute. cbn [execute].
    unfold effect. cbn [key cmd]. rewrite K. cbn [data failed].
    destruct V as (_ & _ & B). rewrite at_front by lia. reflexivity.
  - unfold updated, put. rewrite Nat.eqb_refl. split; auto.
    intros j N. rewrite (proj2 (Nat.eqb_neq _ _) N). auto.
Qed.

Definition around_read (early : bool) k p b bs :=
  if early then [At k (Store p (b :: bs)); At k (Load p)]
  else [At k (Store p [b]); At k (Load p)] ++ scatter k (S p) bs.

Lemma around_correct early e k p b bs s : valid e k p (b :: bs) s ->
  exists t, run (transfer e) (around_read early k p b bs) s
    [(At k (Load p), Sample k p b)] t /\ updated k p (b :: bs) s t.
Proof.
  destruct early; [apply store_load|]. intros (W & F & B). cbn in B.
  destruct (@store_load e k p b [] s) as (u & R & K & J).
  { unfold valid. cbn. intuition lia. }
  destruct (@scattered e k (S p) bs u) as (t & T & K' & J').
  { unfold valid. rewrite K. cbn [data failed]. rewrite overwrite_length; cbn; intuition lia. }
  exists t. split.
  - apply run_app. exists [(At k (Load p), Sample k p b)], [], u. auto.
  - split.
    + rewrite K', K. cbn [data]. now rewrite overwrite_cons.
    + intros j N. now rewrite J', J.
Qed.

Theorem move_tail e k p b bs early early' :
  segment (transfer e) (transfer e) key k
    (fun s u => same s u /\ valid e k p (b :: bs) s) same
    (around_read early k p b bs) (around_read early' k p b bs).
Proof.
  intros s u [E V] tr t R.
  assert (Vu : valid e k p (b :: bs) u) by (unfold valid; rewrite <- E; exact V).
  destruct (around_correct early V) as (v & L & K & J).
  destruct (around_correct early' Vu) as (v' & L' & K' & J').
  apply run_execute in R, L. rewrite L in R. inversion R; subst.
  eexists _, v'. split; [exact L'|]. split; auto.
  intros j. destruct (Nat.eq_dec j k) as [->|N].
  - now rewrite K, K', E.
  - now rewrite J, J', E.
Qed.
