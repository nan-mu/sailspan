(** A point in X includes all inputs, private choices and the environment
    of this prefix. No functionality of the continuation is required. *)
From Stdlib Require Import List PeanoNat Bool Lia.
Import ListNotations.
Set Implicit Arguments.

Section Dispatch.
Context {X : Type}.
Variable G : X -> Prop.
Variable pc cpu : X -> nat.
Variable directory : list nat.

Definition guard (d : nat) (x : X) := G x /\ pc x = d.
Definition residual (seen : list nat) (x : X) := G x /\ ~ In (pc x) seen.

Lemma split_one seen d x :
  residual seen x <->
    (residual seen x /\ pc x = d) \/ residual (d::seen) x.
Proof.
  unfold residual. simpl. destruct (Nat.eq_dec (pc x) d); intuition congruence.
Qed.

Lemma disjoint_targets a b x : guard a x -> guard b x -> a = b.
Proof. unfold guard. intuition congruence. Qed.

Lemma fresh_guard seen d x :
  ~ In d seen ->
  (guard d x <-> residual seen x /\ pc x = d).
Proof. unfold guard, residual. intuition congruence. Qed.

Definition feasible (d : nat) :=
  In d directory /\ exists x, guard d x.

(** A model picker can fail to decide. A positive emptiness answer must
    exclude even destinations that are outside the linked directory. *)
Variable pick : list nat -> option nat.
Variable closed : list nat -> bool.

Fixpoint scan (slots : nat) (seen : list nat) : list nat :=
  match slots with
  | 0 => seen
  | S k =>
      match pick seen with
      | None => seen
      | Some d =>
          if closed (d::seen) then d::seen
          else match k with
               | 0 => seen
               | S _ => scan k (d::seen)
               end
      end
  end.

Definition cost seen := length seen + if closed seen then 0 else 1.

Lemma scan_quota slots seen :
  cost (scan slots seen) <= length seen + Nat.max 1 slots.
Proof.
  revert seen. induction slots as [|k IH]; intros seen.
  - simpl. unfold cost. destruct (closed seen); lia.
  - cbn [scan]. destruct (pick seen) as [d|] eqn:H.
    + destruct (closed (d::seen)) eqn:C.
      * unfold cost. rewrite C. simpl. lia.
      * destruct k as [|k].
        -- unfold cost. destruct (closed seen); lia.
        -- specialize (IH (d::seen)). simpl length in IH. lia.
    + unfold cost. destruct (closed seen); lia.
Qed.

Hypothesis valid_pick :
  forall seen d, pick seen = Some d -> ~In d seen /\ feasible d.

Lemma scan_valid slots seen :
  NoDup seen -> Forall feasible seen ->
  NoDup (scan slots seen) /\ Forall feasible (scan slots seen).
Proof.
  revert seen. induction slots as [|k IH]; intros seen N F; [auto|].
  cbn [scan]. destruct (pick seen) as [d|] eqn:P; [|auto].
  destruct (@valid_pick seen d P) as [A B].
  destruct (closed (d::seen)); [split; constructor; auto|].
  destruct k; [auto|apply IH; constructor; auto].
Qed.

(** Completeness needs successful target selection and closure, plus a
    finite cover of reachable addresses. It needs no enumeration of X. *)
Hypothesis find_all :
  forall seen x, residual seen x -> exists d, pick seen = Some d.
Hypothesis prove_empty :
  forall seen, (forall x, ~residual seen x) -> closed seen = true.

Lemma full_is_closed cover seen :
  (forall d, feasible d -> In d cover) ->
  NoDup seen -> Forall feasible seen ->
  length cover <= length seen ->
  closed seen = true.
Proof.
  intros H N F L. apply prove_empty. intros x R.
  destruct (@find_all seen x R) as [d P].
  destruct (@valid_pick seen d P) as [A B].
  assert (incl (d::seen) cover).
  { intros v V. apply H. destruct V as [<-|V]; auto.
    rewrite Forall_forall in F. auto. }
  pose proof (NoDup_incl_length (NoDup_cons d A N) H0). simpl in *. lia.
Qed.

Theorem scan_complete slots cover seen :
  (forall d, feasible d -> In d cover) ->
  NoDup seen -> Forall feasible seen ->
  length cover <= length seen + slots ->
  closed (scan slots seen) = true.
Proof.
  intros H. revert seen. induction slots as [|k IH]; intros seen N F L.
  - apply (@full_is_closed cover seen H N F). lia.
  - cbn [scan]. destruct (pick seen) as [d|] eqn:P.
    + destruct (@valid_pick seen d P) as [A B].
      assert (Nd : NoDup (d::seen)) by (constructor; auto).
      assert (Fd : Forall feasible (d::seen)) by (constructor; auto).
      destruct (closed (d::seen)) eqn:C; [exact C|].
      destruct k.
      * pose proof (@full_is_closed cover (d::seen) H Nd Fd ltac:(simpl; lia)). congruence.
      * apply IH; auto. simpl. lia.
    + apply prove_empty. intros x R. destruct (@find_all seen x R). congruence.
Qed.

Variable agreed : nat -> bool.
Hypothesis agreement : forall d x, agreed d = true -> guard d x -> cpu x = d.
Hypothesis sound_close : forall seen, closed seen = true -> forall x, ~residual seen x.

Definition ready seen d x := In d seen /\ agreed d = true /\ guard d x.
Definition pending seen x :=
  (closed seen = false /\ residual seen x) \/
  (In (pc x) seen /\ agreed (pc x) = false /\ G x).

Theorem partition seen x :
  (G x <-> (exists d, ready seen d x) \/ pending seen x) /\
  ((exists d, ready seen d x) -> ~pending seen x).
Proof.
  unfold pending, ready, guard, residual. split.
  - split.
    + intros H. destruct (in_dec Nat.eq_dec (pc x) seen) as [I|I].
      * destruct (agreed (pc x)) eqn:E.
        -- left. exists (pc x). auto.
        -- right; right. auto.
      * right; left. destruct (closed seen) eqn:C; auto.
        exfalso. apply (@sound_close seen C x). split; auto.
    + intros [[d D]|R]; tauto.
  - intros [d [I [E [H <-]]]]. intuition congruence.
Qed.

Theorem outside_kept slots x :
  G x -> ~In (pc x) directory -> pending (scan slots []) x.
Proof.
  intros Gx H.
  destruct (scan_valid slots (NoDup_nil _) (Forall_nil _)) as [_ F].
  destruct (proj1 (proj1 (partition (scan slots []) x)) Gx) as [[d [D [_ [_ E]]]]|P]; [|exact P].
  rewrite E in H. exfalso. apply H. rewrite Forall_forall in F.
  exact (proj1 (F d D)).
Qed.

Context {Y : Type}.
Variable step : X -> nat -> nat -> Y -> Prop.
Definition native x y := G x /\ step x (pc x) (cpu x) y.
Definition emitted seen x y :=
  exists d, ready seen d x /\ step x d d y.

Theorem dispatch_sound seen x y : emitted seen x y -> native x y.
Proof.
  intros [d [[_ [A H]] S]]. unfold native.
  rewrite (@agreement d x A H), (proj2 H). exact (conj (proj1 H) S).
Qed.

Theorem dispatch_accounted seen x y :
  native x y -> emitted seen x y \/ pending seen x.
Proof.
  intros [H S]. destruct (proj1 (proj1 (partition seen x)) H) as [[d R]|P].
  - left. exists d. split; [exact R|]. destruct R as [_ [A B]].
    rewrite (@agreement d x A B), (proj2 B) in S. exact S.
  - now right.
Qed.

Corollary dispatch_exact seen x :
  ~pending seen x -> forall y, (emitted seen x y <-> native x y).
Proof.
  intros N y. split; [apply dispatch_sound|].
  intros H. destruct (dispatch_accounted seen H); tauto.
Qed.
End Dispatch.
