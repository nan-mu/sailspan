(* Each mask fixes the whole native directory. Observation can contain all
   guards and enabled fields indexed by original references, including the
   history links. Only equality of this joint observation permits merging. *)
From Stdlib Require Import Arith List Bool Lia.
From Sailspan.commutation Require Import Choices.
Import ListNotations.

Definition chunk size k := seq (k * size) size.
Definition blocks size count := flat_map (chunk size) (seq 0 count).

Lemma consecutive size count : blocks size count = seq 0 (count * size).
Proof.
  unfold blocks. induction count as [|n IH]; [reflexivity|].
  rewrite seq_S, flat_map_app, IH, Nat.mul_succ_l, seq_app.
  simpl. now rewrite app_nil_r.
Qed.

Lemma disjoint size i j n :
  In n (chunk size i) -> In n (chunk size j) -> i = j.
Proof. unfold chunk. rewrite !in_seq. nia. Qed.

Definition count ws low := 2 ^ (bits ws - low).
Definition masks ws low := blocks (2 ^ low) (count ws low).

Theorem chunk_assignments ws low xs : low <= bits ws ->
  (In xs (map (unpack ws) (masks ws low)) <-> valuation ws xs).
Proof.
  intro L. unfold masks, count. rewrite consecutive, <- Nat.pow_add_r.
  rewrite Nat.sub_add by assumption. apply exact_assignments.
Qed.

Section Merge.
Context {Input Observation History : Type}.
Variable observe : Input -> list nat -> Observation.
Variable same : Observation -> Observation -> bool.
Hypothesis same_spec : forall a b, same a b = true <-> a = b.
Variable realizes : Observation -> History -> Prop.
Variable ws : list nat.
Variable x : Input.

Definition at_mask n := observe x (unpack ws n).
Definition represented reps n :=
  existsb (fun r => same (at_mask n) (at_mask r)) reps.
Definition residual domain reps :=
  exists n, In n domain /\ represented reps n = false.

Lemma residual_unsat domain reps :
  ~ residual domain reps <->
  forall n, In n domain -> exists r, In r reps /\ at_mask n = at_mask r.
Proof.
  split.
  - intros H n N. assert (Y : represented reps n = true).
    { destruct (represented reps n) eqn:E; auto. exfalso. apply H. now exists n. }
    unfold represented in Y. apply existsb_exists in Y as (r & R & E).
    exists r. split; [exact R | now apply same_spec].
  - intros H (n & N & B). destruct (H n N) as (r & R & E).
    assert (Y : represented reps n = true).
    { apply existsb_exists. exists r. split; [exact R | now apply same_spec]. }
    congruence.
Qed.

(* A chunk can close early using only an initial segment of the final
   representatives. Later additions cannot reopen a discharged residual. *)
Theorem prefix_covers low (prefix : nat -> list nat) reps :
  (forall k, k < count ws low -> incl (prefix k) reps) ->
  (forall k, k < count ws low -> ~ residual (chunk (2^low) k) (prefix k)) ->
  ~ residual (masks ws low) reps.
Proof.
  intros Sub H. apply residual_unsat. intros n N.
  apply in_flat_map in N as (k & K & N). apply in_seq in K.
  assert (B : k < count ws low) by lia.
  destruct (proj1 (residual_unsat _ _) (H k B) n N) as (r & R & E).
  exists r. split; [now apply (Sub k B) | exact E].
Qed.

Definition complete_classes reps :=
  forall v, valuation ws v -> exists r, In r reps /\ observe x v = at_mask r.

Theorem chunks_exact low reps : low <= bits ws ->
  ((forall k, k < count ws low -> ~ residual (chunk (2^low) k) reps) <->
   complete_classes reps).
Proof.
  intros L. split.
  - intros H v V.
    apply (chunk_assignments ws low v L) in V.
    apply in_map_iff in V as (n & <- & N).
    apply (proj1 (residual_unsat _ _) (prefix_covers low (fun _ => reps) reps
             (fun _ _ => incl_refl _) H) n N).
  - intros H k _. apply residual_unsat. intros n _. apply H. apply legal.
Qed.

Definition entire h :=
  exists v, valuation ws v /\ realizes (observe x v) h.
Definition compressed reps h :=
  exists r, In r reps /\ realizes (at_mask r) h.

Theorem histories_exact reps : complete_classes reps ->
  forall h, entire h <-> compressed reps h.
Proof.
  intros H h. split.
  - intros (v & V & P). destruct (H v V) as (r & R & E).
    exists r. split; [exact R | now rewrite <- E].
  - intros (r & _ & P). exists (unpack ws r). split; [apply legal | exact P].
Qed.

Theorem missing_class domain reps n :
  In n domain -> (forall r, In r reps -> at_mask n <> at_mask r) ->
  residual domain reps.
Proof.
  intros N H. exists n. split; [exact N|].
  destruct (represented reps n) eqn:E; auto.
  apply existsb_exists in E as (r & R & E).
  exfalso. apply (H r R). now apply same_spec.
Qed.
End Merge.

Section BothDirections.
Context {Input History Selection : Type}.
Variable joint : Selection -> Input -> History -> History -> Prop.
Definition covers (l r : History -> Prop) (j : History -> History -> Prop) :=
  forall h, l h -> exists p, r p /\ j h p.
Definition paired m x l r :=
  covers l r (joint m x) /\ covers r l (fun b a => joint m x a b).

(* The same global selection is used both ways and for every input.
   Realization and the joint test can require a complete terminal chain. *)
Theorem paired_exact m (l r l' r' : Input -> History -> Prop) :
  (forall x h, l x h <-> l' x h) ->
  (forall x h, r x h <-> r' x h) ->
  ((forall x, paired m x (l x) (r x)) <->
   (forall x, paired m x (l' x) (r' x))).
Proof.
  intros L R. unfold paired, covers. now setoid_rewrite L; setoid_rewrite R.
Qed.
End BothDirections.

(* A mandatory finish role has a selected edge. Every enabled peer history
   has just one finish, so all its present finish roles carry that same
   action. The optimization is inapplicable to a role outside the cover. *)
Section ActionIndex.
Context {Edge Action : Type}.
Variable incident : Edge -> Prop.
Variable selected : Edge -> bool.
Variable peer : Edge -> option Action.

Theorem mandatory_action x y :
  (exists e, incident e /\ selected e = true) ->
  (forall e, incident e -> selected e = true -> peer e = Some x) ->
  (forall e a, peer e = Some a -> a = y) ->
  x = y.
Proof.
  intros (e & I & S) M U. apply (U e). now apply M.
Qed.
End ActionIndex.

Print Assumptions consecutive.
Print Assumptions disjoint.
Print Assumptions chunk_assignments.
Print Assumptions residual_unsat.
Print Assumptions prefix_covers.
Print Assumptions chunks_exact.
Print Assumptions histories_exact.
Print Assumptions missing_class.
Print Assumptions paired_exact.
Print Assumptions mandatory_action.
