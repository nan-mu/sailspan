From Stdlib Require Import List.
From Sailspan.Local Require Import Expressions Machine LocalCompiler.
Import ListNotations.
Set Implicit Arguments.

(* A segment can omit irrelevant operands, but it may never replace the
   state of this visit by the state used for precomputation. *)
Section Support.
  Context {K V E T : Type}.
  Variable eqK : forall k l : K, {k = l} + {k <> l}.
  Local Abbreviation C := (command K V E T).
  Local Abbreviation S := (K -> V).

  Definition same (s t : S) (ks : list K) :=
    forall k, In k ks -> s k = t k.

  Lemma same_app s t a b :
    same s t (a ++ b) -> same s t a /\ same s t b.
  Proof. intro H. split; intros k Hk; apply H, in_or_app; auto. Qed.

  Lemma equal_evaluation s t {A} (e : term K V A) :
    same s t (uses e) -> eval s e = eval t e.
  Proof.
    induction e; intro H; simpl; [reflexivity|apply H; now left|].
    apply same_app in H as [Ha Hb]. now rewrite (IHe1 Ha), (IHe2 Hb).
  Qed.

  (* An independent record of the locations modified on this concrete
     execution. Even a same-value write appears in the list. *)
  Fixpoint writes (c : C) (s : S) : list K :=
    match c with
    | Finish _ => []
    | Assign k rhs d => k :: writes d (write eqK s k (eval s rhs))
    | Observe _ d => writes d s
    | Decide b l r => if eval s b then writes l s else writes r s
    end.

  Theorem frame_rule (c : C) (s : S) k :
    ~ In k (writes c s) -> after (execute eqK c s) k = s k.
  Proof.
    revert s. induction c; intros s H; simpl in *.
    - reflexivity.
    - rewrite IHc by tauto. unfold write. destruct (eqK k0 k); tauto.
    - apply IHc, H.
    - destruct (eval s test); auto.
  Qed.

  Definition observations (c : C) (s : S) :=
    (events (execute eqK c s), destination (execute eqK c s)).

  Theorem segment_support (c : C) (s t : S) :
    same s t (reads eqK c) ->
    observations c s = observations c t /\
    writes c s = writes c t /\
    forall k, In k (writes c s) ->
              after (execute eqK c s) k = after (execute eqK c t) k.
  Proof.
    revert s t. induction c; intros s t H; unfold observations in *; simpl in *.
    - rewrite (equal_evaluation _ H). now repeat split.
    - apply same_app in H as [He Htail].
      rewrite <- (equal_evaluation _ He).
      set (v := eval s rhs).
      pose proof (IHc (write eqK s k v) (write eqK t k v)) as IH.
      assert (A : same (write eqK s k v) (write eqK t k v) (reads eqK c)).
      { intros l Hl. unfold write. destruct (eqK k l) as [->|Hne]; [reflexivity|].
        apply Htail, in_in_remove; auto. }
      specialize (IH A) as [O [W F]]. split; [exact O|].
      split; [now rewrite W|]. intros l Hl.
      destruct (in_dec eqK l (writes c (write eqK s k v))) as [Hin|Hout].
      + apply F, Hin.
      + destruct Hl as [->|Hin]; [|contradiction].
        rewrite !frame_rule; [|now rewrite <- W|assumption].
        unfold write. destruct (eqK l l); congruence.
    - apply same_app in H as [Ha Hr]. rewrite (equal_evaluation _ Ha).
      destruct (IHc s t Hr) as [O W]. inversion O. auto.
    - apply same_app in H as [Hb H]. apply same_app in H as [Hy Hn].
      rewrite (equal_evaluation _ Hb). destruct (eval t test); auto.
  Qed.

  Local Abbreviation D := (direction K V E T).
  Definition locations input (ds : list D) :=
    map (fun d => map fst (changes d)) (filter (enabled input) ds).

  Lemma saved_locations input ds k v :
    locations input (map (save k v) ds) =
    map (cons k) (locations input ds).
  Proof.
    unfold locations, enabled. induction ds as [|d ds IH]; [reflexivity|].
    simpl. unfold save in *. simpl. destruct (eval input (guard d)); simpl; now rewrite IH.
  Qed.

  Lemma emitted_locations input ds e :
    locations input (map (emit e) ds) = locations input ds.
  Proof.
    unfold locations, enabled. induction ds as [|d ds IH]; [reflexivity|].
    simpl. unfold emit in *. simpl. destruct (eval input (guard d)); simpl; now rewrite IH.
  Qed.

  Lemma guarded_locations input ds b :
    locations input (map (require b) ds) =
      if eval input b then locations input ds else [].
  Proof.
    unfold locations, enabled. induction ds as [|d ds IH].
    - destruct (eval input b); reflexivity.
    - simpl. unfold require in *. simpl. destruct (eval input b); simpl in *.
      + destruct (eval input (guard d)); simpl; now rewrite IH.
      + exact IH.
  Qed.

  Lemma locations_app input a b :
    locations input (a ++ b) = locations input a ++ locations input b.
  Proof. unfold locations. now rewrite filter_app, map_app. Qed.

  Theorem changed_locations c input m s :
    agrees input m s (reads eqK c) ->
    locations input (compile eqK c m) = [writes c s].
  Proof.
    revert m s. induction c; intros m s H; simpl in *.
    - reflexivity.
    - rewrite saved_locations, (IHc _ _ (agree_write eqK k rhs _ H)).
      reflexivity.
    - apply agree_app in H as [_ Hr]. rewrite emitted_locations. now apply (IHc _ s).
    - apply agree_app in H as [Hb Hr]. apply agree_app in Hr as [Hy Hn].
      rewrite locations_app, !guarded_locations. simpl.
      rewrite (plug_correct _ Hb), (IHc1 m s Hy), (IHc2 m s Hn).
      now destruct (eval s test).
  Qed.

  Corollary prepared_writes c p s :
    fits p s (reads eqK c) ->
    locations s (prepare eqK c p) = [writes c s].
  Proof. intro H. apply changed_locations, specialize_correct, H. Qed.
End Support.
