From Stdlib Require Import List Bool.
From Sailspan.Local Require Import Expressions Machine.
Import ListNotations.
Set Implicit Arguments.

Section Compiler.
  Context {K V E T : Type}.
  Variable eqK : forall k l : K, {k = l} + {k <> l}.
  Local Abbreviation C := (command K V E T).
  Local Abbreviation D := (direction K V E T).
  Local Abbreviation U := (term K V).

  Definition save k (rhs : U V) (d : D) : D :=
    Arm (guard d) ((k,rhs) :: changes d) (visible d) (transfer d).

  Definition emit (a : U E) (d : D) : D :=
    Arm (guard d) (changes d) (a :: visible d) (transfer d).

  Definition require (b : U bool) (d : D) : D :=
    Arm (Apply (Apply (Literal andb) b) (guard d))
        (changes d) (visible d) (transfer d).

  (* Neither a concrete input nor a trace of execution is available here.
     The environment maps the value at the current point to its expression
     in terms of the original entry. *)
  Fixpoint compile (c : C) (m : K -> U V) : list D :=
    match c with
    | Finish t => [Arm (Literal true) [] [] (plug m t)]
    | Assign k rhs tail =>
        let v := plug m rhs in
        map (save k v) (compile tail (write eqK m k v))
    | Observe a tail => map (emit (plug m a)) (compile tail m)
    | Decide b yes no =>
        let test := plug m b in
        map (require test) (compile yes m) ++
        map (require (Apply (Literal negb) test)) (compile no m)
    end.

  Lemma save_correct ds input s k e :
    interpret eqK input s (map (save k e) ds) =
    interpret eqK input (write eqK s k (eval input e)) ds.
  Proof.
    induction ds as [|d ds IH]; [reflexivity|].
    unfold interpret in *. simpl. unfold enabled, save in *. simpl.
    destruct (eval input (guard d)); simpl; now rewrite IH.
  Qed.

  Lemma emit_correct ds input s e :
    interpret eqK input s (map (emit e) ds) =
    map (earlier (eval input e)) (interpret eqK input s ds).
  Proof.
    induction ds as [|d ds IH]; [reflexivity|].
    unfold interpret in *. simpl. unfold enabled, emit in *. simpl.
    destruct (eval input (guard d)); simpl; now rewrite IH.
  Qed.

  Lemma require_correct ds input s b :
    interpret eqK input s (map (require b) ds) =
    if eval input b then interpret eqK input s ds else [].
  Proof.
    induction ds as [|d ds IH].
    - destruct (eval input b); reflexivity.
    - unfold interpret, enabled in *. simpl.
      unfold require in *. simpl. destruct (eval input b); simpl in *.
      + destruct (eval input (guard d)); simpl; now rewrite IH.
      + exact IH.
  Qed.

  (* Generalized to intermediate points. Only inputs read before a write
     must agree. A singleton list expresses exactness and unique choice. *)
  Theorem compile_correct (c : C) input m s :
    agrees input m s (reads eqK c) ->
    interpret eqK input s (compile c m) = [execute eqK c s].
  Proof.
    revert m s. induction c; intros m s H; simpl in H |- *.
    - unfold interpret, enabled, meaning. simpl. now rewrite (plug_correct _ H).
    - pose proof H as Both. apply agree_app in Both as [Ha _].
      rewrite save_correct, (plug_correct _ Ha).
      apply IHc. now apply agree_write.
    - apply agree_app in H as [Ha Htail]. rewrite emit_correct, IHc by assumption.
      simpl. now rewrite (plug_correct _ Ha).
    - apply agree_app in H as [Hb Hr]. apply agree_app in Hr as [Hy Hn].
      rewrite interpret_app, !require_correct. simpl.
      rewrite (plug_correct _ Hb), IHc1, IHc2 by assumption.
      now destruct (eval s test).
  Qed.

  Definition prepare (c : C) p := compile c (specialize p).

  Theorem prepared_exact (c : C) p s :
    fits p s (reads eqK c) ->
    interpret eqK s s (prepare c p) = [execute eqK c s].
  Proof. intro H. apply compile_correct, specialize_correct, H. Qed.

  Theorem sound (c : C) p s y :
    fits p s (reads eqK c) ->
    In y (interpret eqK s s (prepare c p)) -> y = execute eqK c s.
  Proof. intro H. rewrite (prepared_exact c H). simpl. intros [->|[]]. reflexivity. Qed.

  Theorem complete (c : C) p s :
    fits p s (reads eqK c) ->
    In (execute eqK c s) (interpret eqK s s (prepare c p)).
  Proof. intro H. rewrite (prepared_exact c H). now left. Qed.

  Theorem exactly_one (c : C) p s :
    fits p s (reads eqK c) ->
    length (filter (enabled s) (prepare c p)) = 1.
  Proof.
    intro H. pose proof (f_equal (@length _) (prepared_exact c H)) as L.
    unfold interpret in L. now rewrite length_map in L.
  Qed.
End Compiler.
