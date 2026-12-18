From Stdlib Require Import List.
From Sailspan.Local Require Import Expressions Machine LocalCompiler.
Import ListNotations.
Set Implicit Arguments.

Section Cut.
  Context {K V E T : Type}.
  Variable eqK : forall k l : K, {k = l} + {k <> l}.
  Local Abbreviation C := (command K V E T).
  Local Abbreviation Prefix := (command K V E (option T)).

  (* The original semantics stops at the zero-based event of interest.
     Later stores and choices are deliberately outside this definition. *)
  Fixpoint occurrence (c : C) n (s : K -> V) : option ((K -> V) * E) :=
    match c with
    | Finish _ => None
    | Assign k e d => occurrence d n (write eqK s k (eval s e))
    | Observe a d =>
        match n with
        | 0 => Some (s, eval s a)
        | S i => occurrence d i s
        end
    | Decide b yes no =>
        if eval s b then occurrence yes n s else occurrence no n s
    end.

  (* The extracted program ends at the requested event, with None as
     its terminal marker. Finishing sooner keeps the actual destination. *)
  Fixpoint cut (c : C) (n : nat) : Prefix :=
    match c with
    | Finish t => Finish (Apply (Literal (@Some T)) t)
    | Assign k e d => Assign k e (cut d n)
    | Observe a d =>
        Observe a (match n with
                   | 0 => Finish (Literal None)
                   | S i => cut d i
                   end)
    | Decide b yes no => Decide b (cut yes n) (cut no n)
    end.

  Definition answer n (o : outcome K V E (option T)) :=
    match destination o with
    | None => option_map (pair (after o)) (nth_error (events o) n)
    | Some _ => None
    end.

  Theorem answer_cut c n s :
    answer n (execute eqK (cut c n) s) = occurrence c n s.
  Proof.
    revert s n. induction c; intros s n; simpl.
    - reflexivity.
    - apply IHc.
    - destruct n; [reflexivity|]. exact (IHc s n).
    - destruct (eval s test); auto.
  Qed.

  Theorem ordered_prefix c n s :
    events (execute eqK (cut c n) s) = firstn (S n) (events (execute eqK c s)).
  Proof.
    revert s n. induction c; intros s n; simpl.
    - reflexivity.
    - apply IHc.
    - destruct n; [reflexivity|]. simpl. now rewrite IHc.
    - destruct (eval s test); auto.
  Qed.

  Theorem terminal_prefix c n s :
    destination (execute eqK (cut c n) s) =
      if Nat.ltb n (length (events (execute eqK c s))) then None
      else Some (destination (execute eqK c s)).
  Proof.
    revert s n. induction c; intros s n; simpl.
    - reflexivity.
    - apply IHc.
    - destruct n; [reflexivity|]. exact (IHc s n).
    - destruct (eval s test); auto.
  Qed.

  Theorem prefix_reads c n :
    incl (reads eqK (cut c n)) (reads eqK c).
  Proof.
    revert n. induction c; intros n; simpl.
    - apply incl_refl.
    - intros k' H. apply in_app_or in H as [H|H]; apply in_or_app; [auto|right].
      apply in_remove in H as [Hin Hne]. apply in_in_remove; [congruence|exact (IHc n k' Hin)].
    - apply incl_app.
      + apply incl_appl, incl_refl.
      + destruct n; [intros k H; inversion H|]. apply incl_appr, IHc.
    - apply incl_app; [apply incl_appl, incl_refl|].
      apply incl_appr, incl_app; [apply incl_appl, IHc1|apply incl_appr, IHc2].
  Qed.

  (* This occurrence consumes the prefix's own inputs. In particular a
     read needed only by a subsequent branch can remain unbound here. *)
  Theorem prepared_occurrence c n p s :
    fits p s (reads eqK (cut c n)) ->
    map (answer n) (interpret eqK s s (prepare eqK (cut c n) p)) =
    [occurrence c n s].
  Proof.
    intro H. rewrite (prepared_exact eqK (cut c n) H). simpl.
    now rewrite answer_cut.
  Qed.

  Corollary full_profile_suffices c n p s :
    fits p s (reads eqK c) ->
    map (answer n) (interpret eqK s s (prepare eqK (cut c n) p)) =
    [occurrence c n s].
  Proof.
    intro H. apply prepared_occurrence.
    intros k v Hk. apply H. exact (prefix_reads c n k Hk).
  Qed.
End Cut.
