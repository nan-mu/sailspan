From Stdlib Require Import List.
From FiniteReads Require Import Reconstruction.
Import ListNotations.
Set Universe Polymorphism.

(* Writes are in execution order. The result field of the request names
   the proposed value of the final select, including on a store hit. *)
Record Probe (Env Array Addr Value : Type) := {
  writes : list (Env -> (Array * Addr) * Value);
  request : Read Env Array Addr Value
}.
Arguments writes {Env Array Addr Value} _.
Arguments request {Env Array Addr Value} _.

Section Reduction.
  Context {Env Array Addr Value : Type}.
  Context (array_dec : Decisions Array) (addr_dec : Decisions Addr).
  Local Abbreviation Query := (Probe Env Array Addr Value).
  Local Abbreviation Key := (Array * Addr)%type.
  Local Abbreviation Memory := (Key -> Value).
  Local Abbreviation Write := (Env -> Key * Value)%type.

  Definition apply_writes (rho : Env) (ws : list Write) (m : Memory) :=
    fold_left (fun a w => store array_dec addr_dec a (fst (w rho)) (snd (w rho))) ws m.

  (* Look in the suffix first so that the latest matching write wins. *)
  Fixpoint forward (rho : Env) (ws : list Write) (q : Key) : option Value :=
    match ws with
    | [] => None
    | w :: tail =>
        match forward rho tail q with
        | Some v => Some v
        | None => if key_dec array_dec addr_dec q (fst (w rho))
                  then Some (snd (w rho)) else None
        end
    end.

  Theorem read_over_write rho ws m q :
    apply_writes rho ws m q =
      match forward rho ws q with Some v => v | None => m q end.
  Proof.
    revert m. induction ws as [|w ws IH]; intro m; [reflexivity |].
    unfold apply_writes in *. simpl. rewrite IH.
    destruct (forward rho ws q); [reflexivity |].
    unfold store. now destruct (key_dec array_dec addr_dec q (fst (w rho))).
  Qed.

  Definition actual (rho : Env) (m : Memory) (p : Query) :=
    apply_writes rho (writes p) m (key rho (request p)).

  Definition predicted (rho : Env) (p : Query) := result (request p) rho.

  Definition hit (rho : Env) (p : Query) :=
    forward rho (writes p) (key rho (request p)).

  Lemma actual_forward rho m p :
    actual rho m p =
      match hit rho p with Some v => v | None => m (key rho (request p)) end.
  Proof. apply read_over_write. Qed.

  Definition misses (ps : list Query) (rho : Env) :=
    flat_map (fun p => match hit rho p with
                       | Some _ => [] | None => [request p] end) ps.

  Definition hits_correct (ps : list Query) (rho : Env) : Prop :=
    forall p v, In p ps -> hit rho p = Some v -> predicted rho p = v.

  Lemma in_misses ps rho r :
    In r (misses ps rho) <->
    exists p, In p ps /\ hit rho p = None /\ request p = r.
  Proof.
    unfold misses. rewrite in_flat_map. split.
    - intros [p [Hp Hr]]. exists p. split; [exact Hp |].
      destruct (hit rho p); simpl in *; intuition.
    - intros [p [Hp [Hhit <-]]]. exists p. split; [exact Hp |].
      rewrite Hhit. now left.
  Qed.

  (* The list equality binds every proposed result, in occurrence order,
     to a select on the same base interpretation and branch assignment. *)
  Theorem reduce_reads ps rho m :
    map (actual rho m) ps = map (predicted rho) ps <->
    hits_correct ps rho /\ realizes (misses ps rho) rho m.
  Proof.
    rewrite map_ext_in_iff. split.
    - intro H. split.
      + intros p v Hp Hv. specialize (H p Hp).
        now rewrite actual_forward, Hv in H.
      + intros r Hr. apply in_misses in Hr. destruct Hr as [p [Hp [Hnone <-]]].
        specialize (H p Hp). now rewrite actual_forward, Hnone in H.
    - intros [Hhits Hbase] p Hp. rewrite actual_forward.
      destruct (hit rho p) eqn:H.
      + symmetry. now apply Hhits.
      + apply Hbase. apply in_misses. now exists p.
  Qed.

  Definition reduced (ps : list Query) (rho : Env) : Prop :=
    hits_correct ps rho /\ consistent (misses ps rho) rho.

  Context (default : Value).

  Theorem reduced_iff ps rho :
    (exists m, map (actual rho m) ps = map (predicted rho) ps) <->
    reduced ps rho.
  Proof.
    split.
    - intros [m H]. apply reduce_reads in H. destruct H as [Hhit Hm].
      split; [exact Hhit | exact (realized_consistent _ _ m Hm)].
    - intros [Hhit Hbase].
      exists (rebuild array_dec addr_dec default (misses ps rho) rho).
      apply reduce_reads. split; [exact Hhit | now apply rebuild_realizes].
  Qed.
End Reduction.
