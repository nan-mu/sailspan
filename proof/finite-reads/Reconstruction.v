From Stdlib Require Import List.
Import ListNotations.
Set Universe Polymorphism.

(* A branch assignment may contain inputs, private choices and the proposed
   read results themselves. All occurrences use exactly the same assignment. *)
Record Read (Env Array Addr Value : Type) := {
  owner : Array;
  index : Env -> Addr;
  result : Env -> Value
}.
Arguments owner {Env Array Addr Value} _.
Arguments index {Env Array Addr Value} _ _.
Arguments result {Env Array Addr Value} _ _.

Definition Decisions (T : Type) := forall x y : T, {x = y} + {x <> y}.

Section FiniteReads.
  Context {Env Array Addr Value : Type}.
  Local Abbreviation Request := (Read Env Array Addr Value).
  Local Abbreviation Key := (Array * Addr)%type.
  Local Abbreviation Memory := (Key -> Value).

  Definition key (rho : Env) (r : Request) : Key := (owner r, index r rho).

  Definition realizes (rs : list Request) (rho : Env) (m : Memory) : Prop :=
    forall r, In r rs -> m (key rho r) = result r rho.

  Definition consistent (rs : list Request) (rho : Env) : Prop :=
    forall r s, In r rs -> In s rs ->
      owner r = owner s -> index r rho = index s rho ->
      result r rho = result s rho.

  Lemma realized_consistent rs rho m :
    realizes rs rho m -> consistent rs rho.
  Proof.
    intros H r s Hr Hs Ho Hi.
    rewrite <- (H r Hr), <- (H s Hs). unfold key. now rewrite Ho, Hi.
  Qed.

  Context (array_dec : Decisions Array) (addr_dec : Decisions Addr).

  Definition key_dec : Decisions Key.
  Proof. unfold Decisions. decide equality. Defined.

  Definition store (m : Memory) (k : Key) (v : Value) : Memory :=
    fun q => if key_dec q k then v else m q.

  Lemma select_store_same m k v : store m k v k = v.
  Proof. unfold store. destruct (key_dec k k); congruence. Qed.

  Lemma select_store_other m k q v : q <> k -> store m k v q = m q.
  Proof. unfold store. destruct (key_dec q k); congruence. Qed.

  (* The head is stored first. No equality test on Value is required. *)
  Definition replay (rs : list Request) (rho : Env) (initial : Memory) : Memory :=
    fold_left (fun m r => store m (key rho r) (result r rho)) rs initial.

  Lemma replay_at rs rho initial q v :
    (forall r, In r rs -> key rho r = q -> result r rho = v) ->
    (initial q = v \/ exists r, In r rs /\ key rho r = q) ->
    replay rs rho initial q = v.
  Proof.
    unfold replay. revert initial.
    induction rs as [|r rs IH]; intros initial agree covered; simpl in *.
    - destruct covered as [H | [s [H _]]]; [exact H | contradiction].
    - apply IH.
      + intros s Hs. apply agree. now right.
      + destruct (key_dec q (key rho r)) as [Heq | Hneq].
        * left. rewrite Heq, select_store_same. apply agree; [now left | auto].
        * rewrite select_store_other by exact Hneq.
          destruct covered as [H | [s [[H | H] Hs]]].
          -- now left.
          -- subst s. congruence.
          -- right. now exists s.
  Qed.

  Theorem replay_realizes rs rho initial :
    consistent rs rho -> realizes rs rho (replay rs rho initial).
  Proof.
    intros H r Hr. apply replay_at.
    - intros s Hs Heq. unfold key in Heq. inversion Heq.
      now apply H.
    - right. now exists r.
  Qed.

  Lemma replay_untouched rs rho initial q :
    (forall r, In r rs -> key rho r <> q) ->
    replay rs rho initial q = initial q.
  Proof.
    intro H. apply replay_at; [|now left].
    intros r Hr Heq. contradiction (H r Hr Heq).
  Qed.

  Context (default : Value).

  Definition rebuild rs rho := replay rs rho (fun _ => default).

  Theorem rebuild_realizes rs rho :
    consistent rs rho -> realizes rs rho (rebuild rs rho).
  Proof. apply replay_realizes. Qed.

  Theorem finite_reads_iff rs rho :
    (exists m, realizes rs rho m) <-> consistent rs rho.
  Proof.
    split.
    - intros [m H]. exact (realized_consistent rs rho m H).
    - intro H. exists (rebuild rs rho). now apply rebuild_realizes.
  Qed.

  (* P can use all scalar choices in rho, but has no argument for m. *)
  Theorem eliminate_private_base rs (P : Env -> Prop) :
    (exists rho m, realizes rs rho m /\ P rho) <->
    (exists rho, consistent rs rho /\ P rho).
  Proof.
    split.
    - intros [rho [m [H HP]]]. exists rho.
      split; [exact (realized_consistent rs rho m H) | exact HP].
    - intros [rho [H HP]]. exists rho, (rebuild rs rho).
      split; [now apply rebuild_realizes | exact HP].
  Qed.

  Corollary free_unsat_sound rs (P : Env -> Prop) :
    ~ (exists rho, P rho) -> ~ (exists rho m, realizes rs rho m /\ P rho).
  Proof. intros H [rho [m [_ HP]]]. apply H. now exists rho. Qed.
End FiniteReads.
