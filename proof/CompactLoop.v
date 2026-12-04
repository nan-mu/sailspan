From Stdlib Require Import ZArith Lia.
From Sailspan Require Import FirstWrite.

(* CSE Algorithm 1's additive recurrence, with bit-vector wraparound.
   The counter denotes completed backedges; it is independent of fuel. *)
Definition additive (modulus start delta : Z) (k : nat) :=
  ((start + Z.of_nat k * delta) mod modulus)%Z.

Lemma additive_next modulus start delta k :
  (0 < modulus)%Z ->
  additive modulus start delta (S k) =
    ((additive modulus start delta k + delta) mod modulus)%Z.
Proof.
  intros H. unfold additive. rewrite Nat2Z.inj_succ.
  rewrite Z.add_mod_idemp_l by lia. f_equal. ring.
Qed.

Section Template.
Context {State Error Args : Type}.
Variables A C B : State -> outcome State Error.
Variable guard : State -> bool.
Variable args : State -> Args.
Variable write : Args -> State -> outcome State Error.
(* instantiate reconstructs all live head state from fixed entry parameters
   and the closed-form word; it cannot inspect the iteration counter. *)
Variable instantiate : Z -> State.
Variables modulus start delta : Z.
Let head k := instantiate (additive modulus start delta k).

(* Establish this local rule for every backedge in the program using this
   template. In particular it covers A again after each traversal of B. *)
Hypothesis step_matches : forall j t,
  back A C B guard (head j) t ->
  t = instantiate ((additive modulus start delta j + delta) mod modulus).
Hypothesis positive : (0 < modulus)%Z.

Theorem compact_first_write_from base count p successor :
  first_after A C B guard args write count (head base) p successor <->
  (forall j, (base <= j < base + count)%nat ->
             back A C B guard (head j) (head (S j))) /\
  first_here A C guard args write (head (base + count)%nat) p successor.
Proof.
  revert base. induction count as [|count IH]; intro base.
  - rewrite Nat.add_0_r. split.
    + inversion 1; subst. split; [intros; lia|assumption].
    + intros [_ H]. now constructor.
  - split.
    + intro H. inversion H as [|? ? t ? ? Hback Htail]; subst.
      pose proof (step_matches base t Hback) as Ht.
      rewrite <- additive_next in Ht by exact positive. change (t = head (S base)) in Ht.
      subst t. apply (IH (S base)) in Htail. destruct Htail as [Hrest Hexit].
      split.
      * intros j Hj. destruct (Nat.eq_dec j base) as [->|Hne]; [exact Hback|].
        apply Hrest; lia.
      * replace (base + S count)%nat with (S base + count)%nat by lia. exact Hexit.
    + intros [Hback Hexit]. econstructor.
      * apply (Hback base); lia.
      * apply (IH (S base)). split.
        -- intros j Hj. apply Hback; lia.
        -- replace (S base + count)%nat with (base + S count)%nat by lia. exact Hexit.
Qed.
End Template.
Print Assumptions compact_first_write_from.
