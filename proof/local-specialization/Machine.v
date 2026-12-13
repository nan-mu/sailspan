From Stdlib Require Import List.
From Sailspan.Local Require Import Expressions.
Import ListNotations.
Set Implicit Arguments.

(* A single atomic segment can perform several stores, emit a prefix,
   and take data-dependent decisions. The terminal value can distinguish
   the next PC, a return and any kinds of fault. *)
Inductive command (K V E T : Type) :=
| Finish (target : term K V T)
| Assign (k : K) (rhs : term K V V) (tail : command K V E T)
| Observe (item : term K V E) (tail : command K V E T)
| Decide (test : term K V bool) (yes no : command K V E T).

Arguments Finish {K V E T} _.
Arguments Assign {K V E T} _ _ _.
Arguments Observe {K V E T} _ _.
Arguments Decide {K V E T} _ _ _.

Record outcome (K V E T : Type) := Result {
  after : K -> V;
  events : list E;
  destination : T
}.
Arguments Result {K V E T} _ _ _.

Section Machine.
  Context {K V E T : Type}.
  Variable eqK : forall k l : K, {k = l} + {k <> l}.
  Local Abbreviation C := (command K V E T).
  Local Abbreviation O := (outcome K V E T).

  Definition earlier (a : E) (o : O) : O :=
    Result (after o) (a :: events o) (destination o).

  (* Execution reads from the state at the current program point. *)
  Fixpoint execute (c : C) (s : K -> V) : O :=
    match c with
    | Finish t => Result s [] (eval s t)
    | Assign k rhs tail => execute tail (write eqK s k (eval s rhs))
    | Observe a tail => earlier (eval s a) (execute tail s)
    | Decide b yes no =>
        if eval s b then execute yes s else execute no s
    end.

  (* An overwritten location is no longer needed at entry unless the
     right-hand side or a preceding operation reads its old value. *)
  Fixpoint reads (c : C) : list K :=
    match c with
    | Finish t => uses t
    | Assign k rhs tail => uses rhs ++ remove eqK k (reads tail)
    | Observe a tail => uses a ++ reads tail
    | Decide b yes no => uses b ++ reads yes ++ reads no
    end.
End Machine.

(* A direction has one guard and one set of entry operands. Writes only
   mention affected locations. Every expression now refers to the entry. *)
Record direction (K V E T : Type) := Arm {
  guard : term K V bool;
  changes : list (K * term K V V);
  visible : list (term K V E);
  transfer : term K V T
}.
Arguments Arm {K V E T} _ _ _ _.

Section Denotation.
  Context {K V E T : Type}.
  Variable eqK : forall k l : K, {k = l} + {k <> l}.
  Local Abbreviation D := (direction K V E T).
  Local Abbreviation O := (outcome K V E T).

  Fixpoint commit (input s : K -> V) (ws : list (K * term K V V)) : K -> V :=
    match ws with
    | [] => s
    | (k,rhs) :: rest => commit input (write eqK s k (eval input rhs)) rest
    end.

  Definition meaning (input s : K -> V) (d : D) : O :=
    Result (commit input s (changes d))
           (map (eval input) (visible d))
           (eval input (transfer d)).

  Definition enabled (input : K -> V) (d : D) := eval input (guard d).

  Definition interpret (input s : K -> V) (ds : list D) : list O :=
    map (meaning input s) (filter (enabled input) ds).

  Theorem untouched input s ws k :
    ~ In k (map fst ws) -> commit input s ws k = s k.
  Proof.
    revert s. induction ws as [|[l rhs] rest IH]; intros s H; simpl in *.
    - reflexivity.
    - rewrite IH by tauto. unfold write. destruct (eqK l k); tauto.
  Qed.

  Lemma interpret_app input s (a b : list D) :
    interpret input s (a ++ b) = interpret input s a ++ interpret input s b.
  Proof. unfold interpret. now rewrite filter_app, map_app. Qed.
End Denotation.
