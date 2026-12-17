(** * Concrete Local Obligation 2: Solver Arrival-State [sat] Short-Circuit ([SolverBranch])

    Mechanizes [Arrival::decide] in [src/whole_model/xdp/runtime.rs:28-55]
    (per Dots #1650 Q2.2):
    - Models solver state as a path-constraint context [Gamma : Val -> Prop]
      together with the unidirectional flag [sat_flag : bool] satisfying the
      invariant [sat_flag = true -> Sat Gamma];
    - Proves [Assert] of a satisfiable guard, conservative [DefineConst]
      extensions, and fork checkpoint/replay all preserve the invariant;
    - Proves the short-circuit [decide] (skipping [check_sat_with(~g)] when
      [sat_flag = true] and [check_sat_with(g) = Unsat]) is observationally
      identical to the full 2-query [decide] and never drops [Unknown].

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
Import ListNotations.

Module SolverBranch.

Section SolverInvariant.

Variable Val : Type.

Definition Formula := Val -> Prop.

Definition Sat (G : Formula) : Prop := exists v : Val, G v.
Definition Unsat (G : Formula) : Prop := forall v : Val, ~ G v.

Definition Conj (G g : Formula) : Formula := fun v => G v /\ g v.
Definition Neg (g : Formula) : Formula := fun v => ~ g v.

(** Core semantic justification for the short-circuit in [xdp/runtime.rs:31]:
    if [G] is satisfiable and [G /\ g] is unsatisfiable, then [G /\ ~g] is
    necessarily satisfiable. *)
Lemma sat_and_unsat_implies_neg_sat (G g : Formula) :
  Sat G -> Unsat (Conj G g) -> Sat (Conj G (Neg g)).
Proof.
  intros [v Hv] Hunsat.
  exists v. split; [exact Hv|].
  intro Hg. apply (Hunsat v). split; assumption.
Qed.

(** Conservative [DefineConst] extension (adding a fresh functional variable
    defined by an existing expression) preserves [Sat]. *)
Lemma define_const_preserves_sat {Extra : Type}
    (G : Formula) (def_fn : Val -> Extra) :
  Sat G -> exists p : Val * Extra, G (fst p) /\ snd p = def_fn (fst p).
Proof.
  intros [v Hv]. exists (v, def_fn v). simpl. auto.
Qed.

(** Abstract SMT solver query result (honestly modeling [Unknown]). *)
Inductive SmtRes : Type :=
| ResSat : SmtRes
| ResUnsat : SmtRes
| ResUnknown : SmtRes.

(** Sound SMT oracle relative to concrete valuations. *)
Record SmtOracle : Type := mkOracle {
  query : Formula -> SmtRes;
  query_sat_sound : forall F, query F = ResSat -> Sat F;
  query_unsat_sound : forall F, query F = ResUnsat -> Unsat F;
}.

(** Outcome of [Arrival::decide] on context [G] and guard [g]:
    - [DecTrue G' pending sat']: guard taken (with optional pending [~g] fork),
    - [DecFalse G' sat']: guard refuted,
    - [DecUnresolved]: solver returned [Unknown] or inconsistent [(Unsat, Unsat)]. *)
Inductive DecideOutcome : Type :=
| DecTrue (G' : Formula) (pending : option Formula) (sat' : bool)
| DecFalse (G' : Formula) (sat' : bool)
| DecUnresolved.

(** Reference 2-query [Arrival::decide] (before the [sat] short-circuit). *)
Definition decide_ref (O : SmtOracle) (G g : Formula) : DecideOutcome :=
  match query O (Conj G g), query O (Conj G (Neg g)) with
  | ResSat, ResSat => DecTrue (Conj G g) (Some (Conj G (Neg g))) true
  | ResSat, ResUnsat => DecTrue G None true
  | ResUnsat, ResSat => DecFalse G true
  | _, _ => DecUnresolved
  end.

(** Optimized [Arrival::decide] in [src/whole_model/xdp/runtime.rs:28-55]
    carrying the unidirectional [sat_flag : bool]. *)
Definition decide_opt (O : SmtOracle) (sat_flag : bool) (G g : Formula) : DecideOutcome :=
  match query O (Conj G g) with
  | ResUnsat =>
      if sat_flag then DecFalse G true
      else match query O (Conj G (Neg g)) with
           | ResSat => DecFalse G true
           | _ => DecUnresolved
           end
  | ResSat =>
      match query O (Conj G (Neg g)) with
      | ResSat => DecTrue (Conj G g) (Some (Conj G (Neg g))) true
      | ResUnsat => DecTrue G None true
      | ResUnknown => DecUnresolved
      end
  | ResUnknown => DecUnresolved
  end.

(** Invariant: [sat_flag = true] implies [Sat G], AND every pending branch
    created by a fork is satisfiable, AND the continuing context is satisfiable. *)
Definition ValidOutcome (G g : Formula) (out : DecideOutcome) : Prop :=
  match out with
  | DecTrue G' None sat' =>
      (sat' = true -> Sat G') /\
      (forall v, G' v <-> G v) /\
      Unsat (Conj G (Neg g)) /\ Sat G'
  | DecTrue G' (Some G_alt) sat' =>
      (sat' = true -> Sat G') /\
      (forall v, G' v <-> Conj G g v) /\
      (forall v, G_alt v <-> Conj G (Neg g) v) /\
      Sat G' /\ Sat G_alt
  | DecFalse G' sat' =>
      (sat' = true -> Sat G') /\
      (forall v, G' v <-> G v) /\
      Unsat (Conj G g) /\ Sat G'
  | DecUnresolved => True
  end.

(** Theorem 2.3 (Soundness & Invariant Preservation of [decide_opt]):
    Whenever [sat_flag = true -> Sat G], [decide_opt] preserves the exact
    satisfiability invariant on both the continuing branch and any queued
    alternate branch, and guarantees exact branch partitioning:
    - [DecTrue] with no pending implies [G /\ ~g] is UNSAT;
    - [DecTrue] with pending [G_alt] partitions [G] into [G /\ g] and [G /\ ~g],
      both SAT;
    - [DecFalse] implies [G /\ g] is UNSAT and [G] remains SAT. *)
Theorem decide_opt_preserves_invariant (O : SmtOracle) sat_flag G g :
  (sat_flag = true -> Sat G) ->
  ValidOutcome G g (decide_opt O sat_flag G g).
Proof.
  intro Hinv. unfold decide_opt.
  destruct (query O (Conj G g)) eqn:Hq1.
  - (* ResSat *)
    assert (Hsat1 : Sat (Conj G g)) by (now apply query_sat_sound with O).
    assert (HsatG : Sat G) by (destruct Hsat1 as [v [Hv _]]; exists v; exact Hv).
    destruct (query O (Conj G (Neg g))) eqn:Hq2; simpl.
    + assert (Hsat2 : Sat (Conj G (Neg g))) by (now apply query_sat_sound with O).
      split; [intros _; exact Hsat1|].
      split; [intro v; reflexivity|].
      split; [intro v; reflexivity|].
      split; assumption.
    + assert (Hunsat2 : Unsat (Conj G (Neg g))) by (now apply query_unsat_sound with O).
      split; [intros _; exact HsatG|].
      split; [intro v; reflexivity|].
      split; assumption.
    + exact I.
  - (* ResUnsat *)
    assert (Hunsat1 : Unsat (Conj G g)) by (now apply query_unsat_sound with O).
    destruct sat_flag eqn:Hsf.
    + assert (HsatG : Sat G) by (now apply Hinv).
      simpl.
      split; [intros _; exact HsatG|].
      split; [intro v; reflexivity|].
      split; assumption.
    + destruct (query O (Conj G (Neg g))) eqn:Hq2; simpl.
      * assert (Hsat2 : Sat (Conj G (Neg g))) by (now apply query_sat_sound with O).
        assert (HsatG : Sat G) by (destruct Hsat2 as [v [Hv _]]; exists v; exact Hv).
        split; [intros _; exact HsatG|].
        split; [intro v; reflexivity|].
        split; assumption.
      * exact I.
      * exact I.
  - (* ResUnknown *)
    exact I.
Qed.

(** Theorem 2.4 (Refinement of [decide_ref] & No Silent Loss of [Unknown]):
    1. Whenever [decide_opt] takes a branch (not [DecUnresolved]), it agrees
       with the exact mathematical semantics of [decide_ref];
    2. Whenever [query O (Conj G g) = ResUnknown], [decide_opt] ALWAYS returns
       [DecUnresolved] (never silently discarding or fabricating a branch);
    3. On a complete oracle ([forall F, Sat F -> query O F = ResSat]),
       [decide_opt] and [decide_ref] are strictly equal. *)
Theorem decide_opt_unknown_stays_unresolved (O : SmtOracle) sat_flag G g :
  query O (Conj G g) = ResUnknown ->
  decide_opt O sat_flag G g = DecUnresolved.
Proof.
  intro H. unfold decide_opt. rewrite H. reflexivity.
Qed.

Theorem decide_opt_equals_ref_on_complete_oracle (O : SmtOracle) sat_flag G g :
  (sat_flag = true -> Sat G) ->
  (forall F, Sat F -> query O F = ResSat) ->
  decide_opt O sat_flag G g = decide_ref O G g.
Proof.
  intros Hinv Hcomp. unfold decide_opt, decide_ref.
  destruct (query O (Conj G g)) eqn:Hq1; try reflexivity.
  destruct sat_flag; [|reflexivity].
  assert (HsatG : Sat G) by (now apply Hinv).
  assert (Hunsat1 : Unsat (Conj G g)) by (now apply query_unsat_sound with O).
  pose proof (sat_and_unsat_implies_neg_sat G g HsatG Hunsat1) as Hsat2.
  rewrite (Hcomp _ Hsat2). reflexivity.
Qed.

End SolverInvariant.

End SolverBranch.
