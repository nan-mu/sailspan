From Stdlib Require Import List.
From FiniteReads Require Import Reconstruction ReadOverWrite.
Set Universe Polymorphism.

Record Observation (Event Exit : Type) := {
  guard : Prop;
  events : list Event;
  termination : Exit
}.
Arguments guard {Event Exit} _.
Arguments events {Event Exit} _.
Arguments termination {Event Exit} _.

(* The only observations of private memory are the listed selects.
   Each branch packages its own private sorts, choices, and interpretation.
   The public input, event type and termination type are shared. *)
Record Branch (Input Event Exit : Type) := {
  Env : Type;
  Array : Type;
  Addr : Type;
  Value : Type;
  array_dec : Decisions Array;
  addr_dec : Decisions Addr;
  default : Value;
  probes : Input -> list (Probe Env Array Addr Value);
  observe : Input -> Env -> list Value -> Observation Event Exit
}.
Arguments Env {Input Event Exit} _.
Arguments Array {Input Event Exit} _.
Arguments Addr {Input Event Exit} _.
Arguments Value {Input Event Exit} _.
Arguments array_dec {Input Event Exit} _.
Arguments addr_dec {Input Event Exit} _.
Arguments default {Input Event Exit} _.
Arguments probes {Input Event Exit} _ _.
Arguments observe {Input Event Exit} _ _ _ _.

Section Semantics.
  Context {Input Event Exit : Type}.
  Local Abbreviation Side := (Branch Input Event Exit).
  Local Abbreviation Trace := (list Event * Exit)%type.

  Definition emits (o : Observation Event Exit) (t : Trace) :=
    guard o /\ (events o, termination o) = t.

  Section OneSide.
    Variable b : Side.
    Local Abbreviation Memory := (Array b * Addr b -> Value b)%type.

    Definition selects x rho (m : Memory) :=
      map (actual (array_dec b) (addr_dec b) rho m) (probes b x).

    Definition guesses x rho := map (predicted rho) (probes b x).

    Definition constraints x rho :=
      reduced (array_dec b) (addr_dec b) (probes b x) rho.

    Definition witness x rho :=
      rebuild (array_dec b) (addr_dec b) (default b)
        (misses (array_dec b) (addr_dec b) (probes b x) rho) rho.

    Lemma witness_selects x rho :
      constraints x rho -> selects x rho (witness x rho) = guesses x rho.
    Proof.
      intros [Hhit Hbase]. apply reduce_reads.
      split; [exact Hhit | now apply rebuild_realizes].
    Qed.

    (* Equality of the record preserves the guard even when false, every
       event in order (including multiplicity), and the termination value. *)
    Theorem witness_observation x rho :
      constraints x rho ->
      observe b x rho (selects x rho (witness x rho)) =
      observe b x rho (guesses x rho).
    Proof. intro H. now rewrite witness_selects. Qed.

    Definition concrete (x : Input) (t : Trace) :=
      exists (rho : Env b) (m : Memory),
        selects x rho m = guesses x rho /\
        emits (observe b x rho (selects x rho m)) t.

    Definition scalar (x : Input) (t : Trace) :=
      exists rho, constraints x rho /\ emits (observe b x rho (guesses x rho)) t.

    Theorem branch_exact x t : concrete x t <-> scalar x t.
    Proof.
      split.
      - intros [rho [m [Hselect Hobs]]]. exists rho. split.
        + apply (reduced_iff (array_dec b) (addr_dec b) (default b)).
          now exists m.
        + now rewrite Hselect in Hobs.
      - intros [rho [Hc Hobs]]. exists rho, (witness x rho). split.
        + now apply witness_selects.
        + now rewrite witness_observation.
    Qed.

    (* Drop only the consistency conditions on unforwarded reads. *)
    Definition free (x : Input) (t : Trace) :=
      exists rho, hits_correct (array_dec b) (addr_dec b) (probes b x) rho /\
        emits (observe b x rho (guesses x rho)) t.

    Corollary free_overapprox x t : concrete x t -> free x t.
    Proof.
      rewrite branch_exact. intros [rho [[Hhit _] Hobs]]. now exists rho.
    Qed.
  End OneSide.

  (* The matching side is existentially quantified INSIDE the negation.
     Only x and the entire public trace t are fixed by the first side. *)
  Definition residual (P Q : Input -> Trace -> Prop) :=
    exists x t, P x t /\ ~ Q x t.

  Theorem residual_exact (a b : Side) :
    residual (concrete a) (concrete b) <-> residual (scalar a) (scalar b).
  Proof.
    split; intros [x [t H]]; exists x, t.
    - now rewrite !branch_exact in H.
    - now rewrite !branch_exact.
  Qed.

  Theorem bidirectional_exact (a b : Side) :
    (residual (concrete a) (concrete b) \/ residual (concrete b) (concrete a)) <->
    (residual (scalar a) (scalar b) \/ residual (scalar b) (scalar a)).
  Proof. now rewrite !residual_exact. Qed.

  (* At positive polarity the relaxation gives a sufficient UNSAT test.
     The negated branch still needs its exact constraints. *)
  Theorem free_residual_unsat (a b : Side) :
    ~ residual (free a) (scalar b) -> ~ residual (concrete a) (concrete b).
  Proof.
    intros H [x [t [Ha Hb]]]. apply H. exists x, t. split.
    - now apply free_overapprox.
    - now rewrite <- branch_exact.
  Qed.
End Semantics.
