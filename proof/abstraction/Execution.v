From Stdlib Require Import List.
Import ListNotations.

(* A site can include a phase within an instruction. One step commits at
   most one observable action. A request, a dereference and its response
   may therefore have different prefixes. *)
Record signature := {
  input : Type;
  site : Type;
  direction : Type;
  registers : Type;
  memory : Type;
  environment : Type;
  action : Type;
  observation : Type;
  result : Type;
  fault : Type;
  undefined : Type
}.

Record store (K : signature) := Store {
  regs : registers K;
  mem : memory K;
  world : environment K
}.
Arguments Store {K}.
Arguments regs {K}.
Arguments mem {K}.
Arguments world {K}.

Inductive outcome (K : signature) :=
| Returned (value : result K)
| Faulted (why : fault K)
| Undefined (why : undefined K).
Arguments Returned {K}.
Arguments Faulted {K}.
Arguments Undefined {K}.

Inductive control (K : signature) :=
| At (pc : site K)
| Stopped (answer : outcome K).
Arguments At {K}.
Arguments Stopped {K}.

Record state (K : signature) := State {
  position : control K;
  data : store K
}.
Arguments State {K}.
Arguments position {K}.
Arguments data {K}.

(* The source of a step is always live. No transition can leave a stop.
   The operation includes any evidence needed to distinguish choices. *)
Record frame (K : signature) := Frame {
  origin : site K;
  before : store K;
  chosen : option (direction K);
  operation : action K;
  after : state K
}.
Arguments Frame {K}.
Arguments origin {K}.
Arguments before {K}.
Arguments chosen {K}.
Arguments operation {K}.
Arguments after {K}.

Definition source {K} (f : frame K) := State (At (origin f)) (before f).
Definition relation (K : signature) := input K -> frame K -> Prop.

Record contract (K : signature) := Contract {
  legal : input K -> Prop;
  entry : site K;
  initialize : input K -> store K -> Prop;
  observe : input K -> frame K -> option (observation K)
}.
Arguments Contract {K}.
Arguments legal {K}.
Arguments entry {K}.
Arguments initialize {K}.
Arguments observe {K}.

Definition root {K} (C : contract K) (x : input K) (s : state K) :=
  legal C x /\ position s = At (entry C) /\ initialize C x (data s).

Section Paths.
Context {K : signature}.
Variable C : contract K.
Variable R : relation K.
Variable x : input K.

(* Small-step semantics, read from the start of the path. This includes
   every finite prefix, whether or not it admits a successful extension. *)
Inductive run : state K -> list (frame K) -> state K -> Prop :=
| idle s : run s [] s
| step f h t : R x f -> run (after f) h t -> run (source f) (f :: h) t.

Definition exec h t := exists s, root C x s /\ run s h t.

(* Relational forward closure. A row has one original input and one joint
   valuation of the whole history. An extension reads the last full state. *)
Inductive row : list (frame K) -> state K -> Prop :=
| seed s : root C x s -> row [] s
| extend h f : row h (source f) -> R x f -> row (h ++ [f]) (after f).

Theorem run_append h k s t :
  run s (h ++ k) t <-> exists m, run s h m /\ run m k t.
Proof.
  revert s. induction h as [|f h IH]; intros s; simpl.
  - split.
    + intros H. exists s. split; [constructor|assumption].
    + intros (m & H & Hm). inversion H; subst. assumption.
  - split.
    + intros H. inversion H as [|? ? ? Hf Htail]; subst.
      apply IH in Htail as (m & Hh & Hk).
      exists m. split; [constructor|]; assumption.
    + intros (m & H & Hk). inversion H as [|? ? ? Hf Htail]; subst.
      constructor; [assumption|]. apply IH. now exists m.
Qed.

Lemma one_step f s t :
  run s [f] t <-> s = source f /\ R x f /\ t = after f.
Proof.
  split.
  - intros H. inversion H as [|? ? ? ? Hnil]; subst.
    inversion Hnil; subst. auto.
  - intros (-> & H & ->). constructor; [assumption|constructor].
Qed.

Lemma exec_snoc h f t :
  exec (h ++ [f]) t <-> exec h (source f) /\ R x f /\ t = after f.
Proof.
  unfold exec. split.
  - intros (s & Hs & H). apply run_append in H as (m & Hh & Hf).
    apply one_step in Hf as (-> & Hf & ->). eauto.
  - intros ((s & Hs & Hh) & Hf & ->). exists s. split; [assumption|].
    apply run_append. exists (source f). rewrite one_step. auto.
Qed.

Lemma exec_nil t : exec [] t <-> root C x t.
Proof.
  split.
  - intros (s & Hs & H). inversion H; subst. assumption.
  - intros H. exists t. split; [assumption|constructor].
Qed.

Theorem forward_exact h t : row h t <-> exec h t.
Proof.
  split.
  - intros H. induction H.
    + now apply exec_nil.
    + apply exec_snoc. auto.
  - revert t. induction h using rev_ind; intros t H.
    + constructor. now apply exec_nil.
    + apply exec_snoc in H as (Hh & Hf & ->). constructor; auto.
Qed.

Fixpoint trace (h : list (frame K)) : list (observation K) :=
  match h with
  | [] => []
  | f :: rest =>
      match observe C x f with
      | Some o => o :: trace rest
      | None => trace rest
      end
  end.

Lemma trace_append h k : trace (h ++ k) = trace h ++ trace k.
Proof.
  induction h as [|f h IH]; simpl; [reflexivity|].
  destruct (observe C x f); simpl; now rewrite IH.
Qed.

(* Emission in execution order, independently of the recursive trace
   function. Silence concerns only the event list, never the state. *)
Inductive log : list (frame K) -> list (observation K) -> Prop :=
| blank : log [] []
| silent h os f : log h os -> observe C x f = None -> log (h ++ [f]) os
| visible h os f o : log h os -> observe C x f = Some o ->
    log (h ++ [f]) (os ++ [o]).

Theorem log_exact h os : log h os <-> trace h = os.
Proof.
  split.
  - intros H. induction H; [reflexivity| |];
      rewrite trace_append; simpl; rewrite H0, IHlog; auto using app_nil_r.
  - intros <-. induction h using rev_ind.
    + constructor.
    + rewrite trace_append. simpl. destruct (observe C x x0) eqn:Ho.
      * now apply visible.
      * rewrite app_nil_r. now apply silent.
Qed.

(* The final store is available to any later contract projection. *)
Definition behavior os answer d :=
  exists h, exec h (State (Stopped answer) d) /\ trace h = os.

Definition denotes os answer d :=
  exists h, row h (State (Stopped answer) d) /\ log h os.
End Paths.

Section Transfer.
Context {K : signature} (C : contract K) (native extracted : relation K).
Variable x : input K.

Theorem row_inclusion
    (sim : forall f, extracted x f -> native x f) h t :
  row C extracted x h t -> exec C native x h t.
Proof.
  intros H. induction H.
  - now apply exec_nil.
  - apply exec_snoc. auto.
Qed.

End Transfer.

Section Observations.
Context {K : signature} (C : contract K) (native extracted : relation K).
Variable x : input K.

Theorem soundness
    (valid : forall f, extracted x f -> native x f) os answer d :
  denotes C extracted x os answer d -> behavior C native x os answer d.
Proof.
  intros (h & Hr & Hl). exists h. split.
  - exact (row_inclusion C native extracted x valid h _ Hr).
  - now apply log_exact.
Qed.

Theorem completeness
    (covers : forall f, native x f -> extracted x f) os answer d :
  behavior C native x os answer d -> denotes C extracted x os answer d.
Proof.
  intros (h & Hr & He). exists h. split; [|now apply log_exact].
  apply forward_exact. apply forward_exact in Hr.
  exact (row_inclusion C extracted native x covers h _ Hr).
Qed.
End Observations.

Print Assumptions forward_exact.
Print Assumptions log_exact.
Print Assumptions soundness.
Print Assumptions completeness.
