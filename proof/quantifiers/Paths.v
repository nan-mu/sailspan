From Stdlib Require Import List.
Import ListNotations.

(* X is one shared input, U a path's tuple of private choices, and L the
   tuple of locals in scope. All three namespaces are disjoint, even if
   their types coincide. Constants include total typed operations. *)
Inductive term (X U L : Type) : Type -> Type :=
| Input : term X U L X
| Private : term X U L U
| Locals : term X U L L
| Const {A} (a : A) : term X U L A
| App {A B} (f : term X U L (A -> B)) (a : term X U L A) : term X U L B.
Arguments Input {X U L}.
Arguments Private {X U L}.
Arguments Locals {X U L}.
Arguments Const {X U L A}.
Arguments App {X U L A B}.

Fixpoint eval {X U L A} (x : X) (u : U) (l : L) (t : term X U L A) : A :=
  match t with
  | Input => x
  | Private => u
  | Locals => l
  | Const a => a
  | App f a => (eval x u l f) (eval x u l a)
  end.

(* The right hand side sees exactly the preceding context. *)
Inductive defs (X U : Type) : Type -> Type :=
| Empty : defs X U unit
| Bind {L A} (prefix : defs X U L) (rhs : term X U L A) : defs X U (L * A).
Arguments Empty {X U}.
Arguments Bind {X U L A}.

Fixpoint execute {X U L} (x : X) (u : U) (d : defs X U L) : L :=
  match d with
  | Empty => tt
  | Bind ds t => let l := execute x u ds in (l, eval x u l t)
  end.

Fixpoint equations {X U L} (x : X) (u : U) (d : defs X U L) : L -> Prop :=
  match d with
  | Empty => fun _ => True
  | Bind ds t => fun l =>
      equations x u ds (fst l) /\ snd l = eval x u (fst l) t
  end.

Theorem equations_exact {X U L} x u (d : defs X U L) (l : L) :
  equations x u d l <-> l = execute x u d.
Proof.
  induction d as [|L A ds IH t].
  - destruct l. simpl. tauto.
  - destruct l as [l a]. simpl. rewrite IH. split.
    + intros [-> ->]. reflexivity.
    + intros H. injection H as -> ->. auto.
Qed.

Theorem expand_lets {X U L} x u (d : defs X U L) (body : L -> Prop) :
  (exists l, equations x u d l /\ body l) <-> body (execute x u d).
Proof.
  split.
  - intros (l & H & Hb). now rewrite <- (proj1 (equations_exact _ _ _ _) H).
  - intro Hb. exists (execute x u d). split; [apply equations_exact|]; trivial.
Qed.

(* E includes the kind and fields of a logical event. R represents a final
   return or fault, so the terminal cannot be omitted or moved. *)
Definition word (E R : Type) := (list E * R)%type.

Record path (X E R : Type) := Path {
  choices : Type;
  scope : Type;
  bindings : defs X choices scope;
  guard : term X choices scope bool;
  events : list (term X choices scope E);
  terminal : term X choices scope R
}.
Arguments Path {X E R} choices scope _ _ _ _.
Arguments choices {X E R}.
Arguments scope {X E R}.
Arguments bindings {X E R}.
Arguments guard {X E R}.
Arguments events {X E R}.
Arguments terminal {X E R}.

Section Interpretation.
Context {X E R : Type} (p : path X E R) (x : X).

Definition emit (u : choices p) (l : scope p) : word E R :=
  (map (eval x u l) (events p), eval x u l (terminal p)).

Definition run (u : choices p) : option (word E R) :=
  let l := execute x u (bindings p) in
  if eval x u l (guard p) then Some (emit u l) else None.

(* This is the quantified formula. All event comparisons and the guard
   are under a single pair of binders. Forall2 enforces order and length. *)
Definition joint (w : word E R) :=
  exists u l, equations x u (bindings p) l /\
    eval x u l (guard p) = true /\
    Forall2 (fun t e => eval x u l t = e) (events p) (fst w) /\
    eval x u l (terminal p) = snd w.

Lemma fields_exact {U L} (u : U) (l : L) (ts : list (term X U L E)) es :
  Forall2 (fun t e => eval x u l t = e) ts es <-> map (eval x u l) ts = es.
Proof.
  split.
  - intro H. induction H; simpl; congruence.
  - intros <-. induction ts; simpl; constructor; trivial.
Qed.

Theorem joint_exact w : joint w <-> exists u, run u = Some w.
Proof.
  unfold joint, run, emit. destruct w as [es r]. simpl. split.
  - intros (u & H). apply expand_lets in H. destruct H as (Hg & He & Hr).
    apply fields_exact in He. exists u. now rewrite Hg, He, Hr.
  - intros (u & H). exists u. apply expand_lets.
    destruct (eval x u (execute x u (bindings p)) (guard p)) eqn:Hg;
      [|discriminate].
    injection H as He Hr. split; [reflexivity|]. split; [now apply fields_exact|exact Hr].
Qed.

Definition enabled :=
  exists u, eval x u (execute x u (bindings p)) (guard p) = true.

Theorem guard_coverage : enabled <-> exists w, joint w.
Proof.
  split.
  - intros (u & H). exists (emit u (execute x u (bindings p))).
    apply joint_exact. exists u. unfold run. now rewrite H.
  - intros (w & H). apply joint_exact in H. destruct H as (u & H).
    exists u. unfold run in H.
    destruct (eval x u (execute x u (bindings p)) (guard p)); congruence.
Qed.
End Interpretation.
