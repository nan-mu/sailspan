(** A finite collection of introduced variables. Values may be of any
    inhabited type. Determined variables are total on their support.
    Choice variables have independently inhabited domains. *)
From Stdlib Require Import List Arith.
Import ListNotations.
Set Implicit Arguments.

Definition name := nat.
Definition incl_names (X Y : list name) := forall i, In i X -> In i Y.

Section Declarations.
Context {V : Type}.
Definition env := name -> V.
Definition agrees (X : list name) (v u : env) :=
  forall i, In i X -> v i = u i.

Lemma agree_trans X v u w :
  agrees X v u -> agrees X u w -> agrees X v w.
Proof. unfold agrees. intros A B i I. now rewrite (A _ I), (B _ I). Qed.

Lemma agree_map X v u : agrees X v u -> map v X = map u X.
Proof. apply map_ext_in. Qed.

(** The head of a choice domain is a witness. Other elements need not
    be enumerable. Deterministic bindings may depend on earlier choices. *)
Inductive rule :=
| Choice (head : V) (rest : V -> Prop)
| Total (arguments : list name) (compute : list V -> V).

Record binding := Bind { lhs : name; rhs : rule }.
Definition reads (b : binding) :=
  match rhs b with Choice _ _ => [] | Total xs _ => xs end.
Definition pick (b : binding) (v : env) :=
  match rhs b with Choice x _ => x | Total xs f => f (map v xs) end.
Definition holds (b : binding) (v : env) :=
  match rhs b with
  | Choice x R => v (lhs b) = x \/ R (v (lhs b))
  | Total xs f => v (lhs b) = f (map v xs)
  end.
Definition realizes (bs : list binding) (v : env) :=
  Forall (fun b => holds b v) bs.

Inductive ordered : list name -> list binding -> Prop :=
| ready X : ordered X []
| fresh X b bs : ~ In (lhs b) X -> incl_names (reads b) X ->
    ordered (lhs b :: X) bs -> ordered X (b :: bs).

Lemma holds_agree b v u :
  agrees (lhs b :: reads b) v u -> holds b v -> holds b u.
Proof.
  intro A. pose proof (A _ (or_introl eq_refl)) as E.
  assert (M : map v (reads b) = map u (reads b)).
  { apply agree_map. intros i I. now apply A; right. }
  unfold reads in M. unfold holds. destruct (rhs b); now rewrite <- E, ?M.
Qed.

Lemma holds_old X b v u : incl_names (reads b) X ->
  agrees (lhs b :: X) v u -> holds b v -> holds b u.
Proof.
  intros H A. apply holds_agree. intros i [E|I]; apply A.
  - now left.
  - right. now apply H.
Qed.

Definition assign (v : env) (i : name) (z : V) : env :=
  fun j => if Nat.eq_dec j i then z else v j.
Lemma assign_here v i z : assign v i z i = z.
Proof. unfold assign. now destruct (Nat.eq_dec i i). Qed.
Lemma assign_elsewhere v i z X :
  ~In i X -> agrees X v (assign v i z).
Proof.
  intros N j J. unfold assign. destruct (Nat.eq_dec j i); [subst;tauto|easy].
Qed.

Definition extend b v := assign v (lhs b) (pick b v).

Lemma extend_realizes X b v :
  ~In (lhs b) X -> incl_names (reads b) X ->
  holds b (extend b v).
Proof.
  intros N D. unfold extend,holds,pick. rewrite assign_here.
  destruct (rhs b) as [h R|xs f] eqn:E; [now left|].
  f_equal. apply agree_map. apply assign_elsewhere. intro I. apply N.
  apply D. unfold reads. now rewrite E.
Qed.

Fixpoint build (bs : list binding) v :=
  match bs with [] => v | b::tl => build tl (extend b v) end.

Theorem build_correct X bs : ordered X bs -> forall v,
  agrees X v (build bs v) /\ realizes bs (build bs v).
Proof.
  intros H. induction H as [X|X b bs N D _ IH]; intro v.
  - split; [red;easy|constructor].
  - simpl. destruct (IH (extend b v)) as [A T]. split.
    + eapply agree_trans; [exact (assign_elsewhere v _ (pick b v) X N)|].
      intros i I. now apply A; right.
    + constructor; [|exact T]. eapply holds_old; [exact D|exact A|].
      exact (@extend_realizes X b v N D).
Qed.

(** A prefix can contain any constraints or observations on X.
    The suffix may not impose additional filters on the old valuation. *)
Definition sees (X : list name) (P : env -> Prop) :=
  forall v u, agrees X v u -> P v -> P u.

Theorem extension_iff X bs P :
  ordered X bs -> sees X P ->
  ((exists v, P v /\ realizes bs v) <-> exists v, P v).
Proof.
  intros H S. split.
  - intros [v [A _]]. now exists v.
  - intros [v A]. destruct (build_correct H v) as [E R].
    exists (build bs v). split; [eapply S; eauto|assumption].
Qed.

End Declarations.
