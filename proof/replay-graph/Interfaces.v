(** A sufficient gate for same-program reuse. These presentations of
    relations need not be the ones chosen by a concrete producer. *)
From Sailspan.replay Require Export Local.
Import ListNotations.
Set Implicit Arguments.

Record formula := Formula { arity : nat; alternatives : list arm }.
Record profile := Profile {
    global_input : formula;
    previous_output : option formula
}.

Definition formula_ok (a b : formula) :=
  Nat.eqb (arity a) (arity b) && complete (arity a) (alternatives a) (alternatives b).

Definition profile_ok (p q : profile) :=
  formula_ok (global_input p) (global_input q) &&
  match previous_output p, previous_output q with
  | None, None => true
  | Some a, Some b => formula_ok a b
  | _, _ => false
  end.

Lemma in_both {A : Type} (a b : list A) (v : A) :
  Permutation a b -> (In v a <-> In v b).
Proof. intro H. split; eapply Permutation_in; now auto using Permutation_sym. Qed.

Section Interfaces.
Context {V E X : Type} (M : semantics V E) (default : V).

(** Bindings may admit any number of internal assignments for one
    original input. Project the entire live output tuple in one step. *)
Definition yields (f : formula) (u y : list V) :=
  length u = arity f /\
  exists r, In r (enabled M default u (alternatives f)) /\ values r = y.

Definition global (bind : X -> list V -> Prop) (p : profile) (x : X) (s : list V) :=
  exists u, bind x u /\ yields (global_input p) u s.

(** None identifies an actual initial entry. It differs from an
    impossible predecessor and from a predecessor that writes no fields. *)
Definition prior (p : profile) (z : option (list V)) :=
  match previous_output p, z with
  | None, None => True
  | Some f, Some v => exists u, yields f u v
  | _, _ => False
  end.

Lemma formula_correct a b : formula_ok a b = true ->
  forall u s, yields a u s <-> yields b u s.
Proof.
  unfold formula_ok, yields. rewrite andb_true_iff, Nat.eqb_eq.
  intros [D C] u s. rewrite <- D.
  destruct (Nat.eq_dec (length u) (arity a)) as [L|L]; [|tauto].
  rewrite <- L in C.
  pose proof (complete_family M default u _ _ C) as P.
  split; intros [_ [r [H R]]]; split; auto; exists r;
    split; auto; now apply (in_both r P).
Qed.

Theorem gate_sound p q : profile_ok p q = true ->
  (forall bind x s, global bind p x s <-> global bind q x s) /\
  (forall z, prior p z <-> prior q z).
Proof.
  unfold profile_ok. rewrite andb_true_iff. intros [G L]. split.
  - intros bind x s. unfold global. split; intros [u [B A]]; exists u;
      split; auto; now apply (formula_correct _ _ G).
  - intro z. unfold prior.
    destruct (previous_output p), (previous_output q), z; try discriminate; try tauto.
    split; intros [u U]; exists u; now apply (formula_correct _ _ L).
Qed.

(** A replacement keeps the receiving prefix as a function of the
    original input and the complete state. The gate gives support at the
    donor. It never replaces the receiving prefix with the donor's. *)
Theorem donor_support {H : Type} bind p q
    (past : X -> H -> list V -> Prop)
    (reachable : forall x h s, past x h s -> global bind p x s)
    (G : profile_ok p q = true) (x : X) (h : H) (s : list V) :
  past x h s <-> past x h s /\ global bind q x s.
Proof.
  split; [intro A; split; auto|tauto].
  apply (proj1 (gate_sound _ _ G) bind x s). now apply (reachable x h).
Qed.
End Interfaces.
