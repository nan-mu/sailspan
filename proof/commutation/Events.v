(** A successful access records the primary transfer and all additional
    state that determined it or changed with it. A label is logical and
    need not be unique. No event or auxiliary value is projected away. *)
From Stdlib Require Import List Bool Arith Strings.Byte.
From Sailspan.commutation Require Import Traces Occurrences Memory.
Import ListNotations.

Inductive direction := Read | Write.

Record access := Access {
  mode : direction;
  primary : block;
  inputs : list block;
  outputs : list block
}.

Definition reads a :=
  match mode a with Read => primary a :: inputs a | Write => inputs a end.
Definition writes a :=
  match mode a with Read => outputs a | Write => primary a :: outputs a end.

Inductive boundary :=
| Helper (number : nat) (arguments : list (list byte)) (dereferenced : list block)
         (result : list byte) (effects : list block) (external_data : list byte)
| Environment (channel : nat) (message : list byte)
| Fault (code : nat) (request : list byte) (partial_commits : list block)
| Return (value : list byte).

Inductive event :=
| Transfer (label : nat) (operation : access)
| Barrier (label : nat) (detail : boundary).

Definition access_dec (a b : access) : {a = b} + {a <> b}.
Proof. decide equality; auto using block_dec, list_eq_dec. decide equality. Defined.
Definition boundary_dec (a b : boundary) : {a = b} + {a <> b}.
Proof. decide equality; auto using Nat.eq_dec, list_eq_dec, block_dec, byte_eq_dec. Defined.
Definition event_dec (a b : event) : {a = b} + {a <> b}.
Proof. decide equality; auto using Nat.eq_dec, access_dec, boundary_dec. Defined.

(** An allowlist of exclusive instances whose independent transfers are
    observed modulo swaps. Shared or unclassified objects default to ordered. *)
Definition policy := list instance.
Definition licensed (p : policy) a :=
  forallb (fun r => if in_dec instance_dec (owner r) p then true else false)
          (reads a ++ writes a).

Definition clear_of a b :=
  separated (writes a) (reads b) && separated (writes a) (writes b).

Definition independent (p : policy) x y :=
  if event_dec x y then false else
  match x, y with
  | Transfer _ a, Transfer _ b =>
      (licensed p a && licensed p b) && (clear_of a b && clear_of b a)
  | _, _ => false
  end.

Lemma independent_self p x : independent p x x = false.
Proof. unfold independent. destruct (event_dec x x); congruence. Qed.

Lemma independent_sym p x y : independent p x y = independent p y x.
Proof.
  unfold independent. destruct (event_dec x y), (event_dec y x); try congruence.
  destruct x, y; simpl; auto. now rewrite (andb_comm (licensed _ _)), (andb_comm (clear_of _ _)).
Qed.

Definition allowed p a :=
  forall r, In r (reads a ++ writes a) -> In (owner r) p.

Lemma licensed_spec p a : licensed p a = true <-> allowed p a.
Proof.
  unfold licensed, allowed. rewrite forallb_forall.
  split; intros H r R; specialize (H r R);
    destruct (in_dec instance_dec (owner r) p); auto; congruence.
Qed.

Definition avoids a b :=
  forall w r, In w (writes a) -> In r (reads b ++ writes b) -> disjoint w r.

Lemma clear_spec a b : clear_of a b = true <-> avoids a b.
Proof.
  unfold clear_of, avoids. rewrite andb_true_iff, !separated_spec.
  split.
  - intros [X Y] w r W R. apply in_app_or in R. destruct R; auto.
  - intros H. split; intros w r W R; apply H; auto using in_or_app.
Qed.

Theorem independent_spec p x y : independent p x y = true <->
  x <> y /\
  match x, y with
  | Transfer _ a, Transfer _ b =>
      (allowed p a /\ allowed p b) /\ (avoids a b /\ avoids b a)
  | _, _ => False
  end.
Proof.
  unfold independent. destruct (event_dec x y) as [E|N].
  - intuition congruence.
  - destruct x, y; try (simpl; intuition congruence).
    rewrite !andb_true_iff, !licensed_spec, !clear_spec. tauto.
Qed.

Definition compare_trace p := accepts event_dec (independent p).

Theorem compare_swaps p u v :
  compare_trace p u v = true <-> swaps (independent p) u v.
Proof. apply accepts_iff_swaps; auto using independent_sym, independent_self. Qed.

Theorem compare_views p u v :
  compare_trace p u v = true <-> ordered event_dec (independent p) u v.
Proof. apply accepts_iff_ordered; auto using independent_sym, independent_self. Qed.

Theorem compare_poset p u v :
  compare_trace p u v = true <-> same_poset event_dec (independent p) u v.
Proof. apply accepts_iff_poset; auto using independent_sym, independent_self. Qed.
