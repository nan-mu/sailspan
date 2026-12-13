From Stdlib Require Import List Arith Bool.
From Sailspan.Lengths Require Import Coverage.
Import ListNotations.
Set Implicit Arguments.

Inductive reply (A : Type) :=
  | Found (a : A)
  | Absent
  | Unresolved.
Arguments Found {A} _.
Arguments Absent {A}.
Arguments Unresolved {A}.

Definition query (A : Type) := (A -> bool) -> reply A.
Definition excludes {A} (ask : query A) :=
  forall test, ask test = Absent -> forall a, test a = false.

(* A complete search also finds a true witness whenever one exists.
   This stronger property will only be needed for totality. *)
Definition responsive {A} (ask : query A) :=
  forall test, ask test = Absent \/
    exists a, ask test = Found a /\ test a = true.

Inductive report (X K : Type) :=
  | Covered (plans : list (X -> X))
  | Gap (x : X) (k : K)
  | Unknown.
Arguments Covered {X K} _.
Arguments Gap {X K} _ _.
Arguments Unknown {X K}.

Section Search.
Context {X K : Type}.
Variable len : X -> nat.
Variable keep : X -> X -> bool.
Variable lengths : list nat.
Variables source target : X -> K -> bool.

Definition present (R : X -> K -> bool) (x : X) (k : K) := R x k = true.
Definition fits (x y : X) := keep x y = true.
Definition serves (p : X * K) (y : X) :=
  existsb (Nat.eqb (len y)) lengths &&
    keep (fst p) y && target y (snd p).

Lemma serves_iff x k y :
  serves (x,k) y = true <->
  In (len y) lengths /\ fits x y /\ present target y k.
Proof.
  unfold serves, fits, present. cbn [fst snd].
  rewrite !andb_true_iff, existsb_exists.
  split.
  - intros [[(n & I & E) F] T]. apply Nat.eqb_eq in E. now subst n.
  - intros [I [F T]]. repeat split; auto.
    exists (len y). now rewrite Nat.eqb_refl.
Qed.

Definition outstanding (plans : list (X -> X)) (p : X * K) :=
  source (fst p) (snd p) &&
  negb (existsb (fun f => serves p (f (fst p))) plans).

Lemma out_iff plans x k :
  outstanding plans (x,k) = true <->
  present source x k /\ forall f, In f plans -> serves (x,k) (f x) = false.
Proof.
  unfold outstanding, present. cbn [fst snd].
  rewrite andb_true_iff, negb_true_iff, <- not_true_iff_false, existsb_exists.
  split.
  - intros [H N]. split; auto. intros f I. apply not_true_iff_false.
    intro T. apply N. exists f. auto.
  - intros [H W]. split; auto. intros (f & I & T).
    rewrite W in T; auto. discriminate.
Qed.

Variables (ask : query (X*K)) (complete : query X).
Variable build : X -> X -> X -> X.

(* A proposal may depend on the residual model. It is used at every
   input only after testing its length, compatibility and full class. *)
Fixpoint search (fuel : nat) (plans : list (X -> X)) : report X K :=
  match ask (outstanding plans) with
  | Unresolved => Unknown
  | Absent => Covered plans
  | Found p =>
      if outstanding plans p then
        match complete (serves p) with
        | Absent => Gap (fst p) (snd p)
        | Unresolved => Unknown
        | Found y =>
            match fuel with
            | 0 => Unknown
            | S n =>
                let f := build (fst p) y in
                if serves p (f (fst p))
                then search n (f::plans) else Unknown
            end
        end
      else Unknown
  end.

Lemma outstanding_unknown n plans :
  ask (outstanding plans) = Unresolved -> search n plans = Unknown.
Proof. intro Q. destruct n; cbn [search]; now rewrite Q. Qed.

Lemma completions_unknown n plans p :
  ask (outstanding plans) = Found p ->
  outstanding plans p = true -> complete (serves p) = Unresolved ->
  search n plans = Unknown.
Proof. intros Q O C. destruct n; cbn [search]; now rewrite Q, O, C. Qed.

Definition replay (r : report X K) : bool :=
  match r with
  | Covered plans =>
      match ask (outstanding plans) with Absent => true | _ => false end
  | Gap x k =>
      source x k && match complete (serves (x,k)) with
                     | Absent => true | _ => false end
  | Unknown => false
  end.

Definition meaning (r : report X K) :=
  match r with
  | Covered _ => covers len fits lengths (present source) (present target)
  | Gap x k => missing len fits lengths (present source) (present target) x k
  | Unknown => True
  end.

Theorem replay_sound (A : excludes ask) (B : excludes complete) r :
  replay r = true -> meaning r.
Proof.
  destruct r as [plans|x k|]; simpl; [| |discriminate].
  - destruct (ask (outstanding plans)) eqn:Q; try discriminate.
    intros _ x k S.
    specialize (A _ Q (x,k)). unfold outstanding in A.
    cbn [fst snd] in A. unfold present in S.
    rewrite S in A. simpl in A. apply negb_false_iff in A.
    apply existsb_exists in A. destruct A as (f & _ & F).
    exists (f x). now apply serves_iff.
  - rewrite andb_true_iff. intros [S N].
    destruct (complete (serves (x,k))) eqn:C; try discriminate.
    split; [exact S|]. intros (y & Y).
    apply serves_iff in Y. rewrite (B _ C y) in Y. discriminate.
Qed.

Lemma search_replays n plans :
  search n plans = Unknown \/ replay (search n plans) = true.
Proof.
  induction n as [|n IH] in plans |- *; cbn [search];
    destruct (ask (outstanding plans)) as [[x k]| |] eqn:Q;
    try (right; cbn [replay]; now rewrite Q); try (left; reflexivity);
    destruct (outstanding plans (x,k)) eqn:O; try (left; reflexivity);
    destruct (complete (serves (x,k))) as [y| |] eqn:R;
    try (left; reflexivity).
  - right. cbn [fst snd replay]. rewrite R.
    apply out_iff in O. destruct O as [O _]. unfold present in O. now rewrite O.
  - cbn [fst snd]. destruct (serves (x,k) (build x y x)); auto.
  - right. cbn [fst snd replay]. rewrite R.
    apply out_iff in O. destruct O as [O _]. unfold present in O. now rewrite O.
Qed.

Theorem search_sound (A : excludes ask) (B : excludes complete) n plans :
  meaning (search n plans).
Proof.
  destruct (search_replays n plans) as [U|R].
  - rewrite U. exact I.
  - now apply replay_sound.
Qed.

End Search.
