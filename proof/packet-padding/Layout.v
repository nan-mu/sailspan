From Stdlib Require Import List Arith Lia.
From Sailspan.Lengths Require Import Packets.
Set Implicit Arguments.

(* One environment and precisely the visible payload. F contains all
   non-packet parameters, including the initial external world. *)
Definition logical (F B : Type) := (F * list B)%type.

Record rules (F B : Type) := Rules {
  capacity : nat;
  pin : nat -> option B;
  default_byte : B;
  permitted : logical F B -> Prop
}.

Section Layout.
Context {F B : Type}.
Local Abbreviation X := (packet F B).
Local Abbreviation V := (logical F B).

Definition count (p : V) := length (snd p).
Definition erase (x : X) : V :=
  (params x, map (cells x) (seq 0 (size x))).

Lemma count_erase x : count (erase x) = size x.
Proof. unfold count, erase. cbn. now rewrite length_map, length_seq. Qed.

Lemma erase_cell x i d :
  i < size x -> nth i (snd (erase x)) d = cells x i.
Proof.
  intros H. cbn. rewrite (@nth_indep B _ _ d (cells x 0)) by
    (rewrite length_map, length_seq; exact H).
  now rewrite map_nth, seq_nth.
Qed.

Theorem erase_iff x y :
  erase x = erase y <-> size x = size y /\ compatible x y.
Proof.
  split.
  - intros E.
    assert (S : size x = size y) by
      (rewrite <- !count_erase; now rewrite E).
    split; [exact S|]. split; [exact (f_equal fst E)|].
    intros i H.
    rewrite <- (erase_cell x (i:=i) (cells x 0)), <- (erase_cell y (i:=i) (cells x 0)) by lia.
    now rewrite E.
  - intros [S [P C]]. unfold erase. rewrite S, P.
    f_equal. apply map_ext_in. intros i H. apply in_seq in H. apply C. lia.
Qed.

(* Only cells below capacity can be pinned. Other constraints concern
   the logical packet. Padding correlated with secret state is excluded. *)
Variable c : rules F B.

Definition fallback i :=
  match pin c i with Some b => b | None => default_byte c end.

Definition pad (v : V) : X :=
  Packet (fst v) (count v) (fun i => nth i (snd v) (fallback i)).
Definition normalize x := pad (erase x).

Definition legal (x : X) :=
  size x <= capacity c /\ permitted c (erase x) /\
  forall i b, i < capacity c -> pin c i = Some b -> cells x i = b.

Definition allowed (v : V) :=
  count v <= capacity c /\ permitted c v /\
  forall i b, i < count v -> pin c i = Some b ->
    nth i (snd v) (default_byte c) = b.

Lemma erase_pad v : erase (pad v) = v.
Proof.
  destruct v as [f bs]. unfold erase at 1. cbn. f_equal.
  apply nth_ext with (d := default_byte c) (d' := default_byte c).
  - now rewrite length_map, length_seq.
  - intros i I. rewrite length_map, length_seq in I.
    rewrite (@nth_indep B _ _ (default_byte c) (nth 0 bs (fallback 0))) by
      (rewrite length_map, length_seq; exact I).
    rewrite (@map_nth nat B (fun j => nth j bs (fallback j)) _ 0 i), seq_nth by exact I. now apply nth_indep.
Qed.

Corollary erase_normalize x : erase (normalize x) = erase x.
Proof. apply erase_pad. Qed.

Corollary idempotent x : normalize (normalize x) = normalize x.
Proof. unfold normalize at 1. now rewrite erase_normalize. Qed.

Theorem normalize_exact x i :
  cells (normalize x) i =
  if i <? size x then cells x i else fallback i.
Proof.
  change (cells (normalize x) i) with (nth i (snd (erase x)) (fallback i)).
  destruct (i <? size x) eqn:E.
  - apply Nat.ltb_lt in E. now apply erase_cell.
  - apply Nat.ltb_ge in E. apply nth_overflow.
    now rewrite <- (count_erase x) in E.
Qed.

Lemma erase_allowed x : legal x -> allowed (erase x).
Proof.
  intros (S & A & P). unfold allowed. rewrite count_erase.
  split; [auto|]. split; [auto|]. intros i b I E.
  rewrite erase_cell by exact I. apply P; auto. lia.
Qed.

Lemma pad_legal v : allowed v -> legal (pad v).
Proof.
  intros (S & A & P). unfold legal. rewrite erase_pad.
  split; [exact S|]. split; [exact A|]. intros i b I E.
  cbn. destruct (Nat.lt_ge_cases i (count v)) as [L|L].
  - rewrite (@nth_indep B _ _ _ (default_byte c)) by exact L. now apply P.
  - rewrite nth_overflow by exact L. unfold fallback. now rewrite E.
Qed.

Theorem legal_normalize x : legal x -> legal (normalize x).
Proof. intros L. apply pad_legal. now apply erase_allowed. Qed.

Theorem allowed_iff v : allowed v <-> exists x, legal x /\ erase x = v.
Proof.
  split.
  - intro A. exists (pad v). split; [now apply pad_legal|apply erase_pad].
  - intros (x & L & <-). now apply erase_allowed.
Qed.

Definition shared (u v : V) :=
  fst u = fst v /\ forall i, i < Nat.min (count u) (count v) ->
    nth i (snd u) (default_byte c) = nth i (snd v) (default_byte c).

Theorem compatibility x y :
  shared (erase x) (erase y) <-> compatible x y.
Proof.
  unfold shared. rewrite !count_erase.
  split; intros [P H]; split; [exact P| |exact P|].
  - intros i I. specialize (H i I). now rewrite !erase_cell in H by lia.
  - intros i I. rewrite !erase_cell by lia. now apply H.
Qed.

End Layout.
