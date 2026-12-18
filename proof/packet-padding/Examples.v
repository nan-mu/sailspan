From Stdlib Require Import List Bool Lia Arith.
From Sailspan.Lengths Require Import Coverage Packets.
From Sailspan.Padding Require Import Layout Independence Descent Access AtLength.
Import ListNotations.

Local Abbreviation X := (packet unit bool).
Definition room : rules unit bool := Rules 1 (fun _ => None) false (fun _ => True).
Definition blank (b : bool) : X := Packet tt 0 (fun _ => b).

Lemma blank_legal b : legal room (blank b).
Proof. repeat split; cbn; auto; intros; discriminate. Qed.

Definition split_row (r : bool) (x : X) := Bool.eqb r (cells x 0).
Definition identity (r : bool) (_ : X) := r.
Definition coarse (_ : bool) (_ : X) := true.

Example branch_observable :
  counter room [true;false] split_row identity Bool.eqb (blank true) = true.
Proof. reflexivity. Qed.

Example identical_actions :
  counter room [true;false] split_row coarse Bool.eqb (blank true) = false.
Proof. reflexivity. Qed.

Example byte_now_visible :
  counter room [true;false] split_row identity Bool.eqb
    (Packet tt 1 (fun _ => true)) = false.
Proof. reflexivity. Qed.

Definition pinned : rules unit bool :=
  Rules 1 (fun _ => Some true) false (fun _ => True).

Example keep_pin :
  legal pinned (blank true) /\ ~ legal pinned (blank false) /\
  cells (normalize pinned (blank true)) 0 = true.
Proof.
  split.
  - repeat split; cbn; auto. intros i b _ H. now inversion H.
  - split; [|reflexivity]. intros (_ & _ & H).
    specialize (H 0 true (Nat.lt_0_succ 0) eq_refl). discriminate.
Qed.

(* A real counterexample to the one-sided criterion without determinism.
   The normalized completion has both results, the other has only one. *)
Definition either (x : X) (v : bool) := v = false \/ cells x 0 = false.

Lemma ordinary_forward x :
  legal room x -> cells x 0 = false -> cells (normalize room x) 0 = false.
Proof.
  intros _ H. rewrite normalize_exact. destruct (Nat.ltb _ _); auto.
Qed.

Example nondeterministic :
  (forall x, legal room x -> exists k, either x k) /\
  into_normal room either /\ ~ independent room either.
Proof.
  split; [intros; exists false; now left|]. split.
  - intros x L v [V|P]; [now left|]. right. now apply ordinary_forward.
  - intro I. destruct (I _ _ (blank_legal false) (blank_legal true)
      eq_refl true (or_intror eq_refl)) as [E|E]; discriminate.
Qed.

Definition partial (x : X) (v : bool) := v = true /\ cells x 0 = false.

Example stuck :
  (forall x k j, partial x k -> partial x j -> k = j) /\
  into_normal room partial /\ ~ independent room partial.
Proof.
  split; [intros x k j [-> _] [-> _]; reflexivity|]. split.
  - intros x L v [V P]. split; [exact V|now apply ordinary_forward].
  - intro I. destruct (I _ _ (blank_legal false) (blank_legal true)
      eq_refl true (conj eq_refl eq_refl)) as [_ E]. discriminate.
Qed.

(* Both functions are insensitive to padding in their own domains.
   An explicit dependency on the allocation size defeats transfer. *)
Definition leak (c : rules unit bool) (x : X) (v : nat) :=
  legal c x /\ v = capacity c.

Lemma local_only c : independent c (leak c).
Proof. intros x y _ L _ k [_ H]. split; assumption. Qed.

Example different_capacities :
  independent room (leak room) /\
  independent (restrict room 0) (leak (restrict room 0)) /\
  logical_classes room (leak room) (tt,[]) 1 /\
  ~ logical_classes (restrict room 0) (leak (restrict room 0)) (tt,[]) 1.
Proof.
  split; [apply local_only|]. split; [apply local_only|]. split.
  - assert (L : allowed room (tt,[])).
    { repeat split; cbn; auto; intros; lia. }
    split; [exact L|]. split; [now apply pad_legal|reflexivity].
  - intros [_ [_ E]]. discriminate.
Qed.

(* Erasing only the ending is unsound. A write, reload and an event
   precede the first out-of-bounds read, even on the faulting run. *)
Definition example : @command bool nat bool :=
  Store 0 true (Load 0 (fun b : bool => Emit (if b then 3 else 4)
    (Load 1 (fun b => Return b)))).

Example before_fault :
  run example (Packet tt 1 (fun _ => false))
    [Written 0 true; Read 0 true; Report 3] (ReadFault 1) (tt,[true]).
Proof.
  apply Stored; [auto|]. apply Loaded; [auto|].
  apply Emitted.
  exact (@DeniedLoad unit bool nat bool 1 (fun b => Return b)
    (store (Packet tt 1 (fun _ => false)) 0 true) (Nat.le_refl 1)).
Qed.
