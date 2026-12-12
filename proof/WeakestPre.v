From Stdlib Require Import Bool List NArith.
From Sailspan Require Import BlockSummary.
Import ListNotations.

(* Dijkstra's substitution rule. The expression uses precisely the source
   block's fixed-width arithmetic, including narrowing on moves. *)
Section Substitution.
Context {Slot : Type} (same : forall a b : Slot, {a=b}+{a<>b}) (bits : Slot -> N).
Inductive term :=
| slot (x : Slot) | number (v : N)
| binary (op : operator) (width : N) (left right : term).
Fixpoint eval (s : Slot -> N) e :=
  match e with slot x => s x | number v => v
  | binary op w l r => calc op w (eval s l) (eval s r) end.
Fixpoint substitute x value e :=
  match e with slot q => if same q x then value else e | number _ => e
  | binary op w l r => binary op w (substitute x value l) (substitute x value r) end.
Lemma substitution x value e s :
  eval s (substitute x value e) = eval (put same s x (eval s value)) e.
Proof.
  induction e; simpl; [unfold put; destruct (same x0 x)| |rewrite IHe1,IHe2]; reflexivity.
Qed.

Inductive predicate :=
| truth (b : bool) | equal (l r : term) | both (p q : predicate) | negate (p : predicate).
Fixpoint holds s p :=
  match p with truth b => b | equal l r => N.eqb (eval s l) (eval s r)
  | both l r => andb (holds s l) (holds s r) | negate q => negb (holds s q) end.
Fixpoint replace_in x v p :=
  match p with truth _ => p | equal l r => equal (substitute x v l) (substitute x v r)
  | both l r => both (replace_in x v l) (replace_in x v r)
  | negate q => negate (replace_in x v q) end.
Lemma replace_correct s x v p :
  holds s (replace_in x v p) = holds (put same s x (eval s v)) p.
Proof. induction p; simpl; now rewrite ?substitution, ?IHp1, ?IHp2, ?IHp. Qed.
Definition operand_term (a : @operand Slot) :=
  match a with read x => slot x | imm v => number v end.
Definition rhs_term (i : @assignment Slot) :=
  binary (op i) (bits (dst i)) (operand_term (lhs i)) (operand_term (rhs i)).
Lemma update_rhs i s : eval s (rhs_term i) =
  calc (op i) (bits (dst i)) (source_value s (lhs i)) (source_value s (rhs i)).
Proof. destruct i as [x op [l|l] [r|r]]; reflexivity. Qed.

Inductive command := assign_slot (i : @assignment Slot) | require (p : predicate).
Inductive result := normal (s : Slot -> N) | fault (committed : Slot -> N).
Fixpoint run (code : list command) s :=
  match code with [] => normal s | i::rest =>
    match i with
    | assign_slot a => run rest (source_step same bits a s)
    | require p => if holds s p then run rest s else fault s end end.
(* The fault postcondition is evaluated at the precise failed guard. *)
Fixpoint wp code normal_post fault_post :=
  match code with [] => normal_post | i::rest =>
    let tail := wp rest normal_post fault_post in
    match i with assign_slot a => replace_in (dst a) (rhs_term a) tail
    | require p => negate (both (negate (both p tail)) (negate (both (negate p) fault_post)))
    end end.
Theorem wp_exact code s normal_post fault_post :
  holds s (wp code normal_post fault_post) =
  match run code s with normal t => holds t normal_post | fault t => holds t fault_post end.
Proof.
  revert s. induction code as [|[a|p] rest IH]; intro s; simpl; auto.
  - rewrite replace_correct, update_rhs. apply IH.
  - destruct (holds s p); simpl.
    + rewrite Bool.andb_true_r, Bool.negb_involutive. apply IH.
    + now rewrite Bool.negb_involutive.
Qed.
End Substitution.
Print Assumptions wp_exact.
