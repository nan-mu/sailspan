From Stdlib Require Import List Arith Lia.
From Sailspan.abstraction Require Import Execution Locals.
Import ListNotations.

Section Slots.
Context {L V : Type}.

Lemma numbered (e : expr L V) offset :
  uses (number offset e) = seq offset (length (uses e)).
Proof.
  revert offset. induction e; intros offset; simpl; try reflexivity.
  now rewrite IHe1, IHe2, length_app, seq_app.
Qed.

Theorem fresh (es : list (expr L V)) offset :
  sources (number_all offset es) = seq offset (length (sources es)).
Proof.
  unfold sources. revert offset. induction es; intros offset; simpl; [reflexivity|].
  now rewrite numbered, IHes, length_app, seq_app.
Qed.

Theorem fresh_at (es : list (expr L V)) offset n :
  nth_error (sources (number_all offset es)) n =
  if n <? length (sources es) then Some (offset + n) else None.
Proof. rewrite fresh. apply nth_error_seq. Qed.

Theorem disjoint (es fs : list (expr L V)) offset n :
  In n (sources (number_all offset es)) ->
  ~ In n (sources (number_all (offset + length (sources es)) fs)).
Proof. rewrite !fresh, !in_seq. lia. Qed.

(* Slot identity and physical source identity are distinct obligations. *)
Theorem compiled_slots {K : signature} {W D : Type}
    (es : list (expr L V)) (op : primitive K V W D) :
  let c := compile_rule (es,op) in
  NoDup (sources (operands c)) /\
  (forall n, In n (sources (operands c)) <-> n < length (locations c)) /\
  map (nth_error (locations c)) (sources (operands c)) = map (@Some L) (sources es).
Proof.
  simpl. split; [rewrite fresh; apply seq_NoDup|]. split; [|apply mapping_exact].
  intros n. rewrite fresh, in_seq. lia.
Qed.
End Slots.
