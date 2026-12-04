From Stdlib Require Import List NArith Bool Arith.
From Sailspan Require Import BlockSummary.
Import ListNotations.

Section Dependencies.
Context {slot : Type} (eq_slot : forall a b : slot, {a=b}+{a<>b}).
Variable bits : slot -> N.
Definition agreement (ls : list slot) (s t : @state slot) :=
  forall l, In l ls -> s l = t l.
Definition sources (d : slot -> list slot) (a : @operand slot) :=
  match a with read q => d q | imm _ => [] end.
Definition accumulate d (i : @assignment slot) :=
  put eq_slot d (dst i) (sources d (lhs i) ++ sources d (rhs i)).
Definition dependencies (code : list (@assignment slot)) :=
  fold_left accumulate code (fun q => [q]).

Lemma operand_agrees d s t (x y : @state slot) a :
  (forall l, agreement (d l) s t -> x l = y l) ->
  agreement (sources d a) s t -> source_value x a = source_value y a.
Proof. destruct a; simpl; auto. Qed.

Theorem transfer_sound code s t l :
  agreement (dependencies code l) s t ->
  source_block eq_slot bits code s l = source_block eq_slot bits code t l.
Proof.
  assert (H : forall is d x y,
    (forall l, agreement (d l) s t -> x l = y l) ->
    forall q, agreement (fold_left accumulate is d q) s t ->
    source_block eq_slot bits is x q = source_block eq_slot bits is y q).
  { induction is as [|i is IH]; simpl; intros d x y Hxy; [apply Hxy|].
    apply IH. intro q. unfold accumulate, source_step, put.
    destruct (eq_slot q (dst i)); [|apply Hxy].
    intro Hab. unfold agreement in Hab.
    assert (pick : forall a, a = lhs i \/ a = rhs i ->
            source_value x a = source_value y a).
    { intros a [Ea|Ea]; subst a; eapply operand_agrees; [exact Hxy| |exact Hxy|];
        intros u Hu; apply Hab, in_or_app; auto. }
    now rewrite (pick (lhs i) (or_introl eq_refl)), (pick (rhs i) (or_intror eq_refl)). }
  apply H. intros q Hq. apply Hq. now left.
Qed.

Definition includesb (seen needed : list slot) :=
  forallb (fun q => if in_dec eq_slot q seen then true else false) needed.
Lemma includes_spec seen needed : includesb seen needed = true <-> incl needed seen.
Proof.
  unfold includesb. rewrite forallb_forall. unfold incl.
  split; intros H q Hq; specialize (H q Hq); destruct (in_dec eq_slot q seen);
    auto; discriminate.
Qed.

(* A successful check is a post-fixed point for every live exit slot, and
   contains the caller's seeds. Fuel limits the search, never the claim. *)
Fixpoint close (next : slot -> list slot) (fuel : nat) (seen : list slot) :=
  let needed := flat_map next seen in
  if includesb seen needed then Some seen else
    match fuel with
    | 0 => None
    | S n => close next n (nodup eq_slot (seen ++ needed))
    end.
Theorem close_sound next fuel seed result :
  close next fuel seed = Some result ->
  incl seed result /\ forall q, In q result -> incl (next q) result.
Proof.
  revert seed. induction fuel as [|f IH]; intros seed Hr; simpl in Hr;
    destruct (includesb seed (flat_map next seed)) eqn:Htest;
    try discriminate.
  all: try (inversion Hr; subst; split; [apply incl_refl|];
    intros q Hq x Hx; apply includes_spec in Htest;
    apply Htest, in_flat_map; now exists q).
  apply IH in Hr as [Ha Hb]. split; [|exact Hb].
  intros q Hq. apply Ha, nodup_In, in_or_app; auto.
Qed.

Theorem loop_agreement code fuel seeds live s t :
  close (dependencies code) fuel seeds = Some live ->
  agreement live s t ->
  agreement live (source_block eq_slot bits code s) (source_block eq_slot bits code t).
Proof.
  intros Hr Hsame q Hq. apply transfer_sound.
  destruct (close_sound _ _ _ _ Hr) as [_ Hclosed].
  intros r Hin. apply Hsame, (Hclosed q Hq), Hin.
Qed.

Definition preserved (code : list (@assignment slot)) (q : slot) :=
  let '(m,_) := compile_block eq_slot bits code in
  match m q with
  | entry r => if eq_slot q r then true else false
  | _ => false
  end.

Theorem preserved_sound code q s :
  preserved code q = true -> source_block eq_slot bits code s q = s q.
Proof.
  unfold preserved. pose proof (block_correct eq_slot bits code s) as H.
  destruct (compile_block eq_slot bits code) as [m ns].
  destruct H as (vs & _ & Hm). specialize (Hm q).
  destruct (m q) as [r| |]; try discriminate.
  destruct (eq_slot q r); [subst|discriminate]. simpl in Hm. congruence.
Qed.
End Dependencies.

Print Assumptions transfer_sound.
Print Assumptions close_sound.
Print Assumptions loop_agreement.
Print Assumptions preserved_sound.
