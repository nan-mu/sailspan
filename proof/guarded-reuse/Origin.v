(** A byte source is an occurrence in the selected history. Replaying the
    same writes after a different past requires new occurrence positions.
    Keys can include an object, a logical index and a byte offset. *)
From Stdlib Require Import List Arith Lia.
From Sailspan.reuse Require Import Cut.
Import ListNotations.
Set Implicit Arguments.

Section Origins.
Context {Key Byte E : Type}.
Variable writes : Key -> E -> option Byte.

Fixpoint latest k (w : list E) : option (nat * Byte) :=
  match w with
  | [] => None
  | e::tl =>
      match latest k tl with
      | Some (i,b) => Some (S i,b)
      | None => option_map (fun b => (0,b)) (writes k e)
      end
  end.

Definition wrote w i k v :=
  exists e, nth_error w i = Some e /\ writes k e = Some v.
Definition final_write w i k v :=
  wrote w i k v /\ forall j b, wrote w j k b -> j <= i.

Lemma no_writer w k :
  latest k w = None <-> forall i b, ~ wrote w i k b.
Proof.
  induction w as [|e w IH]; simpl.
  - split; [|easy]. intros _ [|i] b [u [H _]]; discriminate.
  - destruct (latest k w) as [[j z]|] eqn:L.
    + split; [discriminate|]. intro H. assert (B : Some (j,z) = @None (nat * Byte)).
      { apply IH. intros i b [u [N W]]. apply (H (S i) b). now exists u. }
      discriminate.
    + destruct (writes k e) as [b|] eqn:W; simpl.
      * split; [discriminate|]. intro H. exfalso. apply (H 0 b). now exists e.
      * split; [|easy]. intros _ [|i] b [u [N H]].
        -- simpl in N. inversion N; subst. congruence.
        -- apply (proj1 IH eq_refl i b). now exists u.
Qed.

Lemma latest_sound k w i b :
  latest k w = Some (i,b) -> final_write w i k b.
Proof.
  induction w as [|e w IH] in i |- *; simpl; [discriminate|].
  destruct (latest k w) as [[n v]|] eqn:L.
  - intro H. inversion H; subst. specialize (IH _ eq_refl).
    destruct IH as [[a [N W]] D]. split.
    + now exists a.
    + intros [|j] c [a' [N' W']]; [lia|]. apply le_n_S.
      apply (D _ c). now exists a'.
  - destruct (writes k e) as [v|] eqn:W; simpl; [|discriminate].
    intro H. inversion H; subst. split.
    + now exists e.
    + intros [|j] c [a' [N' W']]; [lia|]. exfalso.
      apply (proj1 (no_writer w k) L j c). now exists a'.
Qed.

Theorem latest_exact k w i b :
  latest k w = Some (i,b) <-> final_write w i k b.
Proof.
  split; [apply latest_sound|]. intros [A D].
  destruct (latest k w) as [[j c]|] eqn:L.
  - destruct (latest_sound k w L) as [B F].
    specialize (D _ _ B). specialize (F _ _ A).
    assert (i=j) by lia; subst j.
    destruct A as [x [N W]], B as [y [N' W']].
    assert (x=y) by congruence; subst. congruence.
  - exfalso. exact (proj1 (no_writer w k) L i b A).
Qed.

Definition rebase k past after :=
  match latest k after with
  | Some (i,b) => Some (length past + i,b)
  | None => latest k past
  end.

Theorem latest_append k past after :
  latest k (past ++ after) = rebase k past after.
Proof.
  unfold rebase. induction past as [|e past IH]; simpl.
  - now destruct (latest k after) as [[]|].
  - rewrite IH. now destruct (latest k after) as [[]|].
Qed.

Theorem source_on_each_visit {V} (M : semantics V E)
  G p q D v u k past : aligned G p q D -> paired G v u -> forall n,
  latest k (past ++ fst (run M (firstn n q) u)) =
    rebase k past (fst (run M (firstn n p) v)).
Proof.
  intros A P n. rewrite <- (observed_prefix M A P n). apply latest_append.
Qed.
End Origins.
