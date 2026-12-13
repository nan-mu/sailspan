(** The finite scan computes an exact position and a separate hit bit. *)
From Stdlib Require Import ZArith List Bool Lia.
From Sailspan.membership Require Import Bits Table.
Import ListNotations.
Open Scope Z_scope.

Definition result := (bool * Z)%type.
Definition empty : result := (false,0).
Definition join (a b:result) : result :=
  (fst a || fst b, Z.lor (snd a) (snd b)).
Definition contribution q c :=
  let h := select_bit (live c) (key c) q in
  (h, masked (position c) h).
Definition step q a c := join a (contribution q c).
Definition scan t q := fold_left (step q) t empty.
Definition answer (r : option cell) : result :=
  match r with None => empty | Some c => (true,position c) end.

Lemma join_assoc a b c : join a (join b c) = join (join a b) c.
Proof. unfold join. simpl. now rewrite orb_assoc,Z.lor_assoc. Qed.

Lemma join_empty a : join a empty = a /\ join empty a = a.
Proof.
  destruct a as [b z]. unfold empty, join. simpl.
  now rewrite orb_false_r, Z.lor_0_r.
Qed.

Lemma scan_acc t q a : fold_left (step q) t a = join a (scan t q).
Proof.
  induction t as [|c t IH] in a |- *.
  - symmetry. apply join_empty.
  - change (fold_left (step q) t (step q a c) =
        join a (fold_left (step q) t (join empty (contribution q c)))).
    rewrite (proj2 (join_empty _)).
    rewrite (IH (step q a c)),(IH (contribution q c)).
    unfold step. now rewrite join_assoc.
Qed.

Lemma scan_cons c t q : scan (c::t) q = join (contribution q c) (scan t q).
Proof.
  unfold scan at 1. simpl. rewrite scan_acc.
  unfold step at 1. now rewrite (proj2 (join_empty _)).
Qed.

Lemma layout_cons c t : layout (c::t) ->
  valid c /\ ~ In (position c) (map position t) /\ layout t.
Proof.
  intros [V N]. inversion V; subst. simpl in N.
  apply NoDup_cons_iff in N. unfold layout. tauto.
Qed.

Lemma contribution_exact c q : valid c -> word q ->
  contribution q c =
    if live c && (key c =? q) then (true,position c) else empty.
Proof.
  intros [P K] Q. unfold contribution.
  rewrite select_bit_correct,masked_correct by assumption.
  now destruct (live c && (key c =? q)).
Qed.

Theorem scan_exact t q :
  layout t -> legal t -> word q -> scan t q = answer (member t q).
Proof.
  induction t as [|c t IH]; [easy|].
  intros H L Q. apply layout_cons in H as [W [_ H]].
  apply cons_legal in L as [L F].
  rewrite scan_cons, contribution_exact, IH by assumption.
  unfold member at 2. simpl.
  destruct (live c && (key c =? q)) eqn:E.
  - rewrite andb_true_iff,Z.eqb_eq in E. destruct E as [A K].
    assert (member t q = None) as M by
      (apply member_none; rewrite <- K; now apply F).
    rewrite M. apply join_empty.
  - apply join_empty.
Qed.

Theorem hit_exact t q c : layout t -> legal t -> word q -> binds t q c ->
  scan t q = (true,position c).
Proof.
  intros H L Q B. rewrite scan_exact, (proj2 (member_exact t q c L) B)
    by assumption. reflexivity.
Qed.

Theorem miss_exact t q : layout t -> legal t -> word q ->
  (fst (scan t q) = false <-> ~ In q (keys t)).
Proof.
  intros H L Q. rewrite scan_exact, <- member_none by assumption.
  destruct (member t q); simpl; intuition discriminate.
Qed.
