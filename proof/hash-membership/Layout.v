(** Private addresses and exact dereference in each architecture's layout. *)
From Stdlib Require Import ZArith List Bool Lia.
From Sailspan.membership Require Import Bits Table Scan.
Import ListNotations.
Open Scope Z_scope.

(** Reserve enough room for the maximum table, at a non-null 32-bit
    base. This sufficient condition also works for a 64-bit address. *)
Definition area b := 0 < b /\ b + 256 * 8 <= 2^32.
Definition address (b i : Z) := (b + i * 8) mod 2^64.
Definition pointer b t q :=
  let '(hit, i) := scan t q in if hit then address b i else 0.
Definition locate b t p := find (fun c => address b (position c) =? p) t.
Definition read b t q := option_map contents (locate b t (pointer b t q)).

Lemma address_value b i : area b -> slot i -> address b i = b + i * 8.
Proof.
  unfold area,slot,address. intros. apply Z.mod_small. lia.
Qed.

Lemma address_range b i : area b -> slot i ->
  0 < address b i /\ b <= address b i /\ address b i + 8 <= 2^32.
Proof.
  intros A I. rewrite address_value by assumption. unfold area,slot in *. lia.
Qed.

Lemma address_injective b i j : area b -> slot i -> slot j ->
  (address b i = address b j <-> i = j).
Proof. intros. rewrite !address_value by assumption. lia. Qed.

Lemma intervals_disjoint b i j : area b -> slot i -> slot j -> i <> j ->
  address b i + 8 <= address b j \/ address b j + 8 <= address b i.
Proof. intros. rewrite !address_value by assumption. lia. Qed.

Lemma valid_in t c : layout t -> In c t -> valid c.
Proof. intros [H _]. now apply Forall_forall. Qed.

Lemma pos_unique t c d : layout t -> In c t -> In d t ->
  position c = position d -> c = d.
Proof.
  induction t as [|a t IH]; [easy|].
  intros H I J E. apply layout_cons in H as [_ [F H]].
  destruct I as [I|I], J as [J|J].
  - congruence.
  - subst c. exfalso. apply F. rewrite E. now apply in_map.
  - subst d. exfalso. apply F. rewrite <- E. now apply in_map.
  - now apply IH.
Qed.

Lemma locate_exact b t c : area b -> layout t -> In c t ->
  locate b t (address b (position c)) = Some c.
Proof.
  intros A H I.
  destruct (locate b t (address b (position c))) as [d|] eqn:E.
  - apply find_some in E as [J P]. apply Z.eqb_eq in P.
    f_equal. apply (pos_unique t d c H J I).
    apply (proj1 (address_injective b _ _ A
      (proj1 (valid_in _ _ H J)) (proj1 (valid_in _ _ H I)))). exact P.
  - apply (find_none _ _ E) in I. now rewrite Z.eqb_refl in I.
Qed.

Lemma locate_null b t : area b -> layout t -> locate b t 0 = None.
Proof.
  intros A H. destruct (locate b t 0) as [c|] eqn:E; [|easy].
  apply find_some in E as [I P]. apply Z.eqb_eq in P.
  pose proof (address_range b _ A (proj1 (valid_in _ _ H I))). lia.
Qed.

Theorem pointer_hit b t q c : area b -> layout t -> legal t -> word q -> binds t q c ->
  pointer b t q = b + 8 * position c /\
  0 < pointer b t q /\ pointer b t q + 8 <= 2^32.
Proof.
  intros A H L Q B. unfold pointer. rewrite (hit_exact _ _ c H L Q B).
  pose proof (proj1 (valid_in _ _ H (proj1 B))) as I.
  pose proof (address_value b _ A I). pose proof (address_range b _ A I). lia.
Qed.

Theorem pointer_null b t q : area b -> layout t -> legal t -> word q ->
  (pointer b t q = 0 <-> ~ In q (keys t)).
Proof.
  intros A H L Q. unfold pointer. rewrite scan_exact, <- member_none by assumption.
  destruct (member t q) as [c|] eqn:E; [|easy].
  apply member_some in E. pose proof (address_range b _ A (proj1 (valid_in _ _ H (proj1 E)))).
  simpl. split; [lia|discriminate].
Qed.

Theorem read_exact b t q : area b -> layout t -> legal t -> word q ->
  read b t q = option_map contents (member t q).
Proof.
  intros A H L Q. unfold read, pointer. rewrite scan_exact by assumption.
  destruct (member t q) as [c|] eqn:E.
  - cbn [answer]. apply member_some in E. now rewrite (locate_exact b _ c A H (proj1 E)).
  - cbn [answer empty]. now rewrite (locate_null b t A H).
Qed.
