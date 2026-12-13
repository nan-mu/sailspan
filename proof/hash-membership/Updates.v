(** The pointed-to value may change without invalidating the business key. *)
From Stdlib Require Import ZArith List Bool Lia.
From Sailspan.membership Require Import Bits Table Scan Layout.
Import ListNotations.
Open Scope Z_scope.

Definition observed t q := option_map contents (member t q).
Definition models t (m : Z -> option Z) :=
  forall k v, word k ->
  (m k = Some v <-> exists c, binds t k c /\ contents c = v).

Theorem model_read t m b k :
  area b -> layout t -> legal t -> models t m -> word k ->
  read b t k = m k.
Proof.
  intros A H L M K. rewrite read_exact by assumption.
  destruct (member t k) as [c|] eqn:E.
  - symmetry. apply M; [exact K|]. exists c.
    split; [exact (member_some _ _ _ E)|easy].
  - destruct (m k) as [v|] eqn:B; [|easy].
    apply (proj1 (M _ _ K)) in B as [c [C _]].
    apply (proj2 (member_exact _ _ _ L)) in C. congruence.
Qed.

Definition change (b p:Z) (f:Z->Z) (c:cell) :=
  Cell (position c) (live c) (key c)
    (if address b (position c) =? p then f (contents c) else contents c).
Definition commit b t q f := map (change b (pointer b t q) f) t.
Definition update (m : Z -> option Z) q f k :=
  if k =? q then option_map f (m k) else m k.

Lemma structural b p f t :
  map position (map (change b p f) t) = map position t /\
  keys (map (change b p f) t) = keys t.
Proof.
  unfold keys. induction t as [|c t IH]; [easy|].
  destruct IH as [P K]. simpl. rewrite P. destruct (live c); simpl; now rewrite K.
Qed.

Theorem commit_valid b t q f :
  layout t -> legal t -> layout (commit b t q f) /\ legal (commit b t q f).
Proof.
  intros [V P] L. unfold commit,layout,legal.
  destruct (structural b (pointer b t q) f t) as [E K]. rewrite E,K.
  split; [split|]; try assumption. rewrite Forall_map. exact V.
Qed.

Lemma changed_member b p f t k :
  member (map (change b p f) t) k = option_map (change b p f) (member t k).
Proof.
  unfold member. induction t as [|c t IH]; [easy|].
  simpl. destruct (live c && (key c =? k)); [easy|exact IH].
Qed.

Lemma pointed_to b t q k c : area b -> layout t -> legal t ->
  word q -> member t k = Some c ->
  (address b (position c) = pointer b t q <-> k = q).
Proof.
  intros A H L Q E.
  pose proof (member_some _ _ _ E) as [I [_ K]].
  pose proof (proj1 (valid_in _ _ H I)) as W.
  unfold pointer. rewrite scan_exact by assumption. split.
  - destruct (member t q) as [d|] eqn:D; cbn [answer empty].
    + apply member_some in D as [J [_ R]]. intro F.
      apply (proj1 (address_injective b _ _ A W (proj1 (valid_in _ _ H J)))) in F.
      pose proof (pos_unique _ _ _ H I J F). congruence.
    + pose proof (address_range b _ A W). lia.
  - intros <-. now rewrite E.
Qed.

Theorem update_exact b t q f k :
  area b -> layout t -> legal t -> word q ->
  observed (commit b t q f) k = update (observed t) q f k.
Proof.
  intros A H L Q. unfold observed,commit,update.
  rewrite changed_member. destruct (member t k) as [c|] eqn:E.
  - pose proof (pointed_to b t q k c A H L Q E) as P.
    cbn [option_map contents change].
    destruct (address b (position c) =? pointer b t q) eqn:B, (k =? q) eqn:C;
      try reflexivity.
    + apply Z.eqb_eq in B. apply Z.eqb_neq in C. tauto.
    + apply Z.eqb_neq in B. apply Z.eqb_eq in C. tauto.
  - destruct (k =? q); reflexivity.
Qed.

Lemma represents_observed t : legal t -> models t (observed t).
Proof.
  intros L k v _. unfold observed. split.
  - destruct (member t k) as [c|] eqn:E; [|discriminate].
    intro V. exists c. split; [exact (member_some _ _ _ E)|now inversion V].
  - intros [c [B <-]]. rewrite (proj2 (member_exact _ _ _ L) B). easy.
Qed.

Theorem update_representation b t m q f :
  area b -> layout t -> legal t -> models t m -> word q ->
  models (commit b t q f) (update m q f).
Proof.
  intros A H L M Q k v K.
  destruct (commit_valid b t q f H L) as [_ N].
  rewrite <- (represents_observed _ N k v K),update_exact by assumption.
  pose proof (model_read t m b k A H L M K) as E.
  rewrite read_exact in E by assumption. unfold update, observed. now rewrite E.
Qed.

(** Two independently chosen layouts represent the same logical map
    through a lookup, an update at the result, and a later query. *)
Theorem lookup_update_lookup b t b' t' m q f k :
  area b -> layout t -> legal t -> models t m ->
  area b' -> layout t' -> legal t' -> models t' m -> word q -> word k ->
  (read b t q, read b (commit b t q f) k) =
  (read b' t' q, read b' (commit b' t' q f) k).
Proof.
  intros A H L M A' H' L' M' Q K.
  destruct (commit_valid b t q f H L) as [C D].
  destruct (commit_valid b' t' q f H' L') as [C' D'].
  rewrite (model_read _ _ _ _ A H L M Q),(model_read _ _ _ _ A' H' L' M' Q).
  rewrite (model_read _ _ _ _ A C D (update_representation b t m q f A H L M Q) K).
  now rewrite (model_read _ _ _ _ A' C' D' (update_representation b' t' m q f A' H' L' M' Q) K).
Qed.
