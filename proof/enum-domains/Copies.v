From Stdlib Require Import Arith List.
From Sailspan.Enums Require Import Registry Prefix Types Tuples.
Import ListNotations.

(* The nominal tags of different copies remain distinct. Only when
   comparing private valuations do we transport their carriers. *)
Fixpoint retag (b : nat) (g : shape) : shape :=
  match g with
  | Vector n => Vector n
  | Finite k n => Finite (b,snd k) n
  | Mapping i e => Mapping (retag b i) (retag b e)
  end.

Lemma retag_values b g : values (retag b g) = values g.
Proof.
  induction g; simpl; try reflexivity. now rewrite IHg1, IHg2.
Qed.

Lemma retag_tuple b gs : tuple (map (retag b) gs) = tuple gs.
Proof.
  induction gs as [|g gs IH]; simpl; [reflexivity|].
  now rewrite retag_values, IH.
Qed.

Lemma retag_read a b d s :
  read_sort (local b d) s = option_map (retag b) (read_sort (local a d) s).
Proof.
  induction s as [w|k|i IH e JK]; simpl; [reflexivity| |].
  - unfold local. now destruct (size d k).
  - rewrite IH, JK. now destruct (read_sort (local a d) i), (read_sort (local a d) e).
Qed.

Lemma retag_source a b d block :
  source b d block = option_map (map (retag b)) (source a d block).
Proof.
  unfold source. induction block as [|s ss IH]; simpl; [reflexivity|].
  rewrite IH, (retag_read a b).
  now destruct (read_sort (local a d) s), (collect (read_sort (local a d)) ss).
Qed.

Section Copies.
Context {a : nat} {d : declarations} {block : list sort} {gs : list shape}.
Variable parsed : source a d block = Some gs.

Theorem copy_domain b t :
  recorded b d t -> image b d t block = Some (map (retag b) gs).
Proof.
  intro R. now rewrite (tuple_exact _ _ _ _ R), (retag_source a b), parsed.
Qed.

Theorem copy_type b t hs :
  recorded b d t -> image b d t block = Some hs -> tuple hs = tuple gs.
Proof.
  intros R H. rewrite (copy_domain _ _ R) in H. inversion H; subst.
  apply retag_tuple.
Qed.

(* Both independent copies can be used simultaneously in the extended
   registry. No equalities between their chosen inhabitants are introduced. *)
Theorem copy_pair b c t u v :
  b <> c -> load b d t = Some u -> load c d u = Some v ->
  image b d v block = Some (map (retag b) gs) /\
  image c d v block = Some (map (retag c) gs) /\
  inhabited (tuple gs) /\
  (forall k n, In (k,n) d ->
    exists i j, i <> j /\ slot b d v k = Some i /\ slot c d v k = Some j).
Proof.
  intros D H L. destruct (loaded _ _ _ _ H) as [_ P].
  destruct (loaded _ _ _ _ L) as [E R].
  pose proof (later_recorded _ _ _ _ P E) as Q.
  split; [now apply copy_domain|]. split; [now apply copy_domain|]. split.
  - apply (nonempty a d block gs); [eapply recorded_consistent; exact R|exact parsed].
  - intros k n I.
    pose proof (size_complete _ _ _ (recorded_consistent _ _ _ R) I) as A.
    pose proof (slot_spec _ _ _ k Q) as B. pose proof (slot_spec _ _ _ k R) as C.
    rewrite A in B,C. destruct B as [i [B [M _]]], C as [j [C [N _]]].
    exists i,j. split; [eapply owner_separation; eauto|auto].
Qed.
End Copies.

Definition cast {U V : Type} (H : U = V) (x : U) : V :=
  match H with eq_refl => x end.

Lemma inverse {U V : Type} (H : U = V) (v : V) :
  cast H (cast (eq_sym H) v) = v.
Proof. destruct H. reflexivity. Qed.

Lemma onto {U V : Type} (H : U = V) (v : V) :
  exists u, cast H u = v.
Proof. exists (cast (eq_sym H) v). apply inverse. Qed.
