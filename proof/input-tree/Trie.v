From Stdlib Require Import List.
Import ListNotations.

Definition equality (A : Type) := forall x y : A, {x = y} + {x <> y}.

(* One outgoing branch per label. Insertion changes just the path to the
   bucket, preserving the order of values within every other bucket. *)
Scheme All for prod.
Scheme All for list.
Inductive trie (B A : Type) :=
| Node (items : list A) (branches : list (B * trie B A)).
Arguments Node {B A}.

Section Index.
Context {B A : Type} (eqB : equality B).

Definition values (t : trie B A) := match t with Node xs _ => xs end.
Definition children (t : trie B A) := match t with Node _ cs => cs end.
Definition empty : trie B A := Node [] [].

Fixpoint child (b : B) (cs : list (B * trie B A)) :=
  match cs with
  | [] => empty
  | (l,u) :: rest => if eqB l b then u else child b rest
  end.

Fixpoint descend (k : list B) (t : trie B A) :=
  match k with
  | [] => t
  | b :: rest => descend rest (child b (children t))
  end.

Definition get k t := values (descend k t).
Definition others (b : B) (cs : list (B * trie B A)) :=
  filter (fun c => if eqB (fst c) b then false else true) cs.

Fixpoint put (k : list B) (a : A) (t : trie B A) :=
  match k with
  | [] => Node (a :: values t) (children t)
  | b :: rest =>
      let cs := children t in
      Node (values t) ((b,put rest a (child b cs)) :: others b cs)
  end.

Definition index (rows : list (list B * A)) :=
  fold_right (fun '(k,a) t => put k a t) empty rows.

Lemma descend_empty k : descend k empty = empty.
Proof. induction k; simpl; auto. Qed.

Lemma child_others b c cs : b <> c -> child c (others b cs) = child c cs.
Proof.
  intros H. induction cs as [|[d t] cs IH]; simpl; [reflexivity|].
  destruct (eqB d b); simpl; destruct (eqB d c); congruence.
Qed.

Lemma get_put k a t q :
  get q (put k a t) =
  if list_eq_dec eqB k q then a :: get q t else get q t.
Proof.
  unfold get. revert q t. induction k as [|b k IH]; intros [|c q] t;
    simpl; try reflexivity.
  destruct (eqB b c) as [->|H].
  - rewrite IH. destruct (list_eq_dec eqB k q); reflexivity.
  - now rewrite child_others.
Qed.

Lemma get_index rows q :
  get q (index rows) =
  map snd (filter (fun e => if list_eq_dec eqB (fst e) q then true else false) rows).
Proof.
  induction rows as [|[k a] rows IH].
  - unfold index, get. simpl. now rewrite descend_empty.
  - change (index ((k,a) :: rows)) with (put k a (index rows)). rewrite get_put, IH.
    simpl. destruct (list_eq_dec eqB k q); reflexivity.
Qed.

Definition unique (t : trie B A) :=
  forall k, NoDup (map fst (children (descend k t))).

Lemma distinct b cs : NoDup (map fst cs) ->
  NoDup (b :: map fst (others b cs)).
Proof.
  intros H. constructor.
  - intros Hin. apply in_map_iff in Hin as (e & He & Hin).
    apply filter_In in Hin as [_ Hin]. rewrite He in Hin.
    destruct (eqB b b); congruence.
  - induction cs as [|[d t] cs IH]; [constructor|].
    inversion H as [|? ? Hfresh Htail]; subst. simpl. destruct (eqB d b); [auto|].
    simpl. constructor; [|auto]. intros Hin. apply in_map_iff in Hin as (e & He & Hin).
    apply filter_In in Hin as [Hin _]. apply Hfresh. apply in_map_iff. now exists e.
Qed.

Lemma put_unique k a t : unique t -> unique (put k a t).
Proof.
  unfold unique. revert t. induction k as [|b k IH]; intros t H [|c q]; simpl.
  - apply (H []).
  - apply (H (c :: q)).
  - apply distinct, (H []).
  - destruct (eqB b c) as [->|Hne].
    + apply IH. intros p. apply (H (c :: p)).
    + rewrite child_others by assumption. apply (H (c :: q)).
Qed.

Theorem index_unique rows : unique (index rows).
Proof.
  induction rows as [|[k a] rows IH].
  - intros k. unfold index. simpl. rewrite descend_empty. constructor.
  - now apply put_unique.
Qed.

Fixpoint addresses (t : trie B A) : list (list B) :=
  match t with
  | Node xs cs =>
      (match xs with [] => [] | _ => [[]] end) ++
      flat_map (fun '(b,u) => map (cons b) (addresses u)) cs
  end.

Lemma child_hit b t cs : NoDup (map fst cs) ->
  In (b,t) cs -> child b cs = t.
Proof.
  induction cs as [|[c u] cs IH]; simpl; [tauto|].
  intros H Hin. inversion H as [|? ? Hfresh Htail]; subst.
  destruct Hin as [He|Hin].
  - inversion He; subst. destruct (eqB b b); congruence.
  - destruct (eqB c b) as [->|]; [|auto]. exfalso. apply Hfresh.
    exact (in_map fst cs (b,t) Hin).
Qed.

Lemma child_present b cs : child b cs = empty \/ In (b,child b cs) cs.
Proof.
  induction cs as [|[c u] cs IH]; simpl; [auto|].
  destruct (eqB c b); [subst; auto|tauto].
Qed.

Theorem addresses_exact k t : unique t ->
  (In k (addresses t) <-> get k t <> []).
Proof.
  revert t. induction k as [|b k IH]; intros [xs cs] H;
    simpl; rewrite in_app_iff, in_flat_map.
  - split.
    + intros [Hin|(e & _ & Hin)].
      * destruct xs; [contradiction|discriminate].
      * destruct e. apply in_map_iff in Hin as (? & He & _). discriminate.
    + intros Hne. left. destruct xs; [contradiction|now left].
  - assert (Hu : unique (child b cs)) by (intros p; apply (H (b :: p))).
    change (get (b :: k) (Node xs cs)) with (get k (child b cs)).
    rewrite <- IH by assumption. split.
    + intros [Hin|([c u] & Hin & Hm)].
      * destruct xs; simpl in Hin; intuition discriminate.
      * apply in_map_iff in Hm as (q & He & Hq). inversion He; subst.
        now rewrite (child_hit b u cs (H []) Hin).
    + intros Hin. right. destruct (child_present b cs) as [He|Hp].
      * rewrite He in Hin. contradiction.
      * exists (b,child b cs). split; [assumption|now apply in_map].
Qed.
End Index.
