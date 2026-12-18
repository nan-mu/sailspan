From Stdlib Require Import Arith List.
From Sailspan.Enums Require Import Registry Prefix.
Import ListNotations.

(* Names in the source are local. Names in the target are registry
   slots. Ground shapes carry both nominal identity and cardinality. *)
Inductive sort :=
| Bits (width : nat)
| Enum (id : nat)
| Array (index element : sort).

Inductive shape :=
| Vector (width : nat)
| Finite (tag : key) (size : nat)
| Mapping (domain range : shape).

Fixpoint size (d : declarations) (k : nat) : option nat :=
  match d with
  | [] => None
  | (j,n)::r => if Nat.eq_dec k j then Some n else size r k
  end.

Lemma size_present d k n : size d k = Some n -> In (k,n) d.
Proof.
  induction d as [|[j m] d IH]; simpl; [discriminate|].
  destruct (Nat.eq_dec k j) as [->|D]; intro H; [inversion H; auto|auto].
Qed.

Lemma size_complete d k n :
  consistent d -> In (k,n) d -> size d k = Some n.
Proof.
  induction d as [|[j m] d IH]; [intros _ H; inversion H|].
  intros [P F] I. simpl. destruct (Nat.eq_dec k j) as [->|N].
  - f_equal. now apply (F j m n); [left|].
  - apply IH.
    + split.
      * intros a b L. apply (P a b); now right.
      * intros a b c L M. apply (F a b c); now right.
    + destruct I as [A|A]; [congruence|assumption].
Qed.

Definition signature := nat -> option (key * nat).
Definition local (a : nat) (d : declarations) : signature :=
  fun k => option_map (fun n => ((a,k),n)) (size d k).

Definition slot (a : nat) (d : declarations) (t : table) (k : nat) :=
  match size d k with
  | None => None
  | Some _ => option_map fst (lookup t (a,k))
  end.

Lemma slot_spec a d t k :
  recorded a d t ->
  match size d k with
  | None => slot a d t k = None
  | Some n => exists i, slot a d t k = Some i /\
      lookup t (a,k) = Some (i,n) /\ entry t i = Some ((a,k),n)
  end.
Proof.
  intro R. unfold slot. destruct (size d k) as [n|] eqn:H; [|reflexivity].
  destruct (R k n (size_present _ _ _ H)) as [_ [i L]].
  exists i. rewrite L. split; [reflexivity|].
  split; [reflexivity|]. now apply lookup_spec.
Qed.

Theorem missing_here a d t k :
  (forall n, ~In (k,n) d) -> slot a d t k = None.
Proof.
  intro N. unfold slot. destruct (size d k) eqn:H; [|reflexivity].
  exfalso. now apply (N n), size_present.
Qed.

Definition both {X Y Z} (f : X -> Y -> Z) (x : option X) (y : option Y) :=
  match x,y with Some u,Some v => Some (f u v) | _,_ => None end.

Fixpoint read_sort (env : signature) (s : sort) : option shape :=
  match s with
  | Bits w => Some (Vector w)
  | Enum k => option_map (fun p => Finite (fst p) (snd p)) (env k)
  | Array i e => both Mapping (read_sort env i) (read_sort env e)
  end.

Fixpoint change (a : nat) (d : declarations) (t : table) (s : sort) : option sort :=
  match s with
  | Bits w => Some (Bits w)
  | Enum k => option_map Enum (slot a d t k)
  | Array i e => both Array (change a d t i) (change a d t e)
  end.

Definition decoded {A B} (f : A -> option B) (x : option A) :=
  match x with None => None | Some v => f v end.

Theorem sort_exact a d t s :
  recorded a d t ->
  decoded (read_sort (entry t)) (change a d t s) = read_sort (local a d) s.
Proof.
  intro R. induction s as [w|k|i IH e JK]; simpl; [reflexivity| |].
  - unfold local. pose proof (slot_spec _ _ _ k R) as S.
    destruct (size d k) as [n|]; [|now rewrite S].
    destruct S as [j [L [_ K]]]. rewrite L. simpl. now rewrite K.
  - rewrite <- IH, <- JK. destruct (change a d t i), (change a d t e);
      simpl; unfold both; try reflexivity.
    now destruct (read_sort (entry t) s).
Qed.

(* A second direction prevents accidental distinctions, even for two
   different prefixes. Re-encode the nominal source shape by its key. *)
Fixpoint encode (t : table) (g : shape) : option sort :=
  match g with
  | Vector w => Some (Bits w)
  | Finite k _ => option_map (fun p => Enum (fst p)) (lookup t k)
  | Mapping i e => both Array (encode t i) (encode t e)
  end.

Theorem canonical a d t s :
  change a d t s = decoded (encode t) (read_sort (local a d) s).
Proof.
  induction s as [w|k|i IH e JK]; simpl; [reflexivity| |].
  - unfold local, slot. destruct (size d k); simpl; [|reflexivity].
    now destruct (lookup t (a,k)).
  - rewrite IH, JK. destruct (read_sort (local a d) i),
      (read_sort (local a d) e); simpl; try reflexivity.
    now destruct (encode t s).
Qed.

Theorem equality_exact a d b e t s r :
  recorded a d t -> recorded b e t ->
  (change a d t s = change b e t r <->
    read_sort (local a d) s = read_sort (local b e) r).
Proof.
  intros P Q. split; intro H.
  - now rewrite <- (sort_exact _ _ _ _ P), <- (sort_exact _ _ _ _ Q), H.
  - now rewrite !canonical, H.
Qed.

Definition literal (env : signature) (k m : nat) : option (key * nat * nat) :=
  match env k with
  | None => None
  | Some (tag,n) => if m <? n then Some (tag,n,m) else None
  end.

Definition change_literal a d t k m : option (nat * nat) :=
  match slot a d t k with
  | None => None
  | Some i =>
      match lookup t (a,k) with
      | Some (_,n) => if m <? n then Some (i,m) else None
      | None => None
      end
  end.

Theorem literal_exact a d t k m :
  recorded a d t ->
  decoded (fun p => literal (entry t) (fst p) (snd p)) (change_literal a d t k m)
  = literal (local a d) k m.
Proof.
  intro R. pose proof (slot_spec _ _ _ k R) as S.
  unfold change_literal, literal, local. destruct (size d k) as [n|]; [|now rewrite S].
  destruct S as [j [L [J K]]]. rewrite L, J. simpl.
  destruct (m <? n) eqn:B; simpl; [|reflexivity]. now rewrite K, B.
Qed.

Theorem literal_accepted a d t k m :
  recorded a d t ->
  ((exists i, change_literal a d t k m = Some (i,m)) <->
    exists n, In (k,n) d /\ m < n).
Proof.
  intro R. pose proof (slot_spec _ _ _ k R) as S.
  unfold change_literal. destruct (size d k) as [n|] eqn:H.
  - destruct S as [j [L [J K]]]. rewrite L, J.
    split.
    + intros [i A]. exists n. split; [now apply size_present|].
      destruct (m <? n) eqn:B; [now apply Nat.ltb_lt|discriminate].
    + intros [l [I B]].
      pose proof (size_complete _ _ _ (recorded_consistent _ _ _ R) I).
      assert (l=n) by congruence. subst l.
      apply Nat.ltb_lt in B. rewrite B. eauto.
  - rewrite S. split.
    + intros [i F]. discriminate.
    + intros [l [I B]].
      pose proof (size_complete _ _ _ (recorded_consistent _ _ _ R) I). congruence.
Qed.
