From Stdlib Require Import List Bool.
From Continuation Require Import Semantics Sharing.
Import ListNotations.

Definition equality (A : Type) := forall x y : A, {x = y} + {x <> y}.

Section SetTest.
Context {A : Type} (eqA : equality A).
Definition equalb (x y : A) := if eqA x y then true else false.
Definition subsetb (l r : list A) :=
  forallb (fun x => if in_dec eqA x r then true else false) l.
Definition sameb l r := subsetb l r && subsetb r l.

Lemma equalb_spec x y : equalb x y = true <-> x = y.
Proof. unfold equalb. destruct (eqA x y); intuition discriminate. Qed.

Lemma subsetb_spec l r : subsetb l r = true <-> incl l r.
Proof.
  unfold subsetb, incl. rewrite forallb_forall.
  split; intros H x I; specialize (H x I);
    destruct (in_dec eqA x r); intuition discriminate.
Qed.

Lemma sameb_spec l r : sameb l r = true <-> forall x, In x l <-> In x r.
Proof.
  unfold sameb. rewrite andb_true_iff, !subsetb_spec. unfold incl. firstorder.
Qed.
End SetTest.

Section Enumeration.
Context {S : signature}.

Record generator := {
  starts : list (input S * point S);
  choices : input S -> point S -> edge S -> list (witness S * trace S * state S);
  finished : input S -> point S -> bool
}.
Variable g : generator.

Definition model : machine S :=
  {| entry := fun x p => In (x, p) (starts g);
     transition := fun x p e l t s => In (l, t, s) (choices g x p e);
     terminal := fun x p => finished g x p = true |}.

Definition branches x p e :=
  map (fun '(_, t, s) => (t, Point (target e) s)) (choices g x p e).

Lemma branches_spec x p e t q :
  In (t, q) (branches x p e) <-> step model x p e t q.
Proof.
  unfold branches, step. rewrite in_map_iff. destruct q as [n s]. simpl.
  split.
  - intros ([[l u] z] & H & I). inversion H; subst. eauto.
  - intros [-> [l I]]. exists (l, t, s). auto.
Qed.

Fixpoint explore x p (w : word S) : list (trace S * point S) :=
  match w with
  | [] => [([], p)]
  | e :: rest =>
      flat_map (fun '(u, r) =>
        map (fun '(v, q) => (u ++ v, q)) (explore x r rest))
        (branches x p e)
  end.

Theorem explore_spec x p w t q :
  In (t, q) (explore x p w) <-> run model x p w t q.
Proof.
  revert p t. induction w as [|e w IH]; intros p t; simpl.
  - split.
    + intros [H|[]]. inversion H; subst. constructor.
    + intros H. inversion H; subst. auto.
  - rewrite in_flat_map, run_cons. split.
    + intros ([u r] & A & B). apply branches_spec in A.
      apply in_map_iff in B as ([v m] & H & I). inversion H; subst.
      apply IH in I. eauto 8.
    + intros (r & u & v & H & R & ->). exists (u, r).
      split; [now apply branches_spec|]. apply in_map_iff.
      exists (v, q). split; [reflexivity|now apply IH].
Qed.

Definition prefixes (a : arrival S) :=
  flat_map (fun '(x, p) =>
    flat_map (fun '(u, m) =>
      map (fun '(d, q) => Prefix x m u d (current q))
          (branches x m (incoming a)))
      (explore x p (stem a))) (starts g).

Theorem prefixes_spec a b : In b (prefixes a) <-> arrives model a b.
Proof.
  unfold prefixes. rewrite in_flat_map. split.
  - intros ([x p] & E & H). apply in_flat_map in H as ([u m] & R & I).
    apply in_map_iff in I as ([d [n s]] & <- & B).
    apply explore_spec in R. apply branches_spec in B.
    destruct B as [N T]. simpl in N. subst n.
    split; [exists p; auto|split; [reflexivity|exact T]].
  - destruct b as [x m u d s]. intros [[p [E R]] H].
    exists (x, p). split; [exact E|]. apply in_flat_map.
    exists (u, m). split; [now apply explore_spec|]. apply in_map_iff.
    exists (d, Point (site a) s). split; [reflexivity|now apply branches_spec].
Qed.

Definition index (b : prefix S) := (original b, boundary b).
Definition local (b : prefix S) := (current (before b), emitted b, boundary b).

Lemma index_spec a x s :
  In (x, s) (map index (prefixes a)) <-> global (key_of model a) x s.
Proof.
  rewrite in_map_iff. simpl. split.
  - intros (b & H & I). unfold index in H. inversion H; subst.
    exists b. now rewrite <- prefixes_spec.
  - intros (b & A & <- & <-). exists b. now rewrite prefixes_spec.
Qed.

Lemma local_spec a p d s :
  In (p, d, s) (map local (prefixes a)) <-> output (key_of model a) p d s.
Proof.
  rewrite in_map_iff. simpl. split.
  - intros (b & H & I). unfold local in H. inversion H; subst.
    exists b. rewrite <- prefixes_spec. auto.
  - intros (b & A & <- & <- & <-). exists b. now rewrite prefixes_spec.
Qed.

Variable pair_eq : equality (input S * state S).
Variable site_eq : equality (source S).
Variable local_eq : equality (state S * trace S * state S).

Definition compatible a c :=
  equalb site_eq (site a) (site c) &&
  (sameb pair_eq (map index (prefixes a)) (map index (prefixes c)) &&
   sameb local_eq (map local (prefixes a)) (map local (prefixes c))).

Theorem compatible_spec a c :
  compatible a c = true <-> same_key (key_of model a) (key_of model c).
Proof.
  unfold compatible, same_key. rewrite !andb_true_iff, equalb_spec, !sameb_spec.
  split; intros [N [G O]]; split; [exact N| |exact N|]; split.
  - intros x s. now rewrite <- !index_spec.
  - intros p d s. now rewrite <- !local_spec.
  - intros [x s]. now rewrite !index_spec.
  - intros [[p d] s]. now rewrite !local_spec.
Qed.

(* Each distinct cut pair has a single entry, even when many witnesses
   or prefix observations lead there. *)
Definition table := list ((input S * state S) * list (trace S * point S)).

Definition build a w : table :=
  map (fun k => (k, explore (fst k) (Point (site a) (snd k)) w))
      (nodup pair_eq (map index (prefixes a))).

Theorem unique_entries a w : NoDup (map fst (build a w)).
Proof.
  unfold build. rewrite map_map. simpl. rewrite map_id. apply NoDup_nodup.
Qed.

Theorem build_spec a w x s t q :
  (exists ys, In ((x, s), ys) (build a w) /\ In (t, q) ys) <->
  rows (expand model (key_of model a) w) x s t q.
Proof.
  unfold build. rewrite expand_spec. split.
  - intros (ys & H & I). apply in_map_iff in H as ([z r] & H & K).
    inversion H; subst. rewrite nodup_In, index_spec in K.
    split; [exact K|now apply explore_spec].
  - intros [K R]. exists (explore x (Point (site a) s) w).
    split; [apply in_map_iff|now apply explore_spec].
    exists (x, s). rewrite nodup_In, index_spec. auto.
Qed.

Definition attach a (tab : table) :=
  flat_map (fun b =>
    flat_map (fun '(k, ys) =>
      if pair_eq k (index b) then map (fun y => (b, y)) ys else []) tab)
    (prefixes a).

Lemma attach_spec a tab b t q :
  In (b, (t, q)) (attach a tab) <->
  arrives model a b /\ exists ys, In (index b, ys) tab /\ In (t, q) ys.
Proof.
  unfold attach. rewrite in_flat_map, <- prefixes_spec. split.
  - intros (d & A & H). apply in_flat_map in H as ([k ys] & I & H).
    destruct (pair_eq k (index d)) as [->|N]; [|contradiction].
    apply in_map_iff in H as (y & E & J). inversion E; subst. eauto.
  - intros [A (ys & I & J)]. exists b. split; [assumption|].
    apply in_flat_map. exists (index b, ys). split; [assumption|].
    destruct (pair_eq (index b) (index b)); [now apply in_map|contradiction].
Qed.

Lemma lookup_spec a h w b t q :
  In (b, (t, q)) (attach h (build a w)) <->
  recover model (expand model (key_of model a) w) h b t q.
Proof. rewrite attach_spec. unfold index, recover. now rewrite build_spec. Qed.

End Enumeration.
