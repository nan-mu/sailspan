From Stdlib Require Import List Permutation.
From Sailspan.abstraction Require Import Execution Forest Explore.
From Sailspan.input Require Import Trie Build Finite.
Import ListNotations.

Section Lookup.
Context {K : signature} (D : decisions K).

Definition histories (T : tree K) s k :=
  flat_map (fun '(u,h) => if state_eq D u s then [h] else []) (recover D T k).

Lemma histories_exact T s k h :
  In h (histories T s k) <-> In (s,h) (recover D T k).
Proof.
  unfold histories. rewrite in_flat_map. split.
  - intros ([u p] & Hin & H). destruct (state_eq D u s); [|contradiction].
    destruct H as [<-|[]]. now subst.
  - intros Hin. exists (s,h). split; [assumption|].
    destruct (state_eq D s s); [now left|contradiction].
Qed.

Section Inputs.
Context {I : Type} (read : input K -> state K -> I).

(* Preserve the witness and the store alongside the projected value.
   The selected site is the next live position after the route. *)
Definition inputs (T : tree K) s k (p : site K) :=
  flat_map (fun h =>
    let t := finish_at s h in
    match position t with
    | At q => if key_eq D (q,None) (p,None)
              then [(h,data t,read (original T) t)] else []
    | Stopped _ => []
    end) (histories T s k).

Lemma inputs_spec T s k p h d i :
  In (h,d,i) (inputs T s k p) <->
  (In (s,h) (recover D T k) /\ finish_at s h = State (At p) d) /\
  read (original T) (State (At p) d) = i.
Proof.
  unfold inputs. rewrite in_flat_map. split.
  - intros (u & Hin & H). apply histories_exact in Hin.
    destruct (finish_at s u) as [[q|a] v] eqn:He; simpl in H; [|contradiction].
    destruct (key_eq D (q,None) (p,None)) as [Hq|]; [|contradiction].
    inversion Hq; subst. destruct H as [H|[]]. inversion H; subst. auto.
  - intros [[Hin He] <-]. exists h. rewrite histories_exact, He. simpl.
    destruct (key_eq D (p,None) (p,None)); [simpl; auto|contradiction].
Qed.
End Inputs.

Context (C : contract K) (select : site K -> observation K -> bool).
Definition target (p : site K) (o : observation K) := select p o = true.

Definition selected (x : input K) (h : list (frame K)) :=
  match rev h with
  | [] => []
  | f :: _ =>
      match observe C x f with
      | None => []
      | Some o => if select (origin f) o then [o] else []
      end
  end.

Lemma selected_exact x h o :
  In o (selected x h) <->
  exists p f, h = p ++ [f] /\ observe C x f = Some o /\ target (origin f) o.
Proof.
  split.
  - induction h as [|f p _] using rev_ind; [contradiction|].
    unfold selected. rewrite rev_app_distr. simpl.
    destruct (observe C x f) as [v|] eqn:Ho; [|contradiction].
    destruct (select (origin f) v) eqn:Ht; [|contradiction].
    intros [<-|[]]. exists p,f. now unfold target.
  - intros (p & f & -> & Ho & Ht). unfold target in Ht.
    unfold selected. rewrite rev_app_distr. simpl. rewrite Ho, Ht. now left.
Qed.

(* Query the last operation at its own occurrence. No extension filter. *)
Definition hits (T : tree K) s (r : leaf K) :=
  flat_map (fun h => map (fun o => (h,finish_at s h,o)) (selected (original T) h))
           (histories T s (address r)).

Lemma hits_spec T s r h t o :
  In (h,t,o) (hits T s r) <->
  (In (s,h) (recover D T (address r)) /\ finish_at s h = t) /\
  In o (selected (original T) h).
Proof.
  unfold hits. rewrite in_flat_map. split.
  - intros (p & Hin & Hm). apply in_map_iff in Hm as (v & He & Ho).
    inversion He; subst. now rewrite <- histories_exact.
  - intros [[Hin <-] Ho]. exists h. rewrite histories_exact.
    split; [assumption|now apply in_map].
Qed.

Definition leaf_eq : equality (leaf K).
Proof.
  intros r q. destruct (list_eq_dec (key_eq D) (address r) (address q)) as [H|H].
  - left. now apply address_injective.
  - right. congruence.
Defined.

Definition as_leaf (k : list (key K)) :=
  match rev k with [] => [] | b :: rest => [Leaf (rev rest) b] end.

Lemma as_leaf_exact k r : In r (as_leaf k) <-> address r = k.
Proof.
  split.
  - induction k as [|b k _] using rev_ind; [contradiction|].
    unfold as_leaf. rewrite rev_app_distr. simpl. rewrite rev_involutive.
    intros [<-|[]]. reflexivity.
  - intros <-. destruct r as [k' b]. unfold address, as_leaf. simpl.
    rewrite rev_app_distr. simpl. rewrite rev_involutive. now left.
Qed.

Definition references (T : tree K) s :=
  nodup leaf_eq (filter (fun r => match hits T s r with [] => false | _ => true end)
    (flat_map as_leaf (routes D T))).

Theorem references_unique T s : NoDup (references T s).
Proof. apply NoDup_nodup. Qed.

Theorem references_exact x xs s r :
  In r (references (build D x xs) s) <->
  exists h t o, In (h,t,o) (hits (build D x xs) s r).
Proof.
  unfold references. rewrite nodup_In, filter_In, in_flat_map. split.
  - intros [_ H]. destruct (hits _ _ _) as [|[[h t] o] rest]; [discriminate|].
    exists h,t,o. now left.
  - intros (h & t & o & Hin). split.
    + exists (address r). rewrite as_leaf_exact, routes_exact.
      apply hits_spec in Hin as [[Hin _] _]. split; [now exists s,h|reflexivity].
    + destruct (hits _ _ _); [contradiction|reflexivity].
Qed.
End Lookup.

Section Correctness.
Context {K : signature} {I : Type} (D : decisions K) (C : contract K)
  (N : relation K) (x : input K) (roots : list (state K))
  (edges : state K -> list (frame K)) (fuel : nat)
  (entries : forall s, In s roots <-> root C x s)
  (steps : forall s f, In f (edges s) <-> s = source f /\ N x f).
Let T := compute D x roots edges fuel.

Theorem inputs_exact (read : input K -> state K -> I) s k p h d i :
  In (h,d,i) (inputs D read T s k p) <->
  root C x s /\ run N x s h (State (At p) d) /\ route h = k /\
  length h <= fuel /\ read x (State (At p) d) = i.
Proof.
  unfold T. rewrite inputs_spec, (tree_exact D C N x roots edges fuel entries steps).
  change (original (compute D x roots edges fuel)) with x. tauto.
Qed.

Theorem live_input (read : input K -> state K -> I)
    (done : frontier roots edges fuel = []) k p i :
  (exists s h d, In (h,d,i) (inputs D read T s k p)) <->
  exists d, cell C N x k (State (At p) d) /\ read x (State (At p) d) = i.
Proof.
  split.
  - intros (s & h & d & Hin). apply inputs_spec in Hin as [Hp Hi]. exists d.
    split; [|exact Hi]. apply (complete_cell D C N x roots edges fuel entries steps done).
    now exists s,h.
  - intros (d & Hc & Hi).
    apply (complete_cell D C N x roots edges fuel entries steps done) in Hc as (s & h & Hp).
    exists s,h,d. apply inputs_spec. now split.
Qed.

Variable select : site K -> observation K -> bool.

Theorem hits_exact s r h t o :
  In (h,t,o) (hits D C select T s r) <->
  root C x s /\ run N x s h t /\ route h = address r /\ length h <= fuel /\
  exists p f, h = p ++ [f] /\ observe C x f = Some o /\ select (origin f) o = true.
Proof.
  unfold T. rewrite hits_spec, selected_exact,
    (tree_exact D C N x roots edges fuel entries steps).
  change (original (compute D x roots edges fuel)) with x. unfold target. tauto.
Qed.

Theorem occurrence_exact r h t o :
  (exists s, In (h,t,o) (hits D C select T s r)) <->
  occurs C N x (target select) h t o /\ route h = address r /\ length h <= fuel.
Proof.
  split.
  - intros (s & Hin). apply hits_exact in Hin as (Hs & Hr & Hk & Hl & Ho).
    split; [split; [now exists s|exact Ho]|auto].
  - intros [[(s & Hs & Hr) Ho] [Hk Hl]]. exists s. now apply hits_exact.
Qed.

Corollary complete_query (done : frontier roots edges fuel = []) r h t o :
  (exists s, In (h,t,o) (hits D C select T s r)) <->
  query C N x (target select) r h t o.
Proof.
  rewrite occurrence_exact, query_exact. split; [tauto|].
  intros [[Hr Ho] Hk]. split; [now split|]. split; [assumption|].
  now apply (complete_bound C N x roots edges fuel entries steps done h t).
Qed.

Theorem occurrence_reference s k :
  (exists h t o, root C x s /\ run N x s h t /\ route h = k /\ length h <= fuel /\
    exists p f, h = p ++ [f] /\ observe C x f = Some o /\ select (origin f) o = true)
  <-> exists! r, address r = k /\ In r (references D C select T s).
Proof.
  split.
  - intros (h & t & o & Hs & Hr & <- & Hl & p & f & -> & Ho & Ht).
    exists (Leaf (route p) (mark f)). split.
    + split; [symmetry; apply route_snoc|]. apply references_exact.
      exists (p ++ [f]),t,o. apply hits_exact. rewrite route_snoc.
      split; [assumption|]. split; [assumption|]. split; [reflexivity|].
      split; [assumption|now exists p,f].
    + intros r [He _]. apply address_injective. rewrite He. symmetry. apply route_snoc.
  - intros (r & [<- Hin] & _). apply references_exact in Hin as (h & t & o & Hin).
    exists h,t,o. now apply hits_exact.
Qed.
End Correctness.

Section Reordering.
Context {K : signature} {I : Type} (D : decisions K) (C : contract K)
  (select : site K -> observation K -> bool) (x : input K)
  (xs ys : list (sample K)) (H : forall e, In e xs <-> In e ys).

Lemma histories_reorder s k :
  Permutation (histories D (build D x xs) s k) (histories D (build D x ys) s k).
Proof. apply Permutation_flat_map, reorder. assumption. Qed.

Theorem inputs_reorder (read : input K -> state K -> I) s k p :
  Permutation (inputs D read (build D x xs) s k p) (inputs D read (build D x ys) s k p).
Proof. apply Permutation_flat_map, histories_reorder. Qed.

Theorem hits_reorder s r :
  Permutation (hits D C select (build D x xs) s r) (hits D C select (build D x ys) s r).
Proof. apply Permutation_flat_map, histories_reorder. Qed.

Theorem references_reorder s :
  Permutation (references D C select (build D x xs) s)
              (references D C select (build D x ys) s).
Proof.
  apply NoDup_Permutation; try apply references_unique. intros r.
  rewrite !references_exact. split; intros (h & t & o & Hin); exists h,t,o.
  - exact (Permutation_in _ (hits_reorder s r) Hin).
  - exact (Permutation_in _ (Permutation_sym (hits_reorder s r)) Hin).
Qed.
End Reordering.
