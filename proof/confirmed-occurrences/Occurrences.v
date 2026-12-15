(** An occurrence has already been established on a finite execution
    prefix. Its owner supplies the site, the full word of directed edges
    and the reference. No static candidate or frontier is an occurrence. *)
From Stdlib Require Import List Arith.PeanoNat Bool.
Import ListNotations.
Set Implicit Arguments.

Section Rows.
  Context {K V : Type} (eqK : forall a b : K, {a = b} + {a <> b}).

  Fixpoint get (k : K) (m : list (K * V)) : option V :=
    match m with
    | [] => None
    | (a,b)::tail => if eqK k a then Some b else get k tail
    end.

  Fixpoint change (k : K) (f : option V -> V) (m : list (K * V)) :=
    match m with
    | [] => [(k,f None)]
    | (a,b)::tail =>
        if eqK k a then (k, f (Some b))::tail else (a,b)::change k f tail
    end.

  Lemma get_change k f m :
    get k (change k f m) = Some (f (get k m)).
  Proof.
    induction m as [|[a b] t IH]; cbn.
    - destruct (eqK k k); congruence.
    - destruct (eqK k a) as [->|H]; cbn.
      + destruct (eqK a a); congruence.
      + destruct (eqK k a); congruence.
  Qed.

  Lemma get_other k a f m : a <> k ->
    get a (change k f m) = get a m.
  Proof.
    intro H. induction m as [|[x y] t IH]; cbn.
    - destruct (eqK a k); congruence.
    - destruct (eqK k x) as [->|N]; cbn; destruct (eqK a x); congruence.
  Qed.

  Lemma changed_domain k f m a :
    In a (map fst (change k f m)) <-> k = a \/ In a (map fst m).
  Proof.
    induction m as [|[x y] t IH]; cbn; [tauto|].
    destruct (eqK k x) as [->|N]; cbn; [tauto|].
    rewrite IH. tauto.
  Qed.

  Lemma changed_unique k f m : NoDup (map fst m) ->
    NoDup (map fst (change k f m)).
  Proof.
    induction m as [|[a b] t IH]; cbn.
    - intro. constructor; [simpl; tauto|constructor].
    - intro H. inversion H as [|? ? Hn Hu]; subst.
      destruct (eqK k a) as [->|N]; cbn; [assumption|].
      constructor; [rewrite changed_domain; tauto|auto].
  Qed.

  Lemma get_in k b m : get k m = Some b -> In (k,b) m.
  Proof.
    induction m as [|[a x] t IH]; cbn; [discriminate|].
    destruct (eqK k a) as [->|N]; [intro E; inversion E; auto|auto].
  Qed.

  Lemma unique_get m k b : NoDup (map fst m) ->
    In (k,b) m -> get k m = Some b.
  Proof.
    induction m as [|[a x] t IH]; cbn; [tauto|].
    intros H [E|Here].
    - inversion E; subst. destruct (eqK k k); congruence.
    - inversion H as [|? ? Hn Hu]; subst.
      destruct (eqK k a) as [->|N].
      + exfalso. apply Hn. exact (in_map (@fst K V) t (a,b) Here).
      + auto.
  Qed.

  Lemma change_nonempty k f m : change k f m <> [].
  Proof. destruct m as [|[a x] t]; cbn; [discriminate|].
    destruct (eqK k a); discriminate.
  Qed.
End Rows.

Record Occurrence (S D R : Type) := {
  site : S;
  word : list D;
  token : R
}.

Section Index.
  Context {S D R : Type}.
  Variable same_site : forall x y : S, {x = y} + {x <> y}.
  Variable same_edge : forall x y : D, {x = y} + {x <> y}.
  Let same_word := list_eq_dec same_edge.
  Let Hit := Occurrence S D R.
  Definition Leaf := (R * list R)%type.
  Definition Tree := list (list D * Leaf).
  Definition Directory := list (S * Tree).

  Definition members (l : option Leaf) : list R :=
    match l with None => [] | Some (r,rs) => r::rs end.
  Definition rows (t : option Tree) : Tree :=
    match t with None => [] | Some l => l end.
  Definition record_in (o : Hit) (prior : option Tree) : Tree :=
    change same_word (word o) (fun old => (token o,members old)) (rows prior).
  Definition insert (o : Hit) : Directory -> Directory :=
    change same_site (site o) (record_in o).
  Definition build (xs : list Hit) : Directory := fold_right insert [] xs.
  Definition at_site (s : S) (m : Directory) := get same_site s m.
  Definition query (s : S) (d : list D) (m : Directory) :=
    members (get same_word d (rows (at_site s m))).

  (** Independent specification by filtering the input occurrences. *)
  Definition projects (s : S) (d : list D) (o : Hit) :=
    if same_site s (site o)
    then if same_word d (word o) then true else false
    else false.

  Lemma projects_spec s d o :
    projects s d o = true <-> site o = s /\ word o = d.
  Proof.
    unfold projects. destruct (same_site s (site o)), (same_word d (word o));
      split; intros; try congruence; intuition congruence.
  Qed.

  Lemma insert_query s d o m :
    query s d (insert o m) =
      if projects s d o then token o :: query s d m else query s d m.
  Proof.
    unfold query, at_site, insert, projects.
    destruct (same_site s (site o)) as [->|N].
    - rewrite get_change. unfold record_in. cbn [rows].
      destruct (same_word d (word o)) as [->|N].
      + rewrite get_change. reflexivity.
      + rewrite get_other by assumption. reflexivity.
    - rewrite get_other by assumption. reflexivity.
  Qed.

  Theorem exact_cases s d xs :
    query s d (build xs) = map (@token S D R) (filter (projects s d) xs).
  Proof.
    induction xs as [|o xs IH]; [reflexivity|].
    change (query s d (insert o (build xs)) = map (@token S D R) (filter (projects s d) (o::xs))).
    rewrite insert_query, IH. cbn [filter].
    destruct (projects s d o); reflexivity.
  Qed.

  Theorem reference_ownership s d xs r :
    In r (query s d (build xs)) <->
    exists o, In o xs /\ site o = s /\ word o = d /\ token o = r.
  Proof.
    rewrite exact_cases, in_map_iff. split.
    - intros [o [T F]]. apply filter_In in F. destruct F as [F P]. apply projects_spec in P.
      exists o. tauto.
    - intros [o [H [S' [D' T]]]]. exists o.
      split; [assumption|]. apply filter_In. split; [assumption|]. apply projects_spec. auto.
  Qed.

  Theorem exact_domain s xs :
    In s (map fst (build xs)) <-> exists o, In o xs /\ site o = s.
  Proof.
    induction xs as [|o xs IH].
    - cbn. split; [tauto|intros [x [H _]]; contradiction].
    - change (In s (map fst (insert o (build xs))) <-> exists z, In z (o::xs) /\ site z = s).
      unfold insert at 1. rewrite changed_domain, IH.
      cbn [In]. split.
      + intros [E|[x [H E]]]; [exists o|exists x]; auto.
      + intros [x [[->|H] E]]; [auto|right; exists x; auto].
  Qed.

  Theorem sites_unique xs : NoDup (map fst (build xs)).
  Proof.
    induction xs as [|o xs IH]; [constructor|].
    apply changed_unique. exact IH.
  Qed.

  Theorem tree_invariant xs s t :
    at_site s (build xs) = Some t ->
    t <> [] /\ NoDup (map fst t).
  Proof.
    revert t. induction xs as [|o xs IH]; intros t H; [discriminate|].
    change (get same_site s (change same_site (site o) (record_in o) (build xs)) = Some t) in H.
    destruct (same_site s (site o)) as [E|N].
    - rewrite <- E, get_change in H. inversion H; subst t.
      split; [apply change_nonempty|apply changed_unique].
      destruct (get same_site s (build xs)) as [u|] eqn:F;
        [exact (proj2 (IH _ F))|constructor].
    - rewrite get_other in H by assumption. apply IH. exact H.
  Qed.

  Theorem every_delivered_tree xs s t :
    In (s,t) (build xs) ->
    1 <= length t /\ NoDup (map fst t) /\
    forall d l, In (d,l) t ->
      members (Some l) = map (@token S D R) (filter (projects s d) xs) /\
      1 <= length (members (Some l)).
  Proof.
    intro H. pose proof (@unique_get S Tree same_site (build xs) s t (sites_unique xs) H) as A.
    destruct (@tree_invariant xs s t A) as [Hn Hu].
    split.
    - destruct t; [contradiction|apply le_n_S; apply Nat.le_0_l].
    - split; [assumption|]. intros d l B.
      pose proof (@unique_get (list D) Leaf same_word t d l Hu B) as L.
      split.
      + rewrite <- exact_cases. unfold query, at_site. rewrite A.
        cbn [rows]. now rewrite L.
      + destruct l. cbn. apply le_n_S. apply Nat.le_0_l.
  Qed.

  Theorem first_occurrence o m :
    at_site (site o) m = None ->
    at_site (site o) (insert o m) = Some [(word o,(token o,[]))].
  Proof.
    unfold at_site, insert. intro H. rewrite get_change,H. reflexivity.
  Qed.

  Theorem site_iff s xs :
    (exists t, at_site s (build xs) = Some t) <->
    exists o, In o xs /\ site o = s.
  Proof.
    rewrite <- exact_domain. split.
    - intros [t H]. apply get_in in H.
      exact (in_map (@fst S Tree) _ (s,t) H).
    - rewrite in_map_iff. intros [[k v] [E I]]. cbn in E. subst k.
      exists v. exact (@unique_get S Tree same_site _ _ _ (sites_unique xs) I).
  Qed.

  Theorem absent_history_iff s d xs :
    query s d (build xs) = [] <->
    forall o, In o xs -> site o = s -> word o = d -> False.
  Proof.
    split.
    - intros E o I A W.
      assert (H : In (token o) (query s d (build xs))).
      { apply reference_ownership. exists o. auto. }
      rewrite E in H. contradiction.
    - intro N. destruct (query s d (build xs)) as [|r rest] eqn:E; [reflexivity|].
      assert (I : In r (query s d (build xs))) by (rewrite E; left; reflexivity).
      apply reference_ownership in I. destruct I as [o [H [A [W T]]]].
      exfalso. exact (N o H A W).
  Qed.

  Lemma fresh_token_unique (xs:list Hit) :
    NoDup (map (@token S D R) xs) ->
    forall a b, In a xs -> In b xs -> token a = token b -> a=b.
  Proof.
    induction xs as [|h t IH]; cbn; [tauto|].
    intros H a b A B E. inversion H as [|? ? N U]; subst.
    destruct A as [<-|A], B as [<-|B]; [reflexivity| | |eauto].
    - exfalso. apply N. rewrite E. now apply in_map.
    - exfalso. apply N. rewrite <- E. now apply in_map.
  Qed.

  Theorem unique_owner xs s d s' d' r :
    NoDup (map (@token S D R) xs) ->
    In r (query s d (build xs)) ->
    In r (query s' d' (build xs)) ->
    s=s' /\ d=d'.
  Proof.
    intros U A B. apply reference_ownership in A. apply reference_ownership in B.
    destruct A as [a [I [S1 [D1 R1]]]], B as [b [J [S2 [D2 R2]]]].
    assert (E:a=b) by (apply (fresh_token_unique xs U); congruence).
    subst. auto.
  Qed.

  Theorem repeat_count (eqR:forall a b:R,{a=b}+{a<>b}) xs s d r :
    count_occ eqR (query s d (build xs)) r =
    count_occ eqR (map (@token S D R) (filter (projects s d) xs)) r.
  Proof. now rewrite exact_cases. Qed.

  Theorem empty_family xs : build xs=[] <-> xs=[].
  Proof.
    destruct xs as [|x xs]; [split; auto|].
    split; [intro H; exfalso; revert H; apply change_nonempty|discriminate].
  Qed.
End Index.

Module Examples.
  Definition obs (k:nat) (d:list nat) (r:nat) :=
    {|site:=k; word:=d; token:=r|}.
  Definition put := @build nat nat nat Nat.eq_dec Nat.eq_dec.
  Definition read := @query nat nat nat Nat.eq_dec Nat.eq_dec.
  Example no_occurrences : put [] = []. Proof. reflexivity. Qed.
  Example no_branches : put [obs 3 [] 7] = [(3,[([], (7,[]))])].
  Proof. reflexivity. Qed.
  Example same_history :
    read 3 [2] (put [obs 3 [2] 0; obs 3 [2] 1; obs 5 [2] 2]) = [0;1].
  Proof. reflexivity. Qed.
  Example multiplicity :
    read 3 [] (put [obs 3 [] 4; obs 3 [] 4]) = [4;4].
  Proof. reflexivity. Qed.
  Definition visits := put [obs 3 [1] 0; obs 3 [1;2] 1; obs 3 [1;2;2] 2].
  Example prefix_and_revisit :
    read 3 [1] visits = [0] /\ read 3 [1;2] visits = [1] /\
    read 3 [1;2;2] visits = [2] /\ read 3 [1;2;2;2] visits=[].
  Proof. repeat split; reflexivity. Qed.
End Examples.
