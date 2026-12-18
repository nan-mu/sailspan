From Stdlib Require Import List Permutation PeanoNat.
From Rates Require Import Domain Compare Observations.
Import ListNotations.

Definition vote := verdict input cell.
Definition confirmed (v : vote) := match v with Equal => true | _ => false end.
Definition refuted (v : vote) := match v with Different _ _ _ => true | _ => false end.
Definition unresolved (v : vote) := match v with Pending => true | _ => false end.
Definition bucket e p := filter (fun k => p (item e k)) (active e).
Definition count e p := length (bucket e p).
Definition total e := length (active e).

Theorem partition e :
  Permutation (active e)
    (bucket e confirmed ++ bucket e refuted ++ bucket e unresolved).
Proof.
  unfold bucket. induction (active e) as [|k ks IH]; [constructor|].
  cbn [filter]. destruct (item e k); cbn.
  - now apply perm_skip.
  - eapply Permutation_trans; [apply perm_skip, IH|]. apply Permutation_middle.
  - eapply Permutation_trans; [apply perm_skip, IH|].
    eapply Permutation_trans; [apply Permutation_middle|].
    apply Permutation_app_head, Permutation_middle.
Qed.

Corollary disjoint_votes e :
  NoDup (bucket e confirmed ++ bucket e refuted ++ bucket e unresolved).
Proof. exact (Permutation_NoDup (partition e) (one_vote e)). Qed.

Corollary numerators_sum e :
  total e = count e confirmed + count e refuted + count e unresolved.
Proof.
  pose proof (Permutation_length (partition e)) as P. rewrite !length_app, Nat.add_assoc in P. exact P.
Qed.

Theorem positive_difference e :
  count e refuted <> 0 -> ~ equivalent e.
Proof.
  unfold count. destruct (bucket e refuted) as [|k ks] eqn:B; [contradiction|].
  intros _. assert (K : In k (bucket e refuted)) by (rewrite B; now left).
  apply filter_In in K as [_ V]. destruct (item e k) eqn:E; try discriminate.
  exact (verified_difference _ _ _ _ _ E).
Qed.

Lemma all_confirmed e :
  count e confirmed = total e -> forall k, In k (active e) -> item e k = Equal.
Proof.
  intros N. assert (H : incl (active e) (bucket e confirmed)).
  { apply NoDup_length_incl.
    - apply NoDup_filter, one_vote.
    - unfold count, total in N. now rewrite N.
    - apply incl_filter. }
  intros k K. specialize (H k K). apply filter_In in H as [_ C].
  now destruct (item e k).
Qed.

Theorem equivalence_full_score e :
  equivalent e ->
  (forall k, In k (active e) -> forall x, In x (instances e) ->
    item_known e k x = true) ->
  count e confirmed = total e.
Proof.
  intros E K. unfold count, bucket, total.
  rewrite (filter_ext_in _ (fun _ => true)); [now rewrite filter_true|].
  intros k I. assert (V : item e k = Equal).
  { apply equal_iff. split; [apply K, I|now apply equivalent_projects]. }
  now rewrite V.
Qed.

Theorem full_score_sufficient e :
  complete e -> rectangular e (lhs e) -> rectangular e (rhs e) ->
  count e confirmed = total e -> equivalent e.
Proof.
  intros C L R N. apply (joint_exact _ C), items_suffice; auto.
  intros k K. pose proof (all_confirmed _ N k K) as E.
  now apply equal_iff in E as [_ E].
Qed.

(* An item can already refute equivalence when joint evidence is partial. *)
Inductive conclusion :=
| ByItem (k : nat) (x : input) (d : direction) (v : cell)
| Direct (result : verdict input row).

Fixpoint conclude e ks :=
  match ks with
  | [] => Direct (joint e)
  | k :: tail =>
      match item e k with
      | Different x d v => ByItem k x d v
      | _ => conclude e tail
      end
  end.
Definition overall e := conclude e (active e).

Lemma conclusion_source e ks :
  match conclude e ks with
  | ByItem k x d v => In k ks /\ item e k = Different x d v
  | Direct result => joint e = result /\
      forall k, In k ks -> refuted (item e k) = false
  end.
Proof.
  induction ks as [|k ks IH]; cbn [conclude].
  - split; [reflexivity | inversion 1].
  - destruct (item e k) eqn:E; [|split; [now left|exact E]|];
      destruct (conclude e ks); destruct IH as [H T]; split; cbn [In]; auto;
      intros i [<- | I]; auto; now rewrite E.
Qed.

Theorem overall_sound e : complete e ->
  match overall e with
  | ByItem k x d v => In k (active e) /\ item e k = Different x d v /\ ~ equivalent e
  | Direct Equal => equivalent e
  | Direct (Different x d v) =>
      In x (instances e) /\ mismatch
        (outcomes (view (active e)) (lhs e) x)
        (outcomes (view (active e)) (rhs e) x) d v /\ ~ equivalent e
  | Direct Pending => forall k, In k (active e) -> refuted (item e k) = false
  end.
Proof.
  intros C. unfold overall. pose proof (conclusion_source e (active e)) as H.
  destruct (conclude e (active e)) as [k x d v | [|x d v|]]; destruct H as [A B].
  - repeat split; auto. now apply (verified_difference _ _ _ _ _ B).
  - apply (joint_exact _ C). now apply equal_iff in A as [_ A].
  - apply different_sound in A as [I [_ M]]. split; [exact I|]. split; [exact M|].
    intros E. pose proof (proj2 (joint_exact _ C) E x I v).
    destruct d; cbn [mismatch] in M; tauto.
  - exact B.
Qed.

(* Each pair is the exact (numerator, denominator), deliberately unreduced. *)
Definition fraction := (nat * nat)%type.
Inductive report :=
| EmptyDomain
| IncompleteCatalogue
| NoReachableItems (relation : conclusion)
| Rates (equal different pending : fraction) (relation : conclusion).

Definition summarize e :=
  match instances e with
  | [] => EmptyDomain
  | _ =>
      if covered e then
        match total e with
        | 0 => NoReachableItems (overall e)
        | S n => Rates (count e confirmed, S n) (count e refuted, S n)
                       (count e unresolved, S n) (overall e)
        end
      else IncompleteCatalogue
  end.

Theorem rates_exact e a b c n m p result :
  summarize e = Rates (a,n) (b,m) (c,p) result ->
  instances e <> [] /\ complete e /\ n <> 0 /\ m = n /\ p = n /\
  n = total e /\ a = count e confirmed /\ b = count e refuted /\
  c = count e unresolved /\ n = a + b + c /\ result = overall e.
Proof.
  unfold summarize. destruct (instances e) as [|x xs] eqn:I; [discriminate|].
  destruct (covered e) eqn:C; [|discriminate]. apply covered_iff in C.
  destruct (total e) eqn:T; [discriminate|].
  inversion 1; subst. repeat split; try discriminate; auto.
  now rewrite <- numerators_sum.
Qed.

Theorem rates_defined e :
  (exists a b c result, summarize e = Rates a b c result) <->
  instances e <> [] /\ complete e /\ total e <> 0.
Proof.
  split.
  - intros ([a n] & [b m] & [c p] & result & H).
    apply rates_exact in H as (I & C & N & _ & _ & T & _).
    now rewrite <- T.
  - intros (I & C & N). unfold summarize. rewrite (proj2 (covered_iff _) C).
    destruct (instances e); [contradiction|].
    destruct (total e); [contradiction|]. repeat eexists.
Qed.
