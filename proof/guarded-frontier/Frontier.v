(** Coverage of a global queue with a budget for path splits. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Set Implicit Arguments.

Section Frontier.
Context {N A : Type}.
Variable next : N -> option (list N).
Variable result : N -> A.

(** The complete history is observable. A terminal node can carry any
    outcome, including a fault with all prior effects. [Some []] is a
    blocked live node, never a proof of unreachability. *)
Inductive Run : N -> list N -> A -> Prop :=
| stop n : next n = None -> Run n [n] (result n)
| more n ns c tail a : next n = Some ns -> In c ns -> Run c tail a ->
                       Run n (n :: tail) a.

Record Job := job { remaining : nat; prefix : list N; current : N }.
Inductive Evidence := Known (history : list N) (outcome : A) | Open (work : Job).

Definition child j n :=
  job (pred (remaining j)) (prefix j ++ [current j]) n.
Definition spawn j ns := map (child j) ns.

Definition seal (j : Job) : Evidence :=
  match next (current j) with
  | None => Known (prefix j ++ [current j]) (result (current j))
  | Some _ => Open j
  end.

(** [spare] counts only unused slots. Every queued job has one slot
    already. The outer fuel bounds work, independently of machine steps. *)
Fixpoint schedule (fuel spare : nat) (queue : list Job) : list Evidence :=
  match fuel, queue with
  | 0, _ => map Open queue
  | S _, [] => []
  | S k, j :: q =>
      match next (current j), remaining j with
      | Some (c :: cs), S _ =>
          let children := spawn j (c :: cs) in
          if length cs <=? spare
          then schedule k (spare - length cs) (q ++ children)
          else map seal children ++ schedule k 0 q
      | _, _ => seal j :: schedule k spare q
      end
  end.

Section Semantics.
Variable semantics : N -> list N -> A -> Prop.
Hypothesis at_terminal : forall n, next n = None ->
  forall t a, semantics n t a <-> t = [n] /\ a = result n.
Hypothesis at_fork : forall n h rest, next n = Some (h :: rest) ->
  forall t a, semantics n t a <-> exists c tail,
    In c (h :: rest) /\ semantics c tail a /\ t = n :: tail.
(** No hypothesis on the semantics of a blocked node. *)

Variable word : list N.
Variable value : A.

Definition meaning j := exists tail,
  semantics (current j) tail value /\ word = prefix j ++ tail.
Definition interp e :=
  match e with
  | Known w a => word = w /\ value = a
  | Open j => meaning j
  end.
Definition covered es := exists e, In e es /\ interp e.
Definition waiting q := exists j, In j q /\ meaning j.

Lemma seal_exact j : interp (seal j) <-> meaning j.
Proof.
  unfold seal. destruct (next (current j)) as [ns|] eqn:H; [reflexivity|].
  simpl. split.
  - intros [E V]. exists [current j]. split; [apply (@at_terminal _ H); auto|exact E].
  - intros [t [R W]]. apply (@at_terminal _ H) in R as [-> ->]. auto.
Qed.

Lemma spawn_exact j h rest :
  next (current j) = Some (h::rest) -> waiting (spawn j (h::rest)) <-> meaning j.
Proof.
  intro H. split.
  - intros [k [I [tail [R E]]]]. apply in_map_iff in I as [c [<- I]].
    exists (current j :: tail). split.
    + apply (@at_fork _ _ _ H). now exists c, tail.
    + simpl in E. now rewrite <- app_assoc in E.
  - intros [t [R W]]. apply (@at_fork _ _ _ H) in R as [c [tail [I [T ->]]]].
    exists (child j c). split; [now apply in_map|].
    exists tail. simpl. rewrite <- app_assoc. auto.
Qed.

Lemma map_exact q f :
  (forall j, interp (f j) <-> meaning j) ->
  (covered (map f q) <-> waiting q).
Proof.
  intro H. split.
  - intros [e [I V]]. apply in_map_iff in I as [j [<- I]].
    exists j; split; [assumption|now apply H].
  - intros [j [I V]]. exists (f j); split; [now apply in_map|now apply H].
Qed.

Lemma covered_app a b : covered (a ++ b) <-> covered a \/ covered b.
Proof. unfold covered. setoid_rewrite in_app_iff. firstorder. Qed.

Lemma covered_cons e es : covered (e :: es) <-> interp e \/ covered es.
Proof. unfold covered. simpl. split.
  - intros [f [[<-|I] H]]; eauto.
  - intros [H|[f [I H]]]; eauto.
Qed.

Lemma waiting_app a b : waiting (a ++ b) <-> waiting a \/ waiting b.
Proof. unfold waiting. setoid_rewrite in_app_iff. firstorder. Qed.

Lemma waiting_cons j q : waiting (j :: q) <-> meaning j \/ waiting q.
Proof. unfold waiting. simpl. split.
  - intros [k [[<-|I] H]]; eauto.
  - intros [H|[k [I H]]]; eauto.
Qed.

Theorem schedule_exact fuel spare q :
  covered (schedule fuel spare q) <-> waiting q.
Proof.
  revert spare q. induction fuel as [|k IH]; intros spare q.
  - apply map_exact. reflexivity.
  - destruct q as [|j q]; [simpl; unfold covered, waiting; simpl; firstorder|].
    rewrite waiting_cons. cbn [schedule].
    destruct (next (current j)) as [[|c cs]|] eqn:E;
      try (rewrite covered_cons, seal_exact, IH; reflexivity).
    destruct (remaining j); [rewrite covered_cons, seal_exact, IH; reflexivity|].
    destruct (length cs <=? spare).
    + rewrite IH, waiting_app, (spawn_exact j E). tauto.
    + rewrite covered_app, (map_exact _ seal seal_exact), IH, (spawn_exact j E). tauto.
Qed.

Definition complete es := forall j, ~ In (Open j) es.

Theorem closed_by_steps fuel spare d n :
  let es := schedule fuel spare [job d [] n] in complete es ->
    (In (Known word value) es <-> semantics n word value).
Proof.
  simpl. set (es := schedule _ _ _). intro H.
  assert (covered es <-> semantics n word value) as I.
  { unfold es. rewrite schedule_exact, waiting_cons.
    unfold meaning, waiting. simpl. split.
    - intros [[t [R ->]]|[j [F _]]]; [exact R|contradiction].
    - intro R. left. now exists word. }
  rewrite <- I. split.
  - intro K. exists (Known word value). simpl. auto.
  - intros [[w a|j] [R E]].
    + simpl in E. now destruct E as [-> ->].
    + now exfalso; apply (H j).
Qed.
Theorem confirmed_sound fuel spare d n :
  In (Known word value) (schedule fuel spare [job d [] n]) ->
  semantics n word value.
Proof.
  intro I. assert (covered (schedule fuel spare [job d [] n])) as H.
  { exists (Known word value). simpl. auto. }
  apply schedule_exact in H as [j [[<-|F] [t [R W]]]]; [|contradiction].
  simpl in W. now rewrite W.
Qed.
End Semantics.

Lemma run_terminal n :
  next n = None -> forall t a, Run n t a <-> t = [n] /\ a = result n.
Proof.
  intros H t a. split.
  - intro R. inversion R; subst; try congruence. auto.
  - intros [-> ->]. now constructor.
Qed.

Lemma run_fork n h rest :
  next n = Some (h :: rest) ->
  forall t a, Run n t a <-> exists c tail,
    In c (h :: rest) /\ Run c tail a /\ t = n :: tail.
Proof.
  intros H t a. split.
  - intro R. inversion R as [|u l c w v E I T]; subst; try congruence.
    assert (l = h :: rest) by congruence. subst l. now exists c, w.
  - intros [c [tail [I [T ->]]]]. eapply more; eauto.
Qed.

Theorem closed_exact word value fuel spare d n :
  let es := schedule fuel spare [job d [] n] in complete es ->
    (In (Known word value) es <-> Run n word value).
Proof. eapply closed_by_steps; [exact run_terminal|exact run_fork]. Qed.
End Frontier.
