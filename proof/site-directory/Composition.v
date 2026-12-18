(** The machine semantics and the scheduler come from the preceding
    frontier development. The only extra assumptions are local: static
    role and successor coverage at a classified instruction. *)
From Stdlib Require Import List Arith Bool.
From Sailspan.frontier Require Import Frontier Machine.
From Sailspan.directory Require Import Closure Roles Prefixes Directory.
Import ListNotations.
Set Implicit Arguments.

Section Composition.
Context {N A : Type}.
Variable active : N -> bool.
Variable pc cpu : N -> nat.
Variable step : N -> nat -> nat -> N -> Prop.
Variable result : N -> A.
Variable targets : N -> list nat.
Variable agrees : N -> nat -> bool.
Variable expand : N -> nat -> list N.
Variable emit : N -> list nat.
Definition transition n c := active n = true /\ step n (pc n) (cpu n) c.
Local Abbreviation run := (Exec active pc cpu step result).
Local Abbreviation children := (next active pc targets agrees expand).
Hypothesis check_cpu :
  forall n, active n = true -> enabled targets agrees n (pc n) = true -> cpu n = pc n.
Hypothesis local_step :
  forall n d, active n = true -> enabled targets agrees n d = true -> pc n = d ->
    forall c, In c (expand n d) <-> step n d d c.

Lemma scheduler_step n ns c :
  children n = Some ns -> In c ns -> transition n c.
Proof.
  unfold next. destruct (active n) eqn:H; [|discriminate].
  destruct (enabled targets agrees n (pc n)) eqn:T.
  - intros D I. injection D as D. subst ns.
    split; [exact H|]. rewrite (@check_cpu n H T). now apply (@local_step n _ H T eq_refl c).
  - intros D I. injection D as D. subst ns. inversion I.
Qed.

Variable fuel spare d : nat.
Variable root : N.
Definition evidence := schedule children result fuel spare [job d [] root].
Variable g : Static.

(** A confirmed occurrence is on a complete real execution or on a real
    finite prefix. A job need not have any completing execution. *)
Theorem every_confirmed s :
  confirmed emit evidence s ->
  (exists w a, run root w a /\ In s (flat_map emit w)) \/
  (exists w q, Before transition root w q /\ In s (flat_map emit w)).
Proof.
  intro I. apply in_flat_map in I. destruct I as [[w a|j] [K O]].
  - left. exists w,a. split; [|exact O].
    exact (@machine_sound N A active pc cpu step result targets agrees expand
             check_cpu local_step fuel spare d root w a K).
  - right. exists (prefix j),(current j). split; [|exact O].
    exact (@open_supported N A transition root children result scheduler_step
             fuel spare d j K).
Qed.

Theorem closed_roles s :
  complete evidence ->
  (In s (directory g pc emit evidence) <->
     exists w a, run root w a /\ In s (flat_map emit w)).
Proof.
  intro H. rewrite (complete_directory g pc emit s H).
  pose proof (@machine_exact N A active pc cpu step result targets agrees expand
                 check_cpu local_step fuel spare d root H) as [_ E].
  unfold evidence. setoid_rewrite E. reflexivity.
Qed.

Hypothesis B : bounded g.
Hypothesis L : listed g.
Hypothesis tags : forall n dest, edges g (pc n) = Some dest ->
                           incl (emit n) (role g (pc n)).
Hypothesis directions : forall n n' dest, transition n n' ->
  edges g (pc n) = Some dest -> In (pc n') dest.

Lemma tail_static start n w a s : run n w a ->
  reaches (edges g) start (pc n) -> In s (flat_map emit w) ->
  reachable_role g start s \/ gap g start.
Proof.
  intro R. induction R as [n H|n c w a H T R IH]; intros P I.
  - simpl in I. rewrite app_nil_r in I.
    exact (@static_occurrence N g pc emit tags start s n P I).
  - simpl in I. apply in_app_iff in I. destruct I as [O|U].
    + exact (@static_occurrence N g pc emit tags start s n P O).
    + destruct (@static_successor N g pc transition directions start n c P
                   (conj H T)) as [C|G].
      * exact (IH C U).
      * now right.
Qed.

(** This theorem does not require a closed frontier or enough fuel.
    Even an event outside the declared vocabulary cannot disappear
    without an explicit open-graph warning. *)
Theorem every_site_accounted w a s :
  run root w a -> In s (flat_map emit w) ->
  In s (directory g pc emit evidence) \/
    (existsb (remainder g pc) evidence = true /\ ~ In s (declared g)).
Proof.
  intros R O.
  destruct (@machine_accounted N A active pc cpu step result targets agrees
      expand check_cpu local_step fuel spare d root w a R)
      as [K|[j [t [J [T E]]]]].
  - left. exact (@keep_observation N A g pc emit evidence (Known w a) s K O).
  - subst w. rewrite flat_map_app, in_app_iff in O.
    destruct O as [O|O].
    + left. exact (@keep_observation N A g pc emit evidence (Open j) s J O).
    + pose proof (@tail_static (pc (current j)) (current j) t a s T (initial (edges g) (pc (current j))) O) as S.
      destruct (@listed_or_open g _ _ B L S) as [F|[U D]].
      * left. exact (@keep_future N A g pc emit evidence j s J F).
      * right. split; [|exact D]. apply existsb_exists. now exists (Open j).
Qed.

Corollary no_lost_declared_site w a s :
  In s (declared g) -> run root w a -> In s (flat_map emit w) ->
  In s (directory g pc emit evidence).
Proof.
  intros I R O. destruct (@every_site_accounted w a s R O) as [Y|[_ F]]; tauto.
Qed.
End Composition.
