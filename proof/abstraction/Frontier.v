From Stdlib Require Import List Arith Lia.
From Sailspan.abstraction Require Import Execution Forest.
Import ListNotations.

(* Unknown is an analysis result. It never appears as a machine outcome. *)
Inductive reason := SolverUnknown | MissingSemantics | Timeout | Queued.
Inductive decision := Checked | Excluded | Wait (why : reason).
Inductive obstacle (T : Type) :=
| Exhausted
| Outstanding (request : T) (why : reason).
Arguments Exhausted {T}.
Arguments Outstanding {T}.

(* A ticket can identify a direction, a guard, or an operation whose
   semantics are unavailable. Issuing one does not require a successor. *)
Record plan (K : signature) (T : Type) := Plan {
  ticket : frame K -> T;
  proposed : input K -> list (frame K) -> state K -> T -> Prop;
  answer : input K -> list (frame K) -> state K -> T -> decision
}.
Arguments Plan {K T}.
Arguments ticket {K T}.
Arguments proposed {K T}.
Arguments answer {K T}.

CoInductive diverges {K} (N : relation K) (x : input K) : state K -> Prop :=
| forever f : N x f -> diverges N x (after f) -> diverges N x (source f).

Lemma arbitrarily_long {K} (N : relation K) x s n :
  diverges N x s -> exists h t, run N x s h t /\ length h = n.
Proof.
  revert s. induction n; intros s H.
  - exists [], s. split; [constructor|reflexivity].
  - inversion H as [f Hf Htail]; subst.
    apply IHn in Htail as (h & t & Hr & Hn).
    exists (f :: h), t. split; [now constructor|simpl; congruence].
Qed.

Section Search.
Context {K : signature} {T : Type} (C : contract K) (N E : relation K)
  (A : plan K T) (x : input K) (fuel : nat).

(* Only local obligations. No completeness requirement is made on E at
   unresolved tickets. In particular, there can be checked alternatives
   and an open assignment to the very same nondeterministic choice. *)
Record justified := {
  enumerate : forall h f, exec C N x h (source f) -> N x f ->
    proposed A x h (source f) (ticket A f);
  reject : forall h f, exec C N x h (source f) ->
    answer A x h (source f) (ticket A f) = Excluded -> ~ N x f;
  checked_exact : forall h f, exec C N x h (source f) ->
    answer A x h (source f) (ticket A f) = Checked -> (E x f <-> N x f)
}.

(* Fuel bounds the number of steps along each branch. *)
Inductive known : list (frame K) -> state K -> Prop :=
| start s : root C x s -> known [] s
| take h f :
    known h (source f) -> length h < fuel ->
    proposed A x h (source f) (ticket A f) ->
    answer A x h (source f) (ticket A f) = Checked ->
    E x f -> known (h ++ [f]) (after f).

Inductive pending : list (frame K) -> state K -> obstacle T -> Prop :=
| limit h pc d : known h (State (At pc) d) -> length h = fuel ->
    pending h (State (At pc) d) Exhausted
| unresolved h pc d q why :
    known h (State (At pc) d) -> length h < fuel ->
    proposed A x h (State (At pc) d) q ->
    answer A x h (State (At pc) d) q = Wait why ->
    pending h (State (At pc) d) (Outstanding q why).

Definition closed := forall h s cause, ~ pending h s cause.

(* A gap names the exact attempted step in this history. The ticket can
   be infeasible on other histories or for another input. *)
Definition gap h :=
  exists p f suffix cause,
    h = p ++ f :: suffix /\ N x f /\ pending p (source f) cause /\
    (cause = Exhausted \/ exists why, cause = Outstanding (ticket A f) why).

Lemma known_bound h t : known h t -> length h <= fuel.
Proof.
  intros H. induction H; [simpl; lia|]. rewrite length_app. simpl. lia.
Qed.

Lemma known_rows h t : known h t -> row C E x h t.
Proof. intros H. induction H; now constructor. Qed.

Lemma every_checked h t (H : known h t) p f suffix :
  h = p ++ f :: suffix ->
  length p < fuel /\ answer A x p (source f) (ticket A f) = Checked.
Proof.
  revert suffix. induction H as [s Hroot|h g Hh IH Hfuel Hp Hc Hg].
  - intros suffix He. destruct p; discriminate.
  - intros suffix. destruct suffix using rev_ind.
    + intros He. apply app_inj_tail in He as [-> ->]. auto.
    + rewrite app_comm_cons, app_assoc. intros He.
      apply app_inj_tail in He as [He _]. now apply IH with suffix.
Qed.

Theorem gap_excludes_known h : gap h -> forall t, ~ known h t.
Proof.
  intros (p & f & suffix & cause & He & _ & Hu & Hwhy) t H.
  destruct (every_checked h t H p f suffix He) as [Hlen Hcheck].
  destruct Hwhy as [-> | [why ->]]; unfold source in *;
    inversion Hu; subst; [lia|congruence].
Qed.

Variable J : justified.

Theorem known_sound h t : known h t -> exec C N x h t.
Proof.
  intros H. induction H as [s Hs|h f H IH Hlen Hp Hc Hf].
  - now apply exec_nil.
  - apply exec_snoc. split; [assumption|]. split; [|reflexivity].
    now apply (checked_exact J h f IH Hc).
Qed.

Lemma pending_real h t cause : pending h t cause -> exec C N x h t.
Proof. intros H. inversion H; subst; now apply known_sound. Qed.

Theorem covered_or_pending h t : exec C N x h t -> known h t \/ gap h.
Proof.
  intros H. apply forward_exact in H.
  induction H as [s Hs|h f Hr IH Hf].
  - left. now constructor.
  - destruct IH as [Hk | (p & g & suffix & cause & -> & Hg & Hu & Hw)].
    + apply forward_exact in Hr.
      pose proof (enumerate J h f Hr Hf) as Hp.
      destruct (lt_dec (length h) fuel) as [Hlen|Hlen].
      * destruct (answer A x h (source f) (ticket A f)) as [| |why] eqn:Ha.
        -- left. apply take; auto. now apply (checked_exact J h f Hr Ha).
        -- exfalso. exact (reject J h f Hr Ha Hf).
        -- right. exists h, f, [], (Outstanding (ticket A f) why).
           split; [reflexivity|]. split; [assumption|]. split.
           ++ now apply unresolved.
           ++ right. now exists why.
      * right. exists h, f, [], Exhausted. repeat split; auto.
        apply limit; [assumption|]. pose proof (known_bound _ _ Hk). lia.
    + right. exists p, g, (suffix ++ [f]), cause.
      rewrite <- app_assoc. auto.
Qed.

Corollary missing_iff h t (H : exec C N x h t) : ~ known h t <-> gap h.
Proof.
  split.
  - intros Hmissing. destruct (covered_or_pending h t H); tauto.
  - intros Hg. now apply gap_excludes_known.
Qed.

Theorem closed_exact (done : closed) h t :
  known h t <-> exec C N x h t.
Proof.
  split; [apply known_sound|]. intros H.
  destruct (covered_or_pending h t H) as [Hk | (p & f & rest & u & _ & _ & Hu & _)].
  - assumption.
  - exfalso. exact (done _ _ _ Hu).
Qed.

Theorem divergence_pending s :
  root C x s -> diverges N x s -> exists h t cause, pending h t cause.
Proof.
  intros Hs Hdiv. apply (arbitrarily_long _ _ _ (S fuel)) in Hdiv
    as (h & t & Hr & Hn).
  assert (He : exec C N x h t) by now exists s.
  destruct (covered_or_pending h t He) as [Hk | (p & f & rest & u & _ & _ & Hu & _)].
  - apply known_bound in Hk. lia.
  - eauto.
Qed.
End Search.

Print Assumptions known_sound.
Print Assumptions covered_or_pending.
Print Assumptions missing_iff.
Print Assumptions closed_exact.
Print Assumptions divergence_pending.

Section Reports.
Context {K : signature} {T : Type} (C : contract K) (N E : relation K)
  (A : plan K T) (x : input K) (fuel : nat) (J : justified C N E A x).

Definition confirmed os outcome d :=
  exists h, known C E A x fuel h (State (Stopped outcome) d) /\ log C x h os.

Theorem confirmed_sound os outcome d :
  confirmed os outcome d -> behavior C N x os outcome d.
Proof.
  intros (h & Hk & Hl). exists h. split.
  - now apply (known_sound C N E A x fuel J).
  - now apply log_exact.
Qed.

Theorem complete_or_gap os outcome d :
  behavior C N x os outcome d ->
  confirmed os outcome d \/
  exists h, exec C N x h (State (Stopped outcome) d) /\
            trace C x h = os /\ gap C N E A x fuel h.
Proof.
  intros (h & Hr & Ht).
  destruct (covered_or_pending C N E A x fuel J _ _ Hr) as [Hk|Hg].
  - left. exists h. split; [assumption|now apply log_exact].
  - right. now exists h.
Qed.

Theorem closed_behavior (done : closed C E A x fuel) os outcome d :
  confirmed os outcome d <-> behavior C N x os outcome d.
Proof.
  split; [apply confirmed_sound|]. intros (h & Hr & Ht). exists h.
  rewrite (closed_exact C N E A x fuel J done), log_exact. auto.
Qed.

Variable target : site K -> observation K -> Prop.
Definition found r h t o :=
  known C E A x fuel h t /\
  exists p f, h = p ++ [f] /\ r = Leaf (route p) (mark f) /\
              observe C x f = Some o /\ target (origin f) o.

Theorem found_exact r h t o :
  found r h t o <->
  known C E A x fuel h t /\ query C E x target r h t o.
Proof.
  rewrite query_exact. split.
  - intros (Hk & p & f & -> & -> & Ho & Ht).
    split; [assumption|]. split; [|apply route_snoc]. split.
    + apply forward_exact. now apply (known_rows C E A x fuel).
    + now exists p, f.
  - intros [Hk [[_ (p & f & -> & Ho & Ht)] He]].
    split; [assumption|]. exists p, f. split; [reflexivity|]. split; [|auto].
    apply address_injective. rewrite <- He. apply route_snoc.
Qed.

Theorem query_boundary r h t o :
  found r h t o <->
  occurs C N x target h t o /\ route h = address r /\ ~ gap C N E A x fuel h.
Proof.
  split.
  - intros H. apply found_exact in H as [Hk Hq].
    apply query_exact in Hq as [[_ Hobs] He].
    split; [split|split]; auto.
    + now apply (known_sound C N E A x fuel J).
    + intros Hg. exact (gap_excludes_known C N E A x fuel h Hg t Hk).
  - intros [[Hr (p & f & -> & Ho & Ht)] [He Hclear]].
    destruct (covered_or_pending C N E A x fuel J _ _ Hr) as [Hk|Hg];
      [|contradiction].
    split; [assumption|]. exists p, f. split; [reflexivity|]. split; [|auto].
    apply address_injective. rewrite <- He. apply route_snoc.
Qed.

(* Absence of open work does not validate an incomplete machine model.
   Progress must separately rule out stuck live configurations. *)
Definition progress := forall h pc d,
  exec C N x h (State (At pc) d) ->
  exists f, source f = State (At pc) d /\ N x f.

Theorem extends_to_stop (done : closed C E A x fuel) (live : progress)
    h t (Hr : exec C N x h t) :
  exists suffix outcome d,
    known C E A x fuel (h ++ suffix) (State (Stopped outcome) d).
Proof.
  pose proof (closed_exact C N E A x fuel J done) as exact_rows.
  assert (Hbound : length h <= fuel).
  { eapply known_bound. apply (exact_rows h t). assumption. }
  remember (fuel - length h) as n eqn:He.
  revert h t Hr Hbound He.
  induction n as [n IH] using lt_wf_ind. intros h [pos d] Hr Hbound He.
  destruct pos as [pc|out].
  - destruct (live h pc d Hr) as (f & Hsource & Hf).
    assert (Hnext : exec C N x (h ++ [f]) (after f)).
    { apply exec_snoc. rewrite Hsource. auto. }
    assert (Hsize : length (h ++ [f]) <= fuel).
    { eapply known_bound. apply (exact_rows _ _). exact Hnext. }
    assert (Hsmaller : fuel - length (h ++ [f]) < n).
    { rewrite length_app in *. simpl in *. lia. }
    destruct (IH _ Hsmaller _ _ Hnext Hsize eq_refl) as (tail & out & d' & Hk).
    exists (f :: tail), out, d'. now rewrite <- app_assoc in Hk.
  - exists [], out, d. rewrite app_nil_r. now apply exact_rows.
Qed.
End Reports.

Print Assumptions closed_behavior.
Print Assumptions query_boundary.
Print Assumptions extends_to_stop.
