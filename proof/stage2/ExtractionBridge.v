(* Work at one arbitrary legal input x of a fixed image and binding.
   State includes the environment. Split a native instruction at each
   observation cut, retaining silent steps. A direction identifies the
   native step, arm and case. Event includes PC, static role and fields.
   Paths are stored newest first, including revisits.

   The concrete loader, ISA/environment model, Isla-to-SMT translation
   and solver remain trusted. Instantiation must validate the binding
   and prove the Rust records satisfy the local hypotheses below. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Bridge.
Context {Input State Direction Event Result Node Ref : Type}.
Variable x : Input.

(* Independent semantics. Neither steps nor outcomes consult the forest. *)
Inductive outcome :=
| Returned (v : Result) | Faulted (v : Result) | Stalled (v : Result).
Variable initial : Input -> State.
Variable step : Input -> State -> Direction -> option Event -> State -> Prop.
Variable stop : Input -> State -> outcome -> Prop.

Definition path := list Direction.
Definition observation := (path * Event)%type.
Definition emit (p : path) (v : option Event) : list observation :=
  match v with None => [] | Some e => [(p,e)] end.

Inductive prefix : State -> path -> list observation -> path -> State -> Prop :=
| here s p : prefix s p [] p s
| advance s p d v t w q u :
    step x s d v t -> prefix t (d :: p) w q u ->
    prefix s p (emit (d :: p) v ++ w) q u.

Definition history s p w q o := exists t, prefix s p w q t /\ stop x t o.

CoInductive infinite : State -> Prop :=
| more s d v t : step x s d v t -> infinite t -> infinite s.

(* A node is an arrival, even when its step was computed by reuse. Read
   edge, terminal, pending and indexed under their OWN guards at x. *)
Variable root : Node.
Variable route : Node -> path.
Variable edge : Input -> Node -> Direction -> option Ref -> Node -> Prop.
Variable terminal : Input -> Node -> outcome -> Prop.
Variable pending : Input -> Node -> option State.
Variable label : Ref -> observation.
(* Each active case has one canonical slot at its full native cut. *)
Variable lookup : Input -> path -> option Ref.
Definition indexed i r := lookup i (fst (label r)) = Some r.
Definition issue (r : option Ref) := match r with None => [] | Some a => [a] end.

Inductive boundary :=
| Done (q : path) (o : outcome)
| Open (q : path) (s : State).

Inductive extracted : Node -> list Ref -> boundary -> Prop :=
| leaf n o : terminal x n o -> extracted n [] (Done (route n) o)
| cut n s : pending x n = Some s -> extracted n [] (Open (route n) s)
| follow n d r m rs b :
    edge x n d r m -> extracted m rs b -> extracted n (issue r ++ rs) b.

Inductive reached : Node -> Prop :=
| start : reached root
| next n d r m : reached n -> edge x n d r m -> reached m.

(* Local proof obligations only. In particular there is no assumption
   relating the two languages of histories. Check the original input,
   complete state and incoming path again at each use of a shared step. *)
Variable related : Node -> State -> Prop.
Variable height : Node -> nat.
Definition matches n d v t r m :=
  related m t /\ route m = d :: route n /\
  map label (issue r) = emit (route m) v /\ Forall (indexed x) (issue r).

Hypothesis entry : related root (initial x) /\ route root = [].
Hypothesis step_sound : forall n s d r m,
  related n s -> edge x n d r m ->
  exists v t, step x s d v t /\ matches n d v t r m.
Hypothesis step_covered : forall n s d v t,
  related n s -> pending x n = None -> step x s d v t ->
  exists r m, edge x n d r m /\ matches n d v t r m.
Hypothesis stop_sound : forall n s o, related n s -> terminal x n o -> stop x s o.
Hypothesis stop_covered : forall n s o,
  related n s -> pending x n = None -> stop x s o -> terminal x n o.
Hypothesis saved_state : forall n s t, related n s -> pending x n = Some t -> s = t.
Hypothesis progress : forall n s, related n s -> pending x n = None ->
  (exists o, stop x s o) \/ (exists d v t, step x s d v t).
Hypothesis finite : forall n d r m, edge x n d r m -> height m < height n.
Hypothesis issued : forall p r, lookup x p = Some r ->
  fst (label r) = p /\ exists n d m, reached n /\ edge x n d (Some r) m.

Theorem extraction_sound n rs b :
  extracted n rs b -> forall s, related n s ->
  Forall (indexed x) rs /\
  match b with
  | Done q o => history s (route n) (map label rs) q o
  | Open q t => prefix s (route n) (map label rs) q t
  end.
Proof.
  induction 1 as [n o H|n t H|n d r m rs b E _ IH]; intros s L.
  - split; [constructor|]. exists s. split; [constructor|eapply stop_sound; eauto].
  - split; [constructor|]. rewrite (saved_state n s t L H). constructor.
  - destruct (step_sound _ _ _ _ _ L E) as (v & t & S & M & P & A & I).
    destruct (IH t M) as [J B]. split; [now apply Forall_app|].
    rewrite map_app, A, P. rewrite P in B. destruct b as [q o|q u].
    + destruct B as (u & R & Z). exists u. split; [eapply advance; eauto|exact Z].
    + eapply advance; eauto.
Qed.

(* Step depth distinguishes even two equal stores at the same PC. *)
Lemma distinct_cuts s p w q t : prefix s p w q t ->
  Forall (fun a => length p < length (fst a)) w /\ NoDup (map fst w).
Proof.
  induction 1 as [|s p d v t w q u S R [D N]]; [split; constructor|].
  assert (F : Forall (fun a => length p < length (fst a)) w).
  { eapply Forall_impl; [|exact D]. simpl. intros. lia. }
  destruct v as [e|]; simpl; [|auto]. split.
  - constructor; [simpl; lia|exact F].
  - constructor; [|exact N]. rewrite in_map_iff. intros (a & A & I).
    rewrite Forall_forall in D. specialize (D a I).
    apply Nat.lt_neq in D. apply D. exact (f_equal (@length Direction) (eq_sym A)).
Qed.

Theorem occurrence_bijection rs b : extracted root rs b ->
  NoDup rs /\ NoDup (map fst (map label rs)) /\
  (forall i a, nth_error (map label rs) i = Some a <->
     exists r, nth_error rs i = Some r /\ indexed x r /\ label r = a).
Proof.
  intro H. destruct (extraction_sound _ _ _ H _ (proj1 entry)) as [I B].
  assert (N : NoDup (map fst (map label rs))).
  { destruct b.
    - destruct B as (t & R & _). exact (proj2 (distinct_cuts _ _ _ _ _ R)).
    - exact (proj2 (distinct_cuts _ _ _ _ _ B)). }
  split; [apply NoDup_map_inv in N; now apply NoDup_map_inv in N|].
  split; [exact N|]. intros i a. rewrite nth_error_map.
  destruct (nth_error rs i) as [r|] eqn:E; simpl.
  - split.
    + intro A. exists r. rewrite Forall_forall in I.
      split; [reflexivity|]. split; [apply I; eapply nth_error_In; eauto|now injection A].
    + intros (t & A & _ & B'). injection A as <-. now rewrite B'.
  - split; [discriminate|intros (r & A & _); discriminate].
Qed.

Definition confirmed n w q o :=
  exists rs, extracted n rs (Done q o) /\ w = map label rs.
Definition resumed n w q o :=
  exists rs p t suffix, extracted n rs (Open p t) /\
    w = map label rs ++ suffix /\ history t p suffix q o.

Lemma prefix_covered s p w q t : prefix s p w q t ->
  forall n o, related n s -> route n = p -> stop x t o ->
    confirmed n w q o \/ resumed n w q o.
Proof.
  induction 1 as [s p|s p d v t w q u S R IH]; intros n o L P Z; subst p.
  - destruct (pending x n) as [t|] eqn:C.
    + right. exists [], (route n), t, []. split; [now apply cut|].
      split; [reflexivity|]. exists t. split; [constructor|].
      now rewrite <- (saved_state _ _ _ L C).
    + left. exists []. split; [apply leaf; eapply stop_covered; eauto|reflexivity].
  - destruct (pending x n) as [a|] eqn:C.
    + right. exists [], (route n), a, (emit (d :: route n) v ++ w).
      split; [now apply cut|]. split; [reflexivity|]. exists u.
      rewrite <- (saved_state _ _ _ L C). split; [eapply advance; eauto|exact Z].
    + destruct (step_covered _ _ _ _ _ L C S) as (r & m & E & M & P & A & _).
      destruct (IH m o M P Z) as [(rs & H & W)|(rs & p & a & tail & H & W & T)].
      * left. exists (issue r ++ rs). split; [eapply follow; eauto|].
        now rewrite map_app, A, P, W.
      * right. exists (issue r ++ rs), p, a, tail.
        split; [eapply follow; eauto|]. split; [|exact T].
        now rewrite map_app, A, P, W, app_assoc.
Qed.

Lemma prefix_append s p w q t : prefix s p w q t ->
  forall tail k u, prefix t q tail k u -> prefix s p (w ++ tail) k u.
Proof.
  induction 1; intros; simpl; auto. rewrite <- app_assoc. eapply advance; eauto.
Qed.

Theorem history_coverage w q o :
  history (initial x) [] w q o <-> confirmed root w q o \/ resumed root w q o.
Proof.
  destruct entry as [L P]. split.
  - intros (t & R & Z). eapply prefix_covered; eauto.
  - intros [(rs & H & ->)|(rs & p & t & tail & H & -> & u & R & Z)].
    + rewrite <- P. exact (proj2 (extraction_sound _ _ _ H _ L)).
    + exists u. split; [|exact Z]. rewrite <- P.
      eapply prefix_append; [exact (proj2 (extraction_sound _ _ _ H _ L))|exact R].
Qed.

Definition resolved := forall rs p s, ~ extracted root rs (Open p s).

Theorem exact_histories : resolved -> forall w q o,
  confirmed root w q o <-> history (initial x) [] w q o.
Proof.
  intros C w q o. rewrite history_coverage. split; [now left|].
  intros [H|(rs & p & t & tail & H & _ )]; [exact H|].
  exfalso. exact (C rs p t H).
Qed.

(* A finite delivered forest cannot hide a live infinite run. A blocked
   configuration must be classified (e.g. Stalled) or have an open cut. *)
Lemma frontier_exists fuel n s : height n < fuel -> related n s ->
  exists rs b, extracted n rs b.
Proof.
  revert n s. induction fuel as [|fuel IH]; intros n s K L; [lia|].
  destruct (pending x n) as [t|] eqn:C.
  - exists [], (Open (route n) t). now apply cut.
  - destruct (progress _ _ L C) as [(o & Z)|(d & v & t & S)].
    + exists [], (Done (route n) o). apply leaf. eapply stop_covered; eauto.
    + destruct (step_covered _ _ _ _ _ L C S) as (r & m & E & M & _).
      pose proof (finite _ _ _ _ E).
      destruct (IH m t ltac:(lia) M) as (rs & b & B).
      exists (issue r ++ rs), b. eapply follow; eauto.
Qed.

Lemma rooted n : reached n -> (exists s, related n s) /\
  forall rs b, extracted n rs b -> exists pre, extracted root (pre ++ rs) b.
Proof.
  induction 1 as [|n d r m _ [(s & L) IH] E].
  - split; [exists (initial x); exact (proj1 entry)|].
    intros rs b H. now exists [].
  - destruct (step_sound _ _ _ _ _ L E) as (v & t & _ & M & _).
    split; [now exists t|]. intros rs b H.
    destruct (IH _ _ (follow _ _ _ _ _ _ E H)) as (pre & B).
    exists (pre ++ issue r). now rewrite <- app_assoc.
Qed.

(* A directory entry cannot hide in a disconnected component, including
   when the only evidence after it is an unresolved prefix. *)
Theorem directory_exact p r : lookup x p = Some r <->
  fst (label r) = p /\ exists rs b, extracted root rs b /\ In r rs.
Proof.
  split.
  - intro H. destruct (issued _ _ H) as (P & n & d & m & R & E).
    destruct (rooted _ R) as [(s & L) A].
    destruct (step_sound _ _ _ _ _ L E) as (v & t & _ & M & _).
    destruct (frontier_exists (S (height m)) m t ltac:(lia) M) as (rs & b & B).
    destruct (A _ _ (follow _ _ _ _ _ _ E B)) as (pre & T).
    split; [exact P|]. exists (pre ++ r :: rs), b.
    split; [exact T|apply in_or_app; right; now left].
  - intros (<- & rs & b & H & I).
    pose proof (proj1 (extraction_sound _ _ _ H _ (proj1 entry))) as A.
    rewrite Forall_forall in A. exact (A _ I).
Qed.

Theorem native_occurrences : resolved -> forall p e,
  (exists r, lookup x p = Some r /\ label r = (p,e)) <->
  exists w q o, history (initial x) [] w q o /\ In (p,e) w.
Proof.
  intros C p e. split.
  - intros (r & H & A). apply directory_exact in H as (_ & rs & b & B & I).
    destruct b as [q o|q t]; [|exfalso; exact (C rs q t B)].
    exists (map label rs), q, o. split.
    + apply (exact_histories C). now exists rs.
    + apply in_map_iff. now exists r.
  - intros (w & q & o & H & I). apply (exact_histories C) in H as (rs & B & ->).
    apply in_map_iff in I as (r & A & M). exists r. split; [|exact A].
    apply directory_exact. split; [now rewrite A|]. now exists rs, (Done q o).
Qed.

Lemma infinite_reaches_cut fuel n s : height n < fuel -> related n s -> infinite s ->
  exists rs p t, extracted n rs (Open p t) /\ infinite t.
Proof.
  revert n s. induction fuel as [|fuel IH]; intros n s K L D; [lia|].
  destruct (pending x n) as [a|] eqn:C.
  - exists [], (route n), a. split; [now apply cut|now rewrite <- (saved_state _ _ _ L C)].
  - destruct D as [s d v t S D].
    destruct (step_covered _ _ _ _ _ L C S) as (r & m & E & M & _).
    pose proof (finite _ _ _ _ E).
    destruct (IH m t ltac:(lia) M D) as (rs & p & u & B & I).
    exists (issue r ++ rs), p, u. split; [eapply follow; eauto|exact I].
Qed.

Theorem resolved_total : resolved ->
  ~ infinite (initial x) /\ exists w q o, history (initial x) [] w q o.
Proof.
  intro C. split.
  - intro D. destruct (infinite_reaches_cut (S (height root)) root (initial x)
      ltac:(lia) (proj1 entry) D) as (rs & p & t & H & _). exact (C rs p t H).
  - destruct (frontier_exists (S (height root)) root (initial x)
      ltac:(lia) (proj1 entry)) as (rs & [q o|p t] & H).
    + exists (map label rs), q, o. apply history_coverage. left. now exists rs.
    + exfalso. exact (C rs p t H).
Qed.
End Bridge.

Print Assumptions extraction_sound.
Print Assumptions distinct_cuts.
Print Assumptions occurrence_bijection.
Print Assumptions prefix_covered.
Print Assumptions prefix_append.
Print Assumptions history_coverage.
Print Assumptions exact_histories.
Print Assumptions frontier_exists.
Print Assumptions rooted.
Print Assumptions directory_exact.
Print Assumptions native_occurrences.
Print Assumptions infinite_reaches_cut.
Print Assumptions resolved_total.
