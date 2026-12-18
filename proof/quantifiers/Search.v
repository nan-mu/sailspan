From Stdlib Require Import Bool List.
From Sailspan.Quantifiers Require Import Paths Residual Boundary.
Import ListNotations.

(* Enumerations can repeat values. Neither the number of choices nor
   their type needs to coincide across paths. *)
Record enumeration (A : Type) := Enumerate {
  elements : list A;
  complete : forall a, In a elements
}.
Arguments Enumerate {A} _ _.
Arguments elements {A}.
Arguments complete {A}.

Record plan {X E R} (s : family X E R) := Plan {
  branches : enumeration (index s);
  tuples : forall i, enumeration (choices (branch s i))
}.
Arguments Plan {X E R} s _ _.
Arguments branches {X E R s}.
Arguments tuples {X E R s}.

Definition collect {A} (o : option A) := match o with
  | Some a => [a]
  | None => []
  end.

Lemma collect_exact {A} (o : option A) a : In a (collect o) <-> o = Some a.
Proof. destruct o; simpl; intuition congruence. Qed.

Section Enumeration.
Context {X E R : Type} {s : family X E R} (p : plan s).

Definition outputs (x : X) :=
  flat_map (fun i =>
    flat_map (fun u => collect (run (branch s i) x u)) (elements (tuples p i)))
    (elements (branches p)).

Theorem outputs_exact x w : In w (outputs x) <-> behaves s x w.
Proof.
  unfold outputs. rewrite in_flat_map. split.
  - intros (i & _ & H). apply in_flat_map in H. destruct H as (u & _ & H).
    exists i, u. now apply collect_exact.
  - intros (i & u & H). exists i. split; [apply complete|].
    apply in_flat_map. exists u. split; [apply complete|]. now apply collect_exact.
Qed.

Definition reachable (x : X) :=
  match outputs x with [] => false | _ => true end.

Lemma reachable_exact x : reachable x = true <-> covers s x.
Proof.
  rewrite covers_exact. unfold reachable. split.
  - destruct (outputs x) as [|w ws] eqn:H; [discriminate|].
    intros _. exists w. apply outputs_exact. rewrite H. now left.
  - intros (w & H). apply outputs_exact in H.
    destruct (outputs x); [contradiction|reflexivity].
Qed.
End Enumeration.

Definition eq_dec (A : Type) := forall a b : A, {a = b} + {a <> b}.

Record search_plan {X E R} (s : exploration X E R) := SearchPlan {
  resolved_paths : plan (finished s);
  open_paths : plan (pending s)
}.
Arguments SearchPlan {X E R} s _ _.
Arguments resolved_paths {X E R s}.
Arguments open_paths {X E R s}.

Inductive side := Left | Right.
Inductive verdict (X E R : Type) :=
| Equivalent
| Different (from : side) (x : X) (w : word E R)
| Unknown.
Arguments Equivalent {X E R}.
Arguments Different {X E R}.
Arguments Unknown {X E R}.

Section Search.
Context {X E R : Type}.
Variable eqW : eq_dec (word E R).

Lemma member_decidable (s : family X E R) (p : plan s) C : decidable_at C s.
Proof.
  intros x _ w. rewrite <- (outputs_exact p).
  destruct (in_dec eqW w (outputs p x)); auto.
Qed.

(* List only legal inputs. Completeness is needed solely on the contract. *)
Variable C : X -> bool.
Variable xs : list X.
Hypothesis exhaustive : forall x, C x = true -> In x xs.

Definition legal (x : X) := C x = true.
Definition domain := filter C xs.

Lemma domain_exact x : In x domain <-> legal x.
Proof.
  unfold domain, legal. rewrite filter_In. split; [tauto|auto].
Qed.

Definition candidates {s : family X E R} (p : plan s) :=
  flat_map (fun x => map (pair x) (outputs p x)) domain.

Lemma candidate_exact {s} (p : @plan X E R s) x w :
  In (x,w) (candidates p) <-> legal x /\ behaves s x w.
Proof.
  unfold candidates. rewrite in_flat_map. split.
  - intros (y & Hy & H). apply in_map_iff in H. destruct H as (v & He & Hv).
    injection He as -> ->. split; [now apply domain_exact|now apply (outputs_exact p)].
  - intros [Hx Hw]. exists x. split; [now apply domain_exact|].
    apply in_map. now apply outputs_exact.
Qed.

Definition search {s t : family X E R} (p : plan s) (q : plan t) :=
  find (fun xw => if in_dec eqW (snd xw) (outputs q (fst xw)) then false else true)
    (candidates p).

Lemma search_hit {s t} (p : @plan X E R s) (q : plan t) x w :
  search p q = Some (x,w) -> residual legal s t x w.
Proof.
  unfold search. intro H. apply find_some in H. destruct H as [Hin Hout].
  apply candidate_exact in Hin. apply residual_exact. cbn in Hout.
  destruct (in_dec eqW w (outputs q x)) as [|Hmiss]; [discriminate|].
  rewrite <- (outputs_exact q x w). tauto.
Qed.

Theorem search_clear {s t} (p : @plan X E R s) (q : plan t) :
  search p q = None <-> clear legal s t.
Proof.
  split.
  - unfold search. intros H x w Hr. apply residual_exact in Hr.
    destruct Hr as (Hx & Hs & Ht).
    pose proof (find_none _ _ H (x,w) (proj2 (candidate_exact p x w) (conj Hx Hs))) as Hn.
    cbn in Hn. destruct (in_dec eqW w (outputs q x)); [|discriminate].
    now apply Ht, (outputs_exact q).
  - intro H. destruct (search p q) as [[x w]|] eqn:Hr; [|reflexivity].
    exfalso. exact (H x w (search_hit p q x w Hr)).
Qed.

Theorem search_both {s t} (p : @plan X E R s) (q : plan t) :
  search p q = None /\ search q p = None <-> same legal s t.
Proof.
  rewrite !search_clear. apply both_residuals.
  - exact (member_decidable s p legal).
  - exact (member_decidable t q legal).
Qed.

Definition closed_at {s : exploration X E R} (p : search_plan s) x :=
  reachable (resolved_paths p) x && negb (reachable (open_paths p) x).

Lemma closed_at_exact {s} (p : @search_plan X E R s) x :
  closed_at p x = true <-> settled s x.
Proof.
  unfold closed_at, settled. rewrite andb_true_iff, negb_true_iff,
    <- (reachable_exact (resolved_paths p)), <- (reachable_exact (open_paths p)).
  destruct (reachable (open_paths p) x); intuition congruence.
Qed.

Context {s t : exploration X E R} (p : search_plan s) (q : search_plan t).

Definition safe :=
  match domain with
  | [] => false
  | _ :: _ => forallb (fun x => closed_at p x && closed_at q x) domain
  end.

Lemma safe_exact : safe = true <-> ready legal s t.
Proof.
  assert (Hall : forallb (fun x => closed_at p x && closed_at q x) domain = true <->
                 forall x, legal x -> settled s x /\ settled t x).
  { rewrite forallb_forall. split; intros H x Hx.
    - rewrite <- !closed_at_exact with (p := p), <- (closed_at_exact q),
        <- andb_true_iff. apply H. now apply domain_exact.
    - rewrite andb_true_iff, !closed_at_exact. apply H. now apply domain_exact. }
  unfold safe, ready. rewrite <- Hall.
  destruct domain as [|x rest] eqn:Hd.
  - split; [discriminate|]. intros [(y & Hy) _].
    apply domain_exact in Hy. now rewrite Hd in Hy.
  - split; [|tauto]. intro H. split; [|exact H]. exists x.
    apply domain_exact. rewrite Hd. now left.
Qed.

Definition decide : verdict X E R :=
  if safe then
    match search (resolved_paths p) (resolved_paths q) with
    | Some (x,w) => Different Left x w
    | None =>
        match search (resolved_paths q) (resolved_paths p) with
        | Some (x,w) => Different Right x w
        | None => Equivalent
        end
    end
  else Unknown.

Theorem equivalent_exact :
  decide = Equivalent <-> ready legal s t /\ same legal (finished s) (finished t).
Proof.
  rewrite <- safe_exact, <- (search_both (resolved_paths p) (resolved_paths q)).
  unfold decide. destruct safe,
    (search (resolved_paths p) (resolved_paths q)) as [[x w]|],
    (search (resolved_paths q) (resolved_paths p)) as [[y v]|]; intuition congruence.
Qed.

Theorem unknown_exact : decide = Unknown <-> ~ ready legal s t.
Proof.
  rewrite <- safe_exact. unfold decide. destruct safe; [|intuition congruence].
  destruct (search (resolved_paths p) (resolved_paths q)) as [[x w]|],
    (search (resolved_paths q) (resolved_paths p)) as [[y v]|]; intuition congruence.
Qed.

Definition blocked (m : exploration X E R) x :=
  ~ covers (finished m) x \/ covers (pending m) x.

Lemma blocked_exact {m} (a : @search_plan X E R m) x :
  closed_at a x = false <-> blocked m x.
Proof.
  unfold closed_at, blocked. rewrite <- (reachable_exact (resolved_paths a)),
    <- (reachable_exact (open_paths a)).
  destruct (reachable (resolved_paths a) x), (reachable (open_paths a) x);
    simpl; intuition congruence.
Qed.

Theorem unknown_reason :
  decide = Unknown <->
  (forall x, ~ legal x) \/ exists x, legal x /\ (blocked s x \/ blocked t x).
Proof.
  rewrite unknown_exact. split.
  - intro H. destruct domain as [|x xs'] eqn:Hd.
    + left. intros y Hy. apply domain_exact in Hy. now rewrite Hd in Hy.
    + right.
      destruct (find (fun y => negb (closed_at p y && closed_at q y)) domain)
        as [y|] eqn:Hfind.
      * apply find_some in Hfind. destruct Hfind as [Hy Hbad].
        exists y. split; [now apply domain_exact|].
        rewrite negb_true_iff, andb_false_iff, !blocked_exact in Hbad. exact Hbad.
      * exfalso. apply H. split.
        -- exists x. apply domain_exact. rewrite Hd. now left.
        -- intros y Hy. apply domain_exact in Hy.
           pose proof (find_none _ _ Hfind y Hy) as Hok.
           now rewrite negb_false_iff, andb_true_iff, !closed_at_exact in Hok.
  - intros [H|(x & Hx & Hbad)] [(y & Hy) Hr].
    + exact (H y Hy).
    + specialize (Hr x Hx). unfold blocked in Hbad. unfold settled in Hr. tauto.
Qed.

Theorem different_witness d x w :
  decide = Different d x w ->
  ready legal s t /\
  match d with
  | Left => residual legal (finished s) (finished t) x w
  | Right => residual legal (finished t) (finished s) x w
  end.
Proof.
  unfold decide. destruct safe eqn:Hs; [|discriminate].
  intro H. split; [now apply safe_exact|].
  destruct (search (resolved_paths p) (resolved_paths q)) as [[y v]|] eqn:Hp.
  - injection H as <- <- <-. now apply (search_hit (resolved_paths p) (resolved_paths q)).
  - destruct (search (resolved_paths q) (resolved_paths p)) as [[y v]|] eqn:Hq;
      [|discriminate].
    injection H as <- <- <-. now apply (search_hit (resolved_paths q) (resolved_paths p)).
Qed.

Theorem different_exact :
  (exists d x w, decide = Different d x w) <->
  ready legal s t /\ ~ same legal (finished s) (finished t).
Proof.
  split.
  - intros (d & x & w & H). pose proof (proj1 (different_witness d x w H)) as Hr.
    split; [assumption|]. intro He.
    pose proof (proj2 equivalent_exact (conj Hr He)). congruence.
  - intros [Hr Hne]. destruct decide as [|d x w|] eqn:H.
    + exfalso. apply Hne. now apply equivalent_exact in H.
    + now exists d, x, w.
    + now exfalso; apply (proj1 unknown_exact H).
Qed.

(* The proof-carrying entry point requires input exhaustiveness. Its
   specification refers directly to executions with arbitrary continuations. *)
Definition separates (source target : exploration X E R) x w :=
  forall a b, legal x /\ meaning source a x (Some w) /\
    ~ meaning target b x (Some w) /\ exists v, meaning target b x (Some v).

Definition justified (v : verdict X E R) :=
  match v with
  | Equivalent => ready legal s t /\ forall a b, agree legal s t a b
  | Different d x w =>
      ready legal s t /\
      match d with Left => separates s t x w | Right => separates t s x w end
  | Unknown =>
      (forall x, ~ legal x) \/ exists x, legal x /\ (blocked s x \/ blocked t x)
  end.

Theorem decide_sound : justified decide.
Proof.
  destruct decide as [|d x w|] eqn:H.
  - apply equivalent_exact in H. destruct H as [Hr He].
    split; [exact Hr|]. intros a b. now apply (comparison_exact legal s t Hr).
  - apply different_witness in H. destruct H as [Hr H].
    split; [exact Hr|]. destruct d; intros a b.
    + apply (residual_meaning legal s t x w); [|exact H].
      exact (proj2 Hr x (proj1 H)).
    + apply (residual_meaning legal t s x w); [|exact H].
      now apply and_comm, (proj2 Hr x (proj1 H)).
  - now apply unknown_reason.
Qed.

Definition checked : {v | justified v} := exist _ decide decide_sound.
End Search.
