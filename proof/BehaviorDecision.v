From Stdlib Require Import Bool List.
From Sailspan Require Import BehaviorComparison.

(* A backend may suggest arbitrary models. Only checked models and proofs
   of impossibility can discharge queries. The contract scopes every query. *)
Inductive failure := Timeout | SolverUnknown | UncheckedRefutation.
Inductive response {X : Type} (C q : X -> bool) :=
| Candidate (x : X)
| Refuted (proof : forall x, C x = true -> q x = false)
| Deferred (why : failure).
Arguments Candidate {X C q}.
Arguments Refuted {X C q}.
Arguments Deferred {X C q}.

Definition backend {X : Type} (C : X -> bool) := forall q, response C q.

Inductive issue (X : Type) := Unsolved (why : failure) | BadModel (x : X).
Arguments Unsolved {X}.
Arguments BadModel {X}.

Inductive answer (X A : Type) :=
| Found (x : X) (a : A)
| Absent
| Blocked (why : issue X).
Arguments Found {X A}.
Arguments Absent {X A}.
Arguments Blocked {X A}.

Definition present {X A : Type} (f : X -> option A) (x : X) :=
  match f x with Some _ => true | None => false end.

Section Queries.
Context {X : Type} {C : X -> bool} (solve : backend C).
Context {A : Type} (f : X -> option A).

Definition ask : answer X A :=
  match solve (present f) with
  | Candidate x =>
      if C x then
        match f x with Some a => Found x a | None => Blocked (BadModel x) end
      else Blocked (BadModel x)
  | Refuted _ => Absent
  | Deferred why => Blocked (Unsolved why)
  end.

Definition stalled (why : issue X) :=
  match why with
  | Unsolved r => solve (present f) = Deferred r
  | BadModel x => solve (present f) = Candidate x /\ (C x = false \/ f x = None)
  end.

Lemma ask_spec :
  match ask with
  | Found x a => C x = true /\ f x = Some a
  | Absent => forall x, C x = true -> f x = None
  | Blocked why => stalled why
  end.
Proof.
  unfold ask, stalled. destruct (solve (present f)) as [x|H|why] eqn:Hs.
  - destruct (C x) eqn:Hx; [destruct (f x) eqn:Hf|]; simpl; auto.
  - intros x Hx. clear Hs. specialize (H x Hx). unfold present in H.
    destruct (f x); [discriminate|reflexivity].
  - reflexivity.
Qed.
End Queries.

Inductive side := Left | Right.
Inductive stage := Domain | Coverage (d : side) | Residual (d : side).
Inductive reason (X : Type) :=
| NoCertificate (d : side)
| EmptyContract
| CoverageGap (d : side) (x : X) (g : gap)
| QueryFailure (at_stage : stage) (why : issue X).
Arguments NoCertificate {X}.
Arguments EmptyContract {X}.
Arguments CoverageGap {X}.
Arguments QueryFailure {X}.

Inductive verdict (X O : Type) :=
| Equivalent
| Different (from_side : side) (x : X) (unmatched : O) (opposing : list O)
| Unknown (why : reason X).
Arguments Equivalent {X O}.
Arguments Different {X O}.
Arguments Unknown {X O}.

Definition any_input {X : Type} (_ : X) := Some tt.

Section Decision.
Context {X O : Type} {C : X -> bool} (solve : backend C).
Variable eqO : forall a b : O, {a = b} + {a <> b}.
Variables (P Q : program X O) (s t : summary X O).
Variables (left_cert : option (certificate C P s)) (right_cert : option (certificate C Q t)).

Definition decide : verdict X O :=
  match left_cert, right_cert with
  | None, _ => Unknown (NoCertificate Left)
  | _, None => Unknown (NoCertificate Right)
  | Some _, Some _ =>
    match ask solve any_input with
    | Blocked r => Unknown (QueryFailure Domain r)
    | Absent => Unknown EmptyContract
    | Found _ _ =>
      match ask solve (obstruction s) with
      | Blocked r => Unknown (QueryFailure (Coverage Left) r)
      | Found x g => Unknown (CoverageGap Left x g)
      | Absent =>
        match ask solve (obstruction t) with
        | Blocked r => Unknown (QueryFailure (Coverage Right) r)
        | Found x g => Unknown (CoverageGap Right x g)
        | Absent =>
          match ask solve (residual eqO s t) with
          | Blocked r => Unknown (QueryFailure (Residual Left) r)
          | Found x o => Different Left x o (outputs t x)
          | Absent =>
            match ask solve (residual eqO t s) with
            | Blocked r => Unknown (QueryFailure (Residual Right) r)
            | Found x o => Different Right x o (outputs s x)
            | Absent => Equivalent
            end
          end
        end
      end
    end
  end.

Definition ready :=
  (exists x, C x = true) /\ covered C s /\ covered C t /\
  left_cert <> None /\ right_cert <> None.

Definition failed_query (st : stage) (why : issue X) :=
  match st with
  | Domain => stalled solve any_input why
  | Coverage Left => stalled solve (obstruction s) why
  | Coverage Right => stalled solve (obstruction t) why
  | Residual Left => stalled solve (residual eqO s t) why
  | Residual Right => stalled solve (residual eqO t s) why
  end.

Definition remaining (why : reason X) :=
  match why with
  | NoCertificate Left => left_cert = None
  | NoCertificate Right => right_cert = None
  | EmptyContract => forall x, C x = false
  | CoverageGap d x g =>
      C x = true /\ obstruction (match d with Left => s | Right => t end) x = Some g
  | QueryFailure st r => failed_query st r
  end.

Definition separates d :=
  match d with Left => witness C P Q | Right => witness C Q P end.

Definition justified (v : verdict X O) :=
  match v with
  | Equivalent => ready /\ same_behavior C P Q
  | Different d x o ys => ready /\ separates d x o ys
  | Unknown why => remaining why
  end.

Theorem decide_sound : justified decide.
Proof.
  unfold decide, justified, ready, remaining.
  destruct left_cert as [cs|]; [|reflexivity].
  destruct right_cert as [ct|]; [|reflexivity].
  pose proof (ask_spec solve any_input) as Hd.
  destruct (ask solve any_input) as [x a| |r]; [| |exact Hd].
  2: { intro y. destruct (C y) eqn:Hy; [specialize (Hd y Hy); discriminate|reflexivity]. }
  destruct Hd as [Hx _].
  pose proof (ask_spec solve (obstruction s)) as Hs.
  destruct (ask solve (obstruction s)); [exact Hs| |exact Hs].
  pose proof (ask_spec solve (obstruction t)) as Ht.
  destruct (ask solve (obstruction t)); [exact Ht| |exact Ht].
  assert (Hready : (exists y, C y = true) /\ covered C s /\ covered C t /\
                   Some cs <> None /\ Some ct <> None).
  { repeat split; [now exists x|exact Hs|exact Ht|discriminate|discriminate]. }
  pose proof (ask_spec solve (residual eqO s t)) as Hst.
  destruct (ask solve (residual eqO s t)) as [y o| |r]; [| |exact Hst].
  - split; [assumption|].
    destruct Hst as [Hy Hr]. exact (residual_witness C eqO _ _ _ _ cs ct Hs Ht y o Hy Hr).
  - pose proof (ask_spec solve (residual eqO t s)) as Hts.
    destruct (ask solve (residual eqO t s)) as [y o| |r]; [| |exact Hts].
    + split; [assumption|].
      destruct Hts as [Hy Hr]. exact (residual_witness C eqO _ _ _ _ ct cs Ht Hs y o Hy Hr).
    + split; [assumption|].
      now apply (proj1 (both_residuals C eqO _ _ _ _ cs ct Hs Ht)).
Qed.

Corollary equivalent_sound :
  decide = Equivalent ->
  (exists x, C x = true) /\ same_behavior C P Q /\
  forall x, C x = true ->
    ((exists o, P x (Some o)) /\ ~ P x None) /\
    ((exists o, Q x (Some o)) /\ ~ Q x None).
Proof.
  intro H. pose proof decide_sound as Hv. rewrite H in Hv.
  destruct Hv as [(Hdom & Hs & Ht & Hl & Hr) He].
  destruct left_cert as [cs|], right_cert as [ct|]; try contradiction.
  split; [assumption|]. split; [assumption|]. intros x Hx. split.
  - exact (all_complete C _ _ cs Hs x Hx).
  - exact (all_complete C _ _ ct Ht x Hx).
Qed.

Corollary different_sound d x o ys :
  decide = Different d x o ys -> separates d x o ys /\ ~ same_behavior C P Q.
Proof.
  intro H. pose proof decide_sound as Hv. rewrite H in Hv.
  destruct Hv as [_ Hw]. split; [assumption|].
  destruct d; destruct Hw as (Hx & Hp & Hq & _); intro He; apply Hq;
    now apply (He x Hx).
Qed.

Corollary unknown_sound why : decide = Unknown why -> remaining why.
Proof. intro H. pose proof decide_sound as Hv. now rewrite H in Hv. Qed.

(* Only the five queries above need to be decidable. In particular this
   does not require a decision procedure for arbitrary symbolic inputs. *)
Definition resolved := forall st r, ~ failed_query st r.

Theorem no_unknown : ready -> resolved -> forall why, decide <> Unknown why.
Proof.
  intros ((x & Hx) & Hs & Ht & Hl & Hr) Hdone why H.
  apply unknown_sound in H. destruct why as [d| |d y g|st r].
  - destruct d; contradiction.
  - specialize (H x). congruence.
  - destruct H as [Hy Hg]. destruct d.
    + specialize (Hs y Hy). congruence.
    + specialize (Ht y Hy). congruence.
  - exact (Hdone st r H).
Qed.

Theorem equivalent_complete : ready -> resolved ->
  (decide = Equivalent <-> same_behavior C P Q).
Proof.
  intros Hr Hd. split; [intro H; now apply equivalent_sound in H; tauto|].
  intro He. destruct decide eqn:Hv; [reflexivity| |].
  - now exfalso; apply (proj2 (different_sound _ _ _ _ Hv)).
  - now exfalso; apply (no_unknown Hr Hd _ Hv).
Qed.

Theorem different_complete : ready -> resolved ->
  ((exists d x o ys, decide = Different d x o ys) <-> ~ same_behavior C P Q).
Proof.
  intros Hr Hd. split.
  - intros (d & x & o & ys & H). now apply (proj2 (different_sound _ _ _ _ H)).
  - intro H. destruct decide as [|d x o ys|why] eqn:Hv.
    + exfalso. apply H. now apply (equivalent_complete Hr Hd).
    + exists d, x, o, ys. reflexivity.
    + now exfalso; apply (no_unknown Hr Hd _ Hv).
Qed.
End Decision.

(* Executable reference solver. The enumeration may contain duplicates
   and illegal inputs. It must include every legal input. *)
Section Enumeration.
Context {X : Type} (C : X -> bool) (xs : list X).
Variable exhaustive : forall x, C x = true -> In x xs.

Definition candidate (q : X -> bool) := find (fun x => C x && q x) xs.

Lemma absent_from_domain q :
  candidate q = None -> forall x, C x = true -> q x = false.
Proof.
  intros H x Hx. unfold candidate in H.
  pose proof (find_none _ _ H x (exhaustive x Hx)) as Hn.
  cbv beta in Hn. now rewrite Hx in Hn.
Qed.

Definition checked_search q :
  {r : response C q |
   match r with
   | Candidate x => C x = true /\ q x = true
   | Refuted _ => True
   | Deferred _ => False
   end}.
Proof.
  destruct (candidate q) as [x|] eqn:H.
  - exists (Candidate x). unfold candidate in H. apply find_some in H.
    apply andb_true_iff. exact (proj2 H).
  - exists (Refuted (absent_from_domain q H)). exact I.
Defined.

Definition enumerate : backend C := fun q => proj1_sig (checked_search q).

Lemma enumeration_progress {A} (f : X -> option A) why :
  ~ stalled enumerate f why.
Proof.
  pose proof (proj2_sig (checked_search (present f))) as H.
  unfold stalled, enumerate. destruct (proj1_sig (checked_search (present f)));
    try contradiction; destruct why as [r|y]; try discriminate;
    intros [He Hbad]; try discriminate.
  injection He as <-. destruct H as [Hx Hf].
  unfold present in Hf. destruct Hbad as [Hbad|Hbad]; [congruence|].
  rewrite Hbad in Hf. discriminate.
Qed.

Context {O : Type} (eqO : forall a b : O, {a = b} + {a <> b}).
Variables (P Q : program X O) (s t : summary X O).
Variables (cs : option (certificate C P s)) (ct : option (certificate C Q t)).

Theorem enumeration_resolved : resolved enumerate eqO s t.
Proof.
  intros [|[]|[]] r; apply enumeration_progress.
Qed.

Theorem finite_decision :
  let v := decide enumerate eqO P Q s t cs ct in
  (v = Equivalent <-> ready P Q s t cs ct /\ same_behavior C P Q) /\
  ((exists d x o ys, v = Different d x o ys) <->
    ready P Q s t cs ct /\ ~ same_behavior C P Q) /\
  ((exists why, v = Unknown why) <-> ~ ready P Q s t cs ct).
Proof.
  cbv zeta. pose proof (decide_sound enumerate eqO P Q s t cs ct) as Hv.
  split.
  - split.
    + intro H. now rewrite H in Hv.
    + intros [Hr He]. now apply (equivalent_complete enumerate eqO _ _ _ _ _ _ Hr enumeration_resolved).
  - split; split.
    + intros (d & x & o & ys & H). rewrite H in Hv. split; [exact (proj1 Hv)|].
      exact (proj2 (different_sound enumerate eqO _ _ _ _ _ _ d x o ys H)).
    + intros [Hr Hne]. now apply (different_complete enumerate eqO _ _ _ _ _ _ Hr enumeration_resolved).
    + intros (why & H) Hr. exact (no_unknown enumerate eqO _ _ _ _ _ _ Hr enumeration_resolved why H).
    + intro Hnr. destruct (decide enumerate eqO P Q s t cs ct) as [|d x o ys|why].
      * exact (False_rect _ (Hnr (proj1 Hv))).
      * exact (False_rect _ (Hnr (proj1 Hv))).
      * now exists why.
Qed.
End Enumeration.

Print Assumptions decide_sound.
Print Assumptions equivalent_sound.
Print Assumptions different_sound.
Print Assumptions unknown_sound.
Print Assumptions equivalent_complete.
Print Assumptions different_complete.
Print Assumptions finite_decision.
