(* The two stages use separate logical libraries. Keep the Stage 2 names
   qualified, in particular the different notions of step and history. *)
From Stdlib Require Import List Bool Arith NArith Permutation Lia.
From SailspanStage1 Require Import SailStep LocalStep SolverBranch ForwardForest
  ObservationDecode RouteBBridge Stage1Main.
From Sailspan.commutation Require Import ExtractionBridge Effects MapEffects
  Joint JointV6 JointV6Supply Coverage Shared Choices PrivateChunks SuffixInvariance.
Import ListNotations SailStep LocalStep SolverBranch ForwardForest
  ObservationDecode RouteBBridge Stage1Main.
Module B := ExtractionBridge.
Local Arguments B.advance {Input State Direction Event x step s p d v t w q u} _ _.

Definition event_of A := Occurrence (ArchPayload A) (ArchProvenance A).
Definition hist A := JointHistory (ArchPayload A) (ArchProvenance A).

(* A native instruction takes one silent choice step. Drain its entire
   emission before the next choice, even on a fault. Directions distinguish
   both the choice and each individual observation cut. *)
Section NativeCuts.
Variable A : SailArch.
Local Abbreviation E := (event_of A).
Local Abbreviation U := (ArchInput A).
Definition direction := (ArchChoice A + E)%type.
Definition path := list direction.
Definition word := list (path * E).
Definition result := @B.outcome Outcome.
Definition outcome_of (o : result) :=
  match o with B.Returned v | B.Faulted v | B.Stalled v => v end.

Inductive cursor :=
| Ready (s : ArchState A)
| Emit (e : E) (k : cursor)
| Halt (o : result) (s : ArchState A).

Definition start (u : U) := Ready (init_state A u).
Definition drain (es : list E) (k : cursor) := fold_right Emit k es.
Inductive tick (u : U) : cursor -> direction -> option E -> cursor -> Prop :=
| normal s c es t : SailStep.step A s c = StepNormal es t ->
    tick u (Ready s) (inl c) None (drain es (Ready t))
| finish s c es a t : SailStep.step A s c = StepFinish es a t ->
    tick u (Ready s) (inl c) None (drain es (Halt (B.Returned (OutFinish a)) t))
| fault s c es code off width t : SailStep.step A s c = StepFault es code off width t ->
    tick u (Ready s) (inl c) None
      (drain es (Halt (B.Faulted (OutFault code off width)) t))
| issue e k : tick u (Emit e k) (inr e) (Some e) k.

Definition stop (_ : U) (k : cursor) (o : result) := exists t, k = Halt o t.

(* Meaning of a complete continuation, independent of both forests. *)
Fixpoint accepts (k : cursor) (es : list E) (o : result) : Prop :=
  match k with
  | Ready s => is_terminal (outcome_of o) = true /\
      exists n t, ExecPrefix A n s (mkHistory es (outcome_of o)) t
  | Emit e k' => exists tail, es = e :: tail /\ accepts k' tail o
  | Halt r _ => es = [] /\ r = o
  end.

Lemma drain_accepts es k xs o : accepts (drain es k) xs o ->
  exists ys, xs = es ++ ys /\ accepts k ys o.
Proof.
  revert xs. induction es as [|e es IH]; intros xs H.
  - exists xs. auto.
  - destruct H as (zs & -> & H). destruct (IH _ H) as (ys & -> & K).
    exists ys. auto.
Qed.

Lemma prefix_accepts u k p w q t o :
  B.prefix u tick k p w q t -> stop u t o -> accepts k (map snd w) o.
Proof.
  intros P Z. induction P as [s p|s p d v t w q r S P IH].
  - destruct Z as [t ->]. split; reflexivity.
  - specialize (IH Z). destruct S as [s c es t H|s c es a t H|s c es f i n t H|e k].
    + destruct (drain_accepts _ _ _ _ IH) as (ys & Y & T & n & r' & R).
      cbn. rewrite Y. split; [exact T|]. exists (S n), r'.
      exact (ExecNormal A n s c es t _ r' H R).
    + destruct (drain_accepts _ _ _ _ IH) as (ys & Y & -> & <-).
      cbn. rewrite Y, app_nil_r. split; [reflexivity|].
      exists 1, t. exact (ExecFinish A 0 s c es a t H).
    + destruct (drain_accepts _ _ _ _ IH) as (ys & Y & -> & <-).
      cbn. rewrite Y, app_nil_r. split; [reflexivity|].
      exists 1, t. exact (ExecFault A 0 s c es f i n t H).
    + exists (map snd w). auto.
Qed.

Definition unpack_history (w : word) (o : result) : hist A :=
  mkHistory (map snd w) (outcome_of o).

Lemma cuts_sound u w q o : legal_input A u ->
  B.history u tick stop (start u) [] w q o -> O_P A u (unpack_history w o).
Proof.
  intros L (t & P & Z). destruct (prefix_accepts _ _ _ _ _ _ _ P Z) as (T & n & r & R).
  exists n, r. exact (conj (conj L R) T).
Qed.

Definition realizes u k (h : hist A) :=
  forall p, exists w q o, B.history u tick stop k p w q o /\ unpack_history w o = h.

Lemma drain_realizes u es k h :
  realizes u k h -> realizes u (drain es k) (append_events es h).
Proof.
  intros H. induction es as [|e es IH].
  - destruct h. exact H.
  - intros p. destruct (IH (inr e :: p)) as (w & q & o & (t & P & Z) & W).
    exists (((inr e :: p),e) :: w), q, o. split.
    + exists t. split; [exact (B.advance (issue u e _) P)|exact Z].
    + change (append_events [e] (unpack_history w o) = append_events (e :: es) h).
      now rewrite W.
Qed.

Lemma silent_realizes u s c k h :
  tick u (Ready s) (inl c) None k -> realizes u k h -> realizes u (Ready s) h.
Proof.
  intros S H p. destruct (H (inl c :: p)) as (w & q & o & (t & P & Z) & W).
  exists w, q, o. split; [|exact W]. exists t.
  split; [exact (B.advance S P)|exact Z].
Qed.

Lemma halt_realizes u es o t :
  realizes u (drain es (Halt o t)) (mkHistory es (outcome_of o)).
Proof.
  replace (mkHistory es (outcome_of o)) with
    (append_events es (mkHistory [] (outcome_of o))) by (unfold append_events; cbn; now rewrite app_nil_r).
  apply drain_realizes. intro p. exists [], p, o. split; [|reflexivity].
  exists (Halt o t). split; [constructor|now exists t].
Qed.

Lemma cuts_complete u n s h t : ExecPrefix A n s h t ->
  is_terminal (hist_outcome h) = true -> realizes u (Ready s) h.
Proof.
  induction 1 as [s|n s c es t h r H _ IH|n s c es a t H|n s c es f i b t H];
    intro T; [discriminate| | |].
  - eapply silent_realizes; [eapply normal; exact H|]. apply drain_realizes, IH, T.
  - eapply silent_realizes; [eapply finish; exact H|]. apply halt_realizes.
  - eapply silent_realizes; [eapply fault; exact H|]. apply halt_realizes.
Qed.

(* A terminal is accepted only at a guarded leaf of this very Stage 1
   result. A node retains the original incoming path, even at shared PCs. *)
Record arrival := Arrival {
  place : cursor;
  route : path;
  seen : word
}.
Definition root u := Arrival (start u) [] [].
Definition related u n s :=
  place n = s /\ B.prefix u tick (start u) [] (seen n) (route n) s.
Definition terminal st u n o :=
  stop u (place n) o /\ B_P A st u (unpack_history (seen n) o).
Definition closed (_ : U) (_ : arrival) : option cursor := None.

Record forest := Forest {
  ref : Type;
  edge : U -> arrival -> direction -> option ref -> arrival -> Prop;
  label : ref -> path * E;
  lookup : U -> path -> option ref
}.

(* Two local edge obligations, with the index checked at the same input.
   There is no assumption about equality of languages or terminal lists. *)
Record faithful (F : forest) (u : U) : Prop := {
  sound_edge : forall n s d r m, related u n s -> edge F u n d r m ->
    exists v t, tick u s d v t /\
      B.matches u route (label F) (lookup F) (related u) n d v t r m;
  covers_step : forall n s d v t, related u n s -> tick u s d v t ->
    exists r m, edge F u n d r m /\
      B.matches u route (label F) (lookup F) (related u) n d v t r m
}.

Definition ran (st : ExplorerState A) :=
  exists (Key V : Type) (D : N -> ThreeWayDispatcher A Key V) (ro : RuntimeOracle A),
    ForwardRun A Key V D ro (init_explorer A) st.
Definition complete (st : ExplorerState A) :=
  ran st /\ exp_work A st = [] /\ exp_pending A st = [].

Lemma leaves_exact st : complete st -> forall u h, B_P A st u h <-> O_P A u h.
Proof.
  intros ((K & V & D & ro & R) & W & P).
  exact (stage1_exact_equivalence A K V D ro st R W P).
Qed.

Lemma no_open_cut F st u : B.resolved u (root u) route (edge F) (terminal st) closed.
Proof.
  intros rs p s X. remember (B.Open p s) as b.
  induction X; [discriminate|discriminate|auto].
Qed.

Lemma entry u : related u (root u) (start u) /\ route (root u) = [].
Proof. repeat split. constructor. Qed.

Definition confirmed F st u :=
  B.confirmed u route (edge F) (terminal st) closed (label F) (root u).

Lemma confirmed_exact F st u : complete st -> faithful F u -> legal_input A u ->
  forall w q o, confirmed F st u w q o <-> B.history u tick stop (start u) [] w q o.
Proof.
  intros C [S K] L.
  apply (B.exact_histories u start tick stop (root u) route (edge F)
    (terminal st) closed (label F) (lookup F) (related u) (entry u) S).
  - intros n s d v t R _. apply K, R.
  - intros n s o [<- _] [Z _]. exact Z.
  - intros n s o [<- P] _ Z. split; [exact Z|].
    apply (leaves_exact st C). eapply cuts_sound; [exact L|].
    exists (place n). split; eassumption.
  - discriminate.
  - apply no_open_cut.
Qed.

(* Keep the full indexed replay witness. Erasing path tags below only
   projects to the Stage 1 history type, including site and provenance. *)
Definition extracted F st u (h : hist A) :=
  exists w q o, confirmed F st u w q o /\ unpack_history w o = h.

Theorem extraction_exact F st u : complete st -> faithful F u -> legal_input A u ->
  forall h, extracted F st u h <-> O_P A u h.
Proof.
  intros C F' L h. split.
  - intros (w & q & o & X & <-). eapply cuts_sound; [exact L|].
    apply (confirmed_exact F st u C F' L), X.
  - intros (n & t & (_ & P) & T).
    destruct (cuts_complete u _ _ _ _ P T []) as (w & q & o & X & W).
    exists w, q, o. split; [apply (confirmed_exact F st u C F' L), X|exact W].
Qed.

Theorem original_references F st u w q o :
  faithful F u -> confirmed F st u w q o ->
  exists rs, B.extracted u route (edge F) (terminal st) closed (root u) rs (B.Done q o) /\
    w = map (label F) rs /\ NoDup rs /\ NoDup (map fst w) /\
    forall i a, nth_error w i = Some a <->
      exists r, nth_error rs i = Some r /\ B.indexed (label F) (lookup F) u r /\ label F r = a.
Proof.
  intros [S _] (rs & X & ->). exists rs. split; [exact X|]. split; [reflexivity|].
  eapply (B.occurrence_bijection u start tick stop (root u) route (edge F)
    (terminal st) closed (label F) (lookup F) (related u) (entry u) S).
  - intros n s r [<- _] [H _]. exact H.
  - discriminate.
  - exact X.
Qed.

(* A constructive representation for replay. A referenced occurrence is
   identified by its full cut, not merely its PC or payload. *)
Definition child n d v t :=
  Arrival t (d :: route n) (seen n ++ B.emit (d :: route n) v).
Definition reference n d (v : option E) :=
  option_map (fun e => (d :: route n,e)) v.
Definition replay_edge u n d r m :=
  exists v t, tick u (place n) d v t /\ r = reference n d v /\ m = child n d v t.
Definition replay_lookup (_ : U) (p : path) :=
  match p with inr e :: _ => Some (p,e) | _ => None end.
Definition replay := Forest (path * E)%type replay_edge (fun a => a) replay_lookup.

Lemma replay_matches u n s d v t : related u n s -> tick u s d v t ->
  B.matches u route (label replay) (lookup replay) (related u) n d v t
    (reference n d v) (child n d v t).
Proof.
  intros [<- P] S. split.
  - split; [reflexivity|]. cbn [child place route seen].
    eapply B.prefix_append; [exact P|].
    rewrite <- (app_nil_r (B.emit _ _)).
    eapply B.advance; [exact S|constructor].
  - split; [reflexivity|]. destruct S; split; try reflexivity; repeat constructor.
Qed.

Theorem replay_faithful u : faithful replay u.
Proof.
  constructor.
  - intros n s d r m R (v & t & S & -> & ->).
    rewrite (proj1 R) in S. exists v, t. split; [exact S|eapply replay_matches; eauto].
  - intros n s d v t R S. exists (reference n d v), (child n d v t).
    split; [|eapply replay_matches; eauto]. exists v, t.
    rewrite (proj1 R). auto.
Qed.
End NativeCuts.

(* U is the common legal domain. The adapters may target different ISAs,
   inputs, payloads and provenance types. *)
Record program (U : Type) := Program {
  arch : SailArch;
  input : U -> ArchInput arch;
  final : ExplorerState arch;
  tree : forest arch
}.
Arguments arch {U} _.
Arguments input {U} _ _.
Arguments final {U} _.
Arguments tree {U} _.

Section Programs.
Context {U : Type}.
Definition ready (P : program U) :=
  complete (arch P) (final P) /\
  forall u, legal_input (arch P) (input P u) /\ faithful (arch P) (tree P) (input P u).
Definition active (P : program U) u := extracted (arch P) (tree P) (final P) (input P u).
Definition native (P : program U) u := O_P (arch P) (input P u).

Lemma active_exact (P : program U) : ready P -> forall u h, active P u h <-> native P u h.
Proof.
  intros [C H] u. destruct (H u) as [L F]. exact (extraction_exact _ _ _ _ C F L).
Qed.

Theorem end_to_end_extraction_equivalence (L R : program U) :
  ready L -> ready R -> forall u,
  (forall h, active L u h <-> native L u h) /\
  (forall h, active R u h <-> native R u h).
Proof. intros CL CR u. split; now apply active_exact. Qed.

(* A list supplied to a decision procedure must enumerate exactly the
   projected, confirmed histories. No uniqueness or determinism is needed. *)
Definition enumerates {H T : Type} (P : H -> Prop) (read : H -> T) (xs : list T) :=
  forall x, In x xs <-> exists h, P h /\ read h = x.

Lemma native_list {T} (P : program U) u (read : hist (arch P) -> T) xs :
  ready P -> enumerates (active P u) read xs -> enumerates (native P u) read xs.
Proof.
  intros C E x. rewrite (E x). split; intros (h & H & <-); exists h; split;
    try reflexivity; now apply (active_exact P C).
Qed.

(* A decidable guard on the actual Stage 1 leaves suffices to construct
   the lists. The producer need not establish a second language equality. *)
Definition rows_from_leaves {T} (P : program U) u
    (enabled : ForestNode (arch P) -> bool) (read : hist (arch P) -> T) :=
  let A := arch P in let x := input P u in
  map (fun lf => read (mkHistory (node_events A lf x) (node_outcome A lf x)))
      (filter enabled (exp_leaves A (final P))).

Lemma rows_from_leaves_exact {T} (P : program U) u enabled (read : hist (arch P) -> T) :
  ready P ->
  (forall lf, In lf (exp_leaves (arch P) (final P)) ->
     enabled lf = true <-> node_guard (arch P) lf (input P u)) ->
  enumerates (active P u) read (rows_from_leaves P u enabled read).
Proof.
  intros C G x. unfold rows_from_leaves. rewrite in_map_iff. split.
  - intros (lf & E & I0). apply filter_In in I0 as [I0 A].
    eexists. split; [|exact E].
    apply (active_exact P C), (leaves_exact _ _ (proj1 C)).
    split; [exact (proj1 (proj2 C u))|]. exists lf. split; [exact I0|].
    split; [now apply G|reflexivity].
  - intros (h & H & <-). apply (active_exact P C) in H.
    apply (leaves_exact _ _ (proj1 C)) in H as [_ (lf & I0 & A & <-)].
    exists lf. split; [reflexivity|]. apply filter_In. split; [exact I0|now apply G].
Qed.
End Programs.

Definition covers {X Y} (l : X -> Prop) (r : Y -> Prop) (j : X -> Y -> Prop) :=
  forall x, l x -> exists y, r y /\ j x y.
Definition separates_all {X Y} (l : X -> Prop) (r : Y -> Prop) (d : X -> Y -> Prop) :=
  exists x, l x /\ forall y, r y -> d x y.

(* The last barrier exposes final bytes even when the instruction emits
   nothing. The complete outcome is compared separately, without hashing. *)
Definition strict_trace := (Outcome * list Effects.event)%type.
Definition strict_view A (read : event_of A -> Effects.event) (h : hist A) : strict_trace :=
  (hist_outcome h, map read (hist_events h) ++ [Effects.Barrier 0]).
Definition strict_agree m (x y : strict_trace) :=
  fst x = fst y /\ forall i, Effects.observe (snd x) m i = Effects.observe (snd y) m i.

Fixpoint limit (xs : list Effects.event) :=
  match xs with
  | [] => 0
  | Effects.Store a vs :: t => Nat.max (a + length vs) (limit t)
  | _ :: t => limit t
  end.

(* One address beyond all writes is enough to compare the barrier labels
   on the entire untouched complement, even for a non-constant memory. *)
Lemma untouched xs m i j : limit xs <= i -> limit xs <= j ->
  Effects.observe xs m i =
    map (fun b => (fst b, m i)) (Effects.observe xs m j).
Proof.
  revert m. induction xs as [|[|a bs|k] xs IH]; intros m I J; cbn in *; auto.
  - rewrite (IH (Effects.write m a bs)) by lia.
    now rewrite MapEffects.outside_write by lia.
  - f_equal. apply IH; assumption.
Qed.

Definition outcome_dec (x y : Outcome) : {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.

Definition folded m h i := Effects.projected (Effects.erase h) m (fun _ => None) i.
Definition trace_same m (x y : strict_trace) :=
  if outcome_dec (fst x) (fst y) then
    forallb (fun i => MapEffects.trace_eq (folded m (snd x) i) (folded m (snd y) i))
      (seq 0 (S (Nat.max (limit (snd x)) (limit (snd y)))))
  else false.

Lemma trace_same_spec m x y : trace_same m x y = true <-> strict_agree m x y.
Proof.
  unfold trace_same, strict_agree, folded, MapEffects.trace_eq.
  destruct (outcome_dec (fst x) (fst y)) as [O|O]; [|intuition discriminate].
  set (b := Nat.max _ _). rewrite forallb_forall. split.
  - intro C. split; [exact O|].
    assert (F : forall i, i <= b -> Effects.observe (snd x) m i = Effects.observe (snd y) m i).
    { intros i I. specialize (C i (proj2 (in_seq (S b) 0 i) ltac:(lia))).
      rewrite !Effects.projection in C. destruct (list_eq_dec _ _ _); congruence. }
    intro i. destruct (le_dec i b); [now apply F|].
    rewrite (untouched (snd x) m i b), (untouched (snd y) m i b)
      by (unfold b in *; lia).
    now rewrite F by lia.
  - intros [_ H] i _. rewrite !Effects.projection, H.
    destruct (list_eq_dec _ _ _); congruence.
Qed.

(* A replayable refutation identifies either distinct outcomes or a
   concrete address within the finite test, for every opposing history. *)
Definition strict_mismatch m (x y : strict_trace) :=
  fst x <> fst y \/
  exists i, i <= Nat.max (limit (snd x)) (limit (snd y)) /\
    Effects.observe (snd x) m i <> Effects.observe (snd y) m i.

Lemma failed_address (f : nat -> bool) is :
  forallb f is = false -> exists i, In i is /\ f i = false.
Proof.
  induction is as [|i is IH]; cbn; [discriminate|].
  destruct (f i) eqn:E; cbn.
  - intro H. destruct (IH H) as (j & I0 & F). exists j. auto.
  - intro. exists i. auto.
Qed.

Lemma trace_difference_spec m x y : trace_same m x y = false <-> strict_mismatch m x y.
Proof.
  split.
  - unfold trace_same. destruct (outcome_dec _ _) as [E|E]; [|now left].
    intro F. apply failed_address in F as (i & I0 & D). apply in_seq in I0.
    right. exists i. split; [lia|]. unfold MapEffects.trace_eq, folded in D.
    rewrite !Effects.projection in D. destruct (list_eq_dec _ _ _); congruence.
  - intro D. apply not_true_is_false. rewrite trace_same_spec.
    intros [E H]. destruct D as [N|(i & _ & N)]; [exact (N E)|exact (N (H i))].
Qed.

Section Strict.
Context {X Y : Type}.
Variable l : X -> Prop.
Variable r : Y -> Prop.
Variable f : X -> strict_trace.
Variable g : Y -> strict_trace.
Variable xs ys : list strict_trace.
Variable m : Effects.memory.
Hypothesis EL : enumerates l f xs.
Hypothesis ER : enumerates r g ys.

Lemma strict_cover :
  Effects.covered strict_trace (trace_same m) xs ys <->
  covers l r (fun h k => strict_agree m (f h) (g k)).
Proof.
  split.
  - intros C h H. destruct (C (f h) (proj2 (EL _) (ex_intro _ h (conj H eq_refl))))
      as (y & Y' & S).
    apply ER in Y' as (k & K & <-). exists k. split; [exact K|now apply trace_same_spec].
  - intros C x X'. apply EL in X' as (h & H & <-).
    destruct (C h H) as (k & K & S). exists (g k).
    split; [apply ER; now exists k|now apply trace_same_spec].
Qed.

Lemma strict_witness :
  Effects.witness strict_trace (trace_same m) xs ys <->
  separates_all l r (fun h k => strict_mismatch m (f h) (g k)).
Proof.
  split.
  - intros (x & X' & W). apply EL in X' as (h & H & <-).
    exists h. split; [exact H|]. intros k K. apply trace_difference_spec.
    apply W, ER. now exists k.
  - intros (h & H & W). exists (f h). split; [apply EL; now exists h|].
    intros y Y'. apply ER in Y' as (k & K & <-).
    apply trace_difference_spec. now apply W.
Qed.
End Strict.

Section StrictEffects.
Context {U : Type} (L R : program U).
Variable mem : U -> Effects.memory.
Variable left : U -> event_of (arch L) -> Effects.event.
Variable right : U -> event_of (arch R) -> Effects.event.
Variable xs ys : U -> list strict_trace.
Let f u := strict_view (arch L) (left u).
Let g u := strict_view (arch R) (right u).
Definition strict_difference u := Effects.different strict_trace (trace_same (mem u)) (xs u) (ys u).
Definition strict_equivalence u :=
  covers (native L u) (native R u) (fun h k => strict_agree (mem u) (f u h) (g u k)) /\
  covers (native R u) (native L u) (fun k h => strict_agree (mem u) (g u k) (f u h)).
Definition strict_counterexample u :=
  separates_all (native L u) (native R u) (fun h k => strict_mismatch (mem u) (f u h) (g u k)) \/
  separates_all (native R u) (native L u) (fun k h => strict_mismatch (mem u) (g u k) (f u h)).

Theorem end_to_end_strict_effects_sound :
  ready L -> ready R ->
  (forall u, enumerates (active L u) (f u) (xs u)) ->
  (forall u, enumerates (active R u) (g u) (ys u)) ->
  forall u, (strict_difference u = false <-> strict_equivalence u) /\
            (strict_difference u = true <-> strict_counterexample u).
Proof.
  intros CL CR EL ER u.
  pose proof (native_list L u _ _ CL (EL u)) as X.
  pose proof (native_list R u _ _ CR (ER u)) as Y.
  unfold strict_difference, strict_equivalence, strict_counterexample. split.
  - rewrite <- negb_true_iff, Effects.equivalent_iff.
    now rewrite (strict_cover _ _ _ _ _ _ _ X Y), (strict_cover _ _ _ _ _ _ _ Y X).
  - rewrite Effects.different_iff.
    now rewrite (strict_witness _ _ _ _ _ _ _ X Y), (strict_witness _ _ _ _ _ _ _ Y X).
Qed.
End StrictEffects.

Module M := MapEffects.
Section IsolatedMap.
Context {U : Type} (u : U).
Variable width slots : nat.
Variable resolve : nat -> nat -> option nat.
Variable mem : Effects.memory.
Variable grant : M.grant.
Variable encode : Outcome -> nat.
Hypothesis encode_injective : forall a b, encode a = encode b -> a = b.
Hypothesis isolation : M.permitted grant = true.
Hypothesis nonempty : 0 < slots * width.
Local Abbreviation H := (M.history width slots resolve mem grant).
Let view := M.view width slots resolve mem grant.

Definition map_view A (read : event_of A -> list M.operation) (h : hist A) :=
  flat_map read (hist_events h) ++ [M.Finish (encode (hist_outcome h))].

Lemma last_finish ops o :
  hd_error (rev (M.labels (ops ++ [M.Finish (encode o)]))) = Some (encode o).
Proof.
  induction ops as [|op ops IH]; [reflexivity|].
  destruct op; cbn; try assumption;
    destruct (rev (M.labels _)); inversion IH; reflexivity.
Qed.

Definition map_pair (A B : SailArch)
    (f : event_of A -> list M.operation) (g : event_of B -> list M.operation)
    (h : hist A) (k : hist B) :=
  let x := map_view A f h in let y := map_view B g k in
  hist_outcome h = hist_outcome k /\
  M.valid width slots resolve M.Revoked mem x = true /\
  M.valid width slots resolve M.Revoked mem y = true /\
  M.labels x = M.labels y /\
  forall i, i < slots * width -> M.run width x mem i = M.run width y mem i.

Lemma map_cover (P Q : program U) f g (xs ys : list H) :
  enumerates (native P u) (map_view (arch P) f) (map view xs) ->
  enumerates (native Q u) (map_view (arch Q) g) (map view ys) ->
  M.inclusion width slots resolve mem grant xs ys ->
  covers (native P u) (native Q u) (map_pair (arch P) (arch Q) f g).
Proof.
  intros X Y C h Hh.
  assert (I : In (map_view (arch P) f h) (map view xs)) by (apply X; now exists h).
  apply in_map_iff in I as (x & Ex & Ix).
  destruct (C x Ix) as (y & Iy & A).
  destruct (proj1 (Y (view y)) (in_map view ys y Iy)) as (k & K & Ey).
  exists k. split; [exact K|].
  assert (V : forall z : H, M.valid width slots resolve M.Revoked mem (view z) = true).
  { intros [z Z]. change (M.valid width slots resolve M.Revoked mem z = true).
    unfold M.licensed in Z. rewrite isolation in Z. exact Z. }
  assert (L : M.labels (view x) = M.labels (view y)).
  { rewrite <- (M.visible_labels width _ mem 0), <- (M.visible_labels width (view y) mem 0).
    exact (f_equal (map fst) (A 0 nonempty)). }
  unfold map_pair. rewrite <- Ex, Ey.
  split; [|exact (conj (V x) (conj (V y) (conj L A)))].
  rewrite Ex, <- Ey in L. apply encode_injective.
  apply (f_equal (@rev nat)) in L. apply (f_equal (@hd_error nat)) in L.
  unfold map_view in L. rewrite !last_finish in L. now injection L.
Qed.

Theorem end_to_end_isolated_map_sound (L R : program U) f g (xs ys : list H) :
  ready L -> ready R ->
  enumerates (active L u) (map_view (arch L) f) (map view xs) ->
  enumerates (active R u) (map_view (arch R) g) (map view ys) ->
  negb (Effects.different H (M.same width slots resolve mem grant) xs ys) = true ->
  covers (native L u) (native R u) (map_pair (arch L) (arch R) f g) /\
  covers (native R u) (native L u) (map_pair (arch R) (arch L) g f).
Proof.
  intros CL CR EL ER D. apply M.equivalent_iff in D as [LR RL].
  pose proof (native_list L u _ _ CL EL) as X.
  pose proof (native_list R u _ _ CR ER) as Y.
  split; eapply map_cover; eassumption.
Qed.
End IsolatedMap.

(* The original whole-event checker has a different certificate type
   from V6. Lift its bilateral check without assuming that the two
   certificate languages coincide. *)
Section WholeEventCoverage.
Context {U : Type} (L R : program U) (u : U).
Local Abbreviation Events := (list Refinement.event).
Variable f : hist (arch L) -> Events.
Variable g : hist (arch R) -> Events.
Variable plans : Events -> Events -> list (list Refinement.block).
Variable env : Refinement.assumptions.
Variable apart : Refinement.event -> Refinement.event -> bool.

Definition whole_pair h k :=
  Coverage.certificate (fun w => w) plans env apart (f h) (g k) /\
  forall write addr byte, Shared.count_bytes write addr byte (f h) =
                          Shared.count_bytes write addr byte (g k).

Lemma whole_counts h k : Coverage.certificate (fun w => w) plans env apart (f h) (g k) ->
  whole_pair h k.
Proof.
  intro C0. split; [exact C0|]. destruct C0 as (p & ml & mr & _ & _ & X & Y & _).
  intros. eapply Shared.packet_count_necessary; eassumption.
Qed.

Theorem end_to_end_coverage_sound xs ys :
  ready L -> ready R ->
  enumerates (active L u) f xs -> enumerates (active R u) g ys ->
  (forall a b, apart a b = apart b a) -> (forall a, apart a a = false) ->
  Coverage.covered (fun _ => true) (fun w => w) plans env apart xs ys = true ->
  covers (native L u) (native R u) whole_pair /\
  covers (native R u) (native L u) (fun k h => whole_pair h k).
Proof.
  intros CL CR EL ER sym self C0.
  pose proof (native_list L u _ _ CL EL) as X.
  pose proof (native_list R u _ _ CR ER) as Y.
  destruct (Coverage.both_directions _ _ _ _ _ sym self xs ys C0) as [LR RL]. split.
  - intros h H. destruct (LR (f h) (proj2 (X _) (ex_intro _ h (conj H eq_refl))) eq_refl)
      as (y & I & _ & A).
    apply Y in I as (k & K & <-). exists k. split; [exact K|now apply whole_counts].
  - intros k K. destruct (RL (g k) (proj2 (Y _) (ex_intro _ k (conj K eq_refl))) eq_refl)
      as (x & I & _ & A).
    apply X in I as (h & H & <-). exists h. split; [exact H|now apply whole_counts].
Qed.
End WholeEventCoverage.

Module V := JointV6.

(* Preserve multiplicity, including repetitions of an identical event.
   The producer supplies the original case number at each position.
   Even/odd tags keep the two directories disjoint. *)
Fixpoint cases {E} (side : bool) (read : nat -> E -> V.occurrence) i (es : list E) :=
  match es with
  | [] => []
  | e :: t =>
      let '(id, v) := read i e in
      (if side then 2 * id else S (2 * id), v) :: cases side read (S i) t
  end.

Definition once plan side raw :=
  Permutation raw (V.scheduled side plan) /\
  NoDup (map fst raw) /\ NoDup (map fst (V.scheduled side plan)).

Lemma replay_once p plan side moves raw :
  V.replay_side p plan side moves raw -> once plan side raw.
Proof.
  intro R. destruct (V.original_once _ _ _ _ _ R) as [P N].
  exact (conj P (conj (proj1 (proj1 R)) N)).
Qed.

Definition common_plan p x y :=
  exists z, V.proves p x y z /\
    JointV6Supply.necessary x y /\
    once (V.groups z) true x /\ once (V.groups z) false y /\
    forall c, exists l r, Permutation (V.log c x) l /\ Permutation (V.log c y) r /\
      Forall2 (V.paired_visit (V.alignment c (V.groups z))) l r.

Section JointTerminals.
Context {U Id Edge : Type} (L R : program U).
Variables ls rs : list Id.
Variables liveL liveR : U -> Id -> bool.
Variable lh : U -> Id -> hist (arch L).
Variable rh : U -> Id -> hist (arch R).
Variable readL : U -> Id -> nat -> event_of (arch L) -> V.occurrence.
Variable readR : U -> Id -> nat -> event_of (arch R) -> V.occurrence.
Variable policy : U -> V.policy.

(* Each input activates exactly its extracted terminal histories. There
   is no peer, compatibility, plan or equivalence premise in this index. *)
Definition directory (P : program U) ids live (at_id : U -> Id -> hist (arch P)) :=
  forall u h, active P u h <-> exists i, In i ids /\ live u i = true /\ at_id u i = h.

Definition rows := map (pair true) ls ++ map (pair false) rs.
Local Abbreviation Row := (bool * Id)%type.
Definition peers (s : Row) := if fst s then rs else ls.
Definition live u (s : Row) := if fst s then liveL u (snd s) else liveR u (snd s).
Definition li (s : Row) t := if fst s then snd s else t.
Definition ri (s : Row) t := if fst s then t else snd s.
Definition enabled u (s : Row) t :=
  (if fst s then liveR u t else liveL u t) &&
  (if outcome_dec (hist_outcome (lh u (li s t))) (hist_outcome (rh u (ri s t)))
   then true else false).
Definition rawL u s t :=
  cases true (readL u (li s t)) 0 (hist_events (lh u (li s t))).
Definition rawR u s t :=
  cases false (readR u (ri s t)) 0 (hist_events (rh u (ri s t))).

Variable base : (Edge -> bool) -> bool.
Variable edges : list Edge.
Variable crossings : list (Edge * Edge).
Variable valid : U -> Row -> Id -> Edge -> bool.
Variable safe : U -> Row -> Id -> Edge -> Edge -> bool.
Variable known : forall u s t, option {z | V.plan_for policy rawL rawR u s t z}.

Definition selections :=
  V.selections base rows peers live enabled edges crossings valid safe policy rawL rawR known.

(* Same selection m for both directions and all u. The peer is bound
   outside both the tree tests and every byte-source and supply claim. *)
Definition shared_pair m u h k :=
  hist_outcome h = hist_outcome k /\
  exists s, In s rows /\ live u s = true /\
    Shared.witness peers enabled edges crossings valid safe
      (fun a i j => lh a (li i j) = h /\ rh a (ri i j) = k /\
         common_plan (policy a) (rawL a i j) (rawR a i j)) m u s.

Lemma selected_pair m u s t z :
  In s rows -> live u s = true -> In t (peers s) ->
  Joint.compatible enabled edges crossings valid safe m u s t ->
  V.plan_for policy rawL rawR u s t z ->
  (forall c, exists l r,
    Permutation (V.log c (rawL u s t)) l /\ Permutation (V.log c (rawR u s t)) r /\
    Forall2 (V.paired_visit (V.alignment c (V.groups z))) l r) ->
  shared_pair m u (lh u (li s t)) (rh u (ri s t)).
Proof.
  intros S A T C Z W. split.
  - pose proof (proj1 C) as E. unfold enabled in E. apply andb_true_iff in E as [_ E].
    destruct (outcome_dec _ _); congruence.
  - exists s. split; [exact S|]. split; [exact A|].
    exists t. split; [exact T|]. split; [exact C|].
    split; [reflexivity|]. split; [reflexivity|]. exists z. split; [exact Z|].
    split; [exact (JointV6Supply.every_plan _ _ _ _ Z)|].
    destruct Z as [_ [X Y]]. split; [eapply replay_once; exact X|].
    split; [eapply replay_once; exact Y|exact W].
Qed.

Theorem end_to_end_joint_v6_sound checks :
  ready L -> ready R -> directory L ls liveL lh -> directory R rs liveR rh ->
  (forall m, selections checks m = true ->
    ~ Joint.failed rows peers live (V.certified enabled policy rawL rawR known)
        edges crossings valid safe m) ->
  forall m, selections checks m = true ->
    base m = true /\ forall u,
      covers (native L u) (native R u) (shared_pair m u) /\
      covers (native R u) (native L u) (fun k h => shared_pair m u h k).
Proof.
  intros CL CR DL DR residual m check.
  destruct (V.shared_terminal base rows peers live enabled edges crossings valid safe
    policy rawL rawR known checks residual m check) as [B0 all].
  split; [exact B0|]. intro u.
  destruct (end_to_end_extraction_equivalence L R CL CR u) as [X Y]. split.
  - intros h H. apply X in H. apply DL in H as (i & I & A & <-).
    assert (S : In (true,i) rows) by (apply in_or_app; left; now apply in_map).
    destruct (all u (true,i) S A) as (t & z & T & C & Z & W).
    exists (rh u t). split.
    + apply Y, DR. exists t. split; [exact T|]. split; [|reflexivity].
      exact (proj1 (proj1 (andb_true_iff _ _) (proj1 C))).
    + exact (selected_pair m u (true,i) t z S A T C Z W).
  - intros k K. apply Y in K. apply DR in K as (i & I & A & <-).
    assert (S : In (false,i) rows) by (apply in_or_app; right; now apply in_map).
    destruct (all u (false,i) S A) as (t & z & T & C & Z & W).
    exists (lh u t). split.
    + apply X, DL. exists t. split; [exact T|]. split; [|reflexivity].
      exact (proj1 (proj1 (andb_true_iff _ _) (proj1 C))).
    + exact (selected_pair m u (false,i) t z S A T C Z W).
Qed.
End JointTerminals.

Module C := PrivateChunks.
Module S := SuffixInvariance.

(* This branch deliberately does not assume [complete]. Work may have
   stopped at a guarded pending frontier. Only a local word is retained,
   and only if a terminal continuation actually exists. *)
Section PrivateSuffix.
Context {U Event Site Byte : Type}.
Variable site : Event -> Site.
Variable selected : Site -> bool.
Variables accesses writes : Event -> list Byte.
Variable eqb : Byte -> Byte -> bool.
Hypothesis eqb_spec : forall a b, eqb a b = true <-> a = b.
Variable ordered : list Event -> list Event -> bool.

Definition local_word w := S.view site selected accesses writes eqb w w.
Definition retain := S.check site selected accesses writes eqb (fun w => w).
Definition bounded := S.bounds site writes ordered.

(* Recompute the footprint on the full word. The selected visits, and
   hence that footprint, must themselves be invariant. *)
Lemma retain_exact p s tail : bounded p s tail ->
  match retain p s with
  | Some w => ordered p tail = true /\ local_word (p ++ tail) = w
  | None => S.safe site selected accesses eqb p s = false
  end.
Proof.
  intro H. unfold retain, S.check. destruct (S.safe _ _ _ _ _ _) eqn:E; [|reflexivity].
  destruct (S.view_unchanged site selected accesses writes eqb eqb_spec ordered
    p s tail E H) as [O W]. split; [exact O|]. rewrite <- W.
  pose proof (S.visits_unchanged site selected accesses writes eqb eqb_spec ordered
    p s tail E H) as T.
  unfold local_word, S.view, S.relevant, S.touches, S.footprint. now rewrite T.
Qed.

Theorem changed_suffix_blocks p s tail :
  bounded p s tail ->
  (ordered p tail = false \/ local_word (p ++ tail) <> local_word p) ->
  retain p s = None.
Proof.
  intros H D. pose proof (retain_exact _ _ _ H) as E.
  unfold retain, S.check in *. destruct (S.safe _ _ _ _ _ _); [|reflexivity].
  destruct E as [O W]. destruct D as [N|N]; [congruence|now destruct (N W)].
Qed.

Section Frontier.
Variable A : SailArch.
Variable st : ExplorerState A.
Variable read : event_of A -> Event.
Variable summary : ArchInput A -> PendingFrontier A -> @S.summary Site Byte.

Definition open_at u pf := In pf (exp_pending A st) /\ pend_guard A pf u.
Definition continuation u pf h :=
  is_terminal (hist_outcome h) = true /\
  exists n t, ExecPrefix A n (pend_state A pf u) h t.
Definition prefix_word u pf := map read (pend_events A pf u).
Definition projected_word (h : hist A) := local_word (map read (hist_events h)).

Definition retained u w :=
  (exists h, B_P A st u h /\ projected_word h = w) \/
  (exists pf, open_at u pf /\ (exists h, continuation u pf h) /\
     retain (prefix_word u pf) (summary u pf) = Some w).

Definition reviewed u :=
  forall pf h, open_at u pf -> continuation u pf h ->
    bounded (prefix_word u pf) (summary u pf) (map read (hist_events h)) /\
    retain (prefix_word u pf) (summary u pf) <> None.

Lemma frontier_exact u :
  ran A st -> exp_work A st = [] -> legal_input A u -> reviewed u ->
  forall w, retained u w <-> exists h, O_P A u h /\ projected_word h = w.
Proof.
  intros (K & V0 & D & ro & R) W L review w. split.
  - intros [(h & H & E)|(pf & F & (h & H) & E)].
    + exists h. split; [eapply stage1_soundness; eassumption|exact E].
    + destruct (review pf h F H) as [B0 _].
      pose proof (retain_exact _ _ _ B0) as I. rewrite E in I.
      destruct H as [T (n & t & X)]. destruct F as [P G].
      destruct (forward_invariants _ _ _ _ _ _ R) as [(_ & _ & pend & _) _].
      exists (append_events (pend_events A pf u) h). split.
      * exists (pend_depth A pf + n), t. split; [split; [exact L|]|exact T].
        eapply exec_normal_then_prefix; [exact (pend pf P u L G)|exact X].
      * unfold projected_word. cbn. rewrite map_app. exact (proj2 I).
  - intros (h & (n & t & N & T) & <-).
    destruct (forward_frontier_coverage _ _ _ _ _ _ R W u n h t N)
      as [[Run _]|[(lf & I & G & E & _)|(pf & rem & tail & P & G & _ & X & ->)]].
    + rewrite Run in T. discriminate.
    + left. exists h. split; [split; [exact L|now exists lf]|reflexivity].
    + right. assert (F : open_at u pf) by now split.
      assert (H : continuation u pf tail) by (split; [exact T|now exists rem, t]).
      exists pf. split; [exact F|]. split; [now exists tail|].
      destruct (review pf tail F H) as [B0 safe].
      pose proof (retain_exact _ _ _ B0) as I.
      destruct (retain _ _) eqn:E; [|contradiction].
      unfold projected_word. cbn. rewrite map_app. f_equal. symmetry. exact (proj2 I).
Qed.
End Frontier.

(* The directory equality test can include the complete guards, fields
   and original references. Its realization relation here enumerates only
   [retained], never the native conclusion. Each side has its own masks. *)
Local Abbreviation Domain := (U * list nat)%type.
Record private_index (P : program Domain) := Index {
  widths : list nat;
  low : nat;
  reps : U -> list nat;
  decode : event_of (arch P) -> Event;
  summaries : ArchInput (arch P) -> PendingFrontier (arch P) -> @S.summary Site Byte;
  directory_type : Type;
  observe : U -> list nat -> directory_type;
  equal : directory_type -> directory_type -> bool;
  denotes : directory_type -> list Event -> Prop
}.
Arguments widths {P} _.
Arguments low {P} _.
Arguments reps {P} _ _.
Arguments decode {P} _ _.
Arguments summaries {P} _ _ _.
Arguments observe {P} _ _ _.
Arguments equal {P} _ _ _.
Arguments denotes {P} _ _ _.

Definition checked_index {P} (d : private_index P) :=
  ran (arch P) (final P) /\ exp_work (arch P) (final P) = [] /\
  (forall a b, equal d a b = true <-> a = b) /\ low d <= Choices.bits (widths d) /\
  (forall u k, k < C.count (widths d) (low d) ->
     ~ C.residual (observe d) (equal d) (widths d) u (C.chunk (2 ^ low d) k) (reps d u)) /\
  forall u v, Choices.valuation (widths d) v ->
    let x := input P (u,v) in
    legal_input (arch P) x /\
    reviewed (arch P) (final P) (decode d) (summaries d) x /\
    forall w, denotes d (observe d u v) w <->
      retained (arch P) (final P) (decode d) (summaries d) x w.

Definition all_private {P} (d : private_index P) u w :=
  exists v h, Choices.valuation (widths d) v /\ native P (u,v) h /\
    projected_word (arch P) (decode d) h = w.
Definition compressed {P} (d : private_index P) u :=
  C.compressed (observe d) (denotes d) (widths d) u (reps d u).

Lemma private_exact {P} (d : private_index P) : checked_index d ->
  forall u w, all_private d u w <-> compressed d u w.
Proof.
  intros (R & W & eq & bits & chunks & index) u w.
  pose proof (proj1 (C.chunks_exact _ _ eq _ u _ _ bits) (chunks u)) as classes.
  unfold compressed. rewrite <- (C.histories_exact _ _ _ _ _ classes).
  split.
  - intros (v & h & V0 & H & E). exists v. split; [exact V0|].
    destruct (index u v V0) as (L & S0 & I).
    apply I, (frontier_exact _ _ _ _ _ R W L S0). now exists h.
  - intros (v & V0 & H). destruct (index u v V0) as (L & S0 & I).
    apply I in H. apply (frontier_exact _ _ _ _ _ R W L S0) in H as (h & X & E).
    exists v, h. auto.
Qed.

Theorem end_to_end_private_chunks_and_suffix_sound {Selection L R}
    (l : private_index L) (r : private_index R)
    (judge : Selection -> U -> list Event -> list Event -> Prop) m :
  checked_index l -> checked_index r ->
  ((forall u, C.paired judge m u (compressed l u) (compressed r u)) <->
   (forall u, C.paired judge m u (all_private l u) (all_private r u))).
Proof.
  intros X Y. symmetry. apply C.paired_exact; now apply private_exact.
Qed.
End PrivateSuffix.

(* Closed programs. A lookup is followed by a silent, solver-split branch.
   Relocation changes both finish PCs. Mutation additionally changes the
   false arm's action, leaving the true arm unchanged. *)
Inductive image := Original | Relocated | Mutated.
Definition target (p : image) (b : bool) : N :=
  match p with
  | Original => if b then 2%N else 3%N
  | _ => if b then 4%N else 5%N
  end.
Definition action (p : image) (b : bool) : N :=
  if b then 2%N else match p with Mutated => 3%N | _ => 1%N end.
Definition code p (pc : N) :=
  if N.eqb pc 0 then OpHashLookup 42%N 1024%N (fun _ => false) 1%N
  else if N.eqb pc 1 then OpBranch (target p true) (target p false)
  else OpFinish (action p (N.eqb pc (target p true))).

Definition legal (_ : Env bool) := True.
Definition machine p := route_b_arch (Env bool) legal demo_init (code p).
Definition fast s := if N.eqb (rb_pc s) 0 then demo_fast_guard_dec s else true.
Lemma fast_ok p s : fast s = true -> rb_fast_guard (code p) s.
Proof.
  unfold fast, rb_fast_guard, code. destruct (N.eqb (rb_pc s) 0) eqn:E.
  - intro D. pose proof (demo_fast_guard_dec_sound s D) as H.
    unfold rb_fast_guard, demo_prog in H. now rewrite E in H.
  - destruct (N.eqb (rb_pc s) 1); auto.
Qed.

Definition dispatch p (_ : N) :=
  route_b_dispatcher (Env bool) legal demo_init (code p) demo_lets fast (fast_ok p)
    demo_lets_dec demo_lets_dec_sound
    (fun _ => true) (fun _ => true) (fun _ => false) (fun _ => true).
Definition oracle p :=
  mkRuntimeOracle (machine p) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ _ => False).

Definition lookup_event := mkOccurrence (mkSite 0%N 0 1) 0%N 0%N.
Definition finish_event p b := mkOccurrence (mkSite (target p b) 0 3) (action p b) 0%N.
Definition answer p b := mkHistory [lookup_event; finish_event p b] (OutFinish (action p b)).
Definition after_lookup p :=
  mkWorkItem (machine p) 1 (Some 0) legal 1 (fun _ => [lookup_event]) demo_s1.
Definition cp := mkCheckpoint bool (fun _ => true) true 1.
Definition test (u : Env bool) := u 0.
Definition arm p (b : bool) :=
  mk_branch_child_tagged bool (code p) legal demo_init (after_lookup p)
    (if b then 2 else 3) b ((if b then child_true else child_false) bool cp test true)
    (target p true) (target p false).
Definition leaf p (b : bool) :=
  mkForestNode (machine p) (if b then 4 else 5) (Some (if b then 2 else 3))
    (wi_guard (machine p) (arm p b)) 3
    (fun _ => [lookup_event; finish_event p b]) (fun _ => OutFinish (action p b))
    (wi_state (machine p) (arm p b)).
Definition arrivals p :=
  map (work_to_node (machine p))
    [root_work (machine p); after_lookup p; arm p true; arm p false].
Definition result_state p :=
  mkExplorer (machine p) [] [leaf p true; leaf p false] []
    (arrivals p ++ [leaf p true; leaf p false]).
Definition run_image p :=
  RouteBRun bool (code p) legal demo_init (dispatch p) (oracle p)
    (init_explorer (machine p), 1) (result_state p, 6).

Lemma run_from_entry p : run_image p.
Proof.
  unfold run_image.
  set (first := [work_to_node (machine p) (root_work (machine p))]).
  set (next := first ++ [work_to_node (machine p) (after_lookup p)]).
  eapply RBRunStep.
  - eapply (RBStepSingleNormal bool (code p) legal demo_init (dispatch p) (oracle p)
      [] (root_work (machine p)) [] [] [] first 1 (fun _ => [lookup_event]) demo_s1).
    + intros. reflexivity.
    + intros. exists (mkDispatchMeta true true false). left. reflexivity.
  - eapply RBRunStep.
    + eapply (RBStepBranch bool (code p) legal demo_init (dispatch p) (oracle p)
        [] (after_lookup p) [] [] [] next 2 demo_sat_oracle cp (target p true) (target p false)).
      * intros. split; intro; [reflexivity|exact I].
      * split; [intro; exists (fun _ => true); reflexivity|intros x y _; reflexivity].
      * intros x y H. exact (H 0 ltac:(cbn; lia)).
      * intros. reflexivity.
      * intros. discriminate.
      * intros q u H. contradiction.
    + eapply RBRunStep.
      * eapply (RBStepSingleFinish bool (code p) legal demo_init (dispatch p) (oracle p)
          [] (arm p true) [arm p false] [] [] (arrivals p) 4
          (fun _ => [finish_event p true]) (fun _ => action p true)
          (wi_state (machine p) (arm p true))).
        intros. exists (mkDispatchMeta true true false). left. destruct p; reflexivity.
      * eapply RBRunStep.
        -- eapply (RBStepSingleFinish bool (code p) legal demo_init (dispatch p) (oracle p)
             [] (arm p false) [] [leaf p true] [] (arrivals p ++ [leaf p true]) 5
             (fun _ => [finish_event p false]) (fun _ => action p false)
             (wi_state (machine p) (arm p false))).
           intros. exists (mkDispatchMeta true true false). left. destruct p; reflexivity.
        -- apply RBRunRefl.
Qed.

Definition example_program p :=
  Program (Env bool) (machine p) (fun u => u) (result_state p) (replay (machine p)).

Lemma image_ready p : ready (example_program p).
Proof.
  split.
  - split; [|split; reflexivity]. exists unit, RouteBState, (dispatch p), (oracle p).
    exact (route_b_run_to_forward_run _ _ _ _ _ _ _ _ _ _ (run_from_entry p)).
  - intro u. split; [exact I|apply replay_faithful].
Qed.

Lemma native_answer p u h :
  native (example_program p) u h <-> answer p (test u) = h.
Proof.
  unfold native.
  rewrite <- (leaves_exact _ _ (proj1 (image_ready p)) u h).
  split.
  - intros [_ (lf & I0 & G & E)].
    change (In lf [leaf p true; leaf p false]) in I0.
    destruct I0 as [<-|[<-|[]]].
    + change (test u = true) in G. rewrite G. exact E.
    + change (negb (test u) = true) in G. apply negb_true_iff in G. rewrite G. exact E.
  - intros <-. split; [exact I|]. exists (leaf p (test u)).
    destruct (test u) eqn:T.
    + split; [now left|]. split; [exact T|reflexivity].
    + split; [now right; left|]. split; [|reflexivity].
      change (negb (test u) = true). now rewrite T.
Qed.

(* The common observation contract distinguishes lookup and finish, and
   retains the whole payload. Static PCs are retained for replay. *)
Definition barrier (_ : Env bool) (e : Occurrence N N) :=
  let n := 2 * N.to_nat (occ_payload e) in
  Effects.Barrier (if N.eqb (site_kind (occ_site e)) 1 then n else S n).
Definition initial_bytes (_ : Env bool) : Effects.memory := fun _ => 0.
Definition leaf_enabled p u (lf : ForestNode (machine p)) :=
  if node_id (machine p) lf =? 4 then test u else negb (test u).
Definition traces p u :=
  rows_from_leaves (example_program p) u (leaf_enabled p u) (strict_view (machine p) (barrier u)).

Lemma traces_exact p u :
  enumerates (active (example_program p) u)
    (strict_view (machine p) (barrier u)) (traces p u).
Proof.
  apply rows_from_leaves_exact; [apply image_ready|].
  intros lf I0. change (In lf [leaf p true; leaf p false]) in I0.
  destruct I0 as [<-|[<-|[]]]; reflexivity.
Qed.

Lemma traces_single p u :
  traces p u = [strict_view (machine p) (barrier u) (answer p (test u))].
Proof.
  unfold traces, rows_from_leaves.
  cbn [example_program arch final result_state exp_leaves filter leaf_enabled node_id leaf Nat.eqb].
  destruct (test u); reflexivity.
Qed.

(* These are the actual two observation cuts at depths 2 and 5. Paths are
   newest first, so the silent branch contributes one of the two choices
   between the lookup emission and the finish emission. *)
Definition lookup_path p : path (machine p) := [inr lookup_event; inl tt].
Definition finish_path p b : path (machine p) :=
  inr (finish_event p b) :: inl tt :: inl tt :: lookup_path p.
Definition answer_word p b : word (machine p) :=
  [(lookup_path p, lookup_event); (finish_path p b, finish_event p b)].

Definition reached_answer p u :=
  native (example_program p) u (answer p (test u)) /\
  confirmed (machine p) (replay (machine p)) (result_state p) u
    (answer_word p (test u)) (finish_path p (test u)) (B.Returned (OutFinish (action p (test u)))).

Lemma reaches p u : reached_answer p u.
Proof.
  split; [apply native_answer; reflexivity|].
  apply (confirmed_exact _ _ _ _ (proj1 (image_ready p)) (replay_faithful _ _) I).
  set (t := rb_set_pc (demo_s1 u) (if test u then target p true else target p false)).
  assert (F : SailStep.step (machine p) t tt =
    StepFinish [finish_event p (test u)] (action p (test u)) t).
  { unfold t. destruct p, (test u); reflexivity. }
  exists (Halt (machine p) (B.Returned (OutFinish (action p (test u)))) t).
  split; [|now exists t].
  refine (B.advance (normal (machine p) u (demo_init u) tt [lookup_event] (demo_s1 u) eq_refl) _).
  refine (B.advance (issue (machine p) u lookup_event _) _).
  refine (B.advance (normal (machine p) u (demo_s1 u) tt [] t eq_refl) _).
  refine (B.advance (finish (machine p) u t tt _ _ t F) _).
  refine (B.advance (issue (machine p) u (finish_event p (test u)) _) _).
  constructor.
Qed.

Theorem concrete_two_program_end_to_end_equiv :
  run_image Original /\ run_image Relocated /\
  forall u, reached_answer Original u /\ reached_answer Relocated u /\
    answer Original (test u) <> answer Relocated (test u) /\
    strict_difference initial_bytes (traces Original) (traces Relocated) u = false /\
    strict_equivalence (example_program Original) (example_program Relocated)
      initial_bytes barrier barrier u.
Proof.
  split; [apply run_from_entry|]. split; [apply run_from_entry|].
  intro u. split; [apply reaches|]. split; [apply reaches|].
  split; [destruct (test u); discriminate|].
  assert (D : strict_difference initial_bytes (traces Original) (traces Relocated) u = false).
  { unfold strict_difference. rewrite !traces_single. destruct (test u); reflexivity. }
  split; [exact D|].
  exact (proj1 (proj1 (end_to_end_strict_effects_sound
    (example_program Original) (example_program Relocated) initial_bytes barrier barrier _ _
    (image_ready Original) (image_ready Relocated) (traces_exact Original)
    (traces_exact Relocated) u)) D).
Qed.

Definition failing_input : Env bool := fun _ => false.
Theorem concrete_two_program_end_to_end_diff :
  run_image Original /\ run_image Mutated /\
  (forall u, strict_difference initial_bytes (traces Original) (traces Mutated) u =
             negb (test u)) /\
  reached_answer Original failing_input /\ reached_answer Mutated failing_input /\
  hist_outcome (answer Original false) = OutFinish 1%N /\
  hist_outcome (answer Mutated false) = OutFinish 3%N /\
  strict_counterexample (example_program Original) (example_program Mutated)
    initial_bytes barrier barrier failing_input.
Proof.
  split; [apply run_from_entry|]. split; [apply run_from_entry|].
  split; [intro u; unfold strict_difference; rewrite !traces_single; destruct (test u); reflexivity|].
  split; [apply reaches|]. split; [apply reaches|].
  split; [reflexivity|]. split; [reflexivity|].
  exact (proj1 (proj2 (end_to_end_strict_effects_sound
    (example_program Original) (example_program Mutated) initial_bytes barrier barrier _ _
    (image_ready Original) (image_ready Mutated) (traces_exact Original)
    (traces_exact Mutated) failing_input)) eq_refl).
Qed.

Print Assumptions end_to_end_extraction_equivalence.
Print Assumptions original_references.
Print Assumptions end_to_end_strict_effects_sound.
Print Assumptions end_to_end_isolated_map_sound.
Print Assumptions end_to_end_coverage_sound.
Print Assumptions end_to_end_joint_v6_sound.
Print Assumptions changed_suffix_blocks.
Print Assumptions end_to_end_private_chunks_and_suffix_sound.
Print Assumptions concrete_two_program_end_to_end_equiv.
Print Assumptions concrete_two_program_end_to_end_diff.
