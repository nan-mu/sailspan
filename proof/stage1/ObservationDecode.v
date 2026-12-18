(** * Pillar 3: Observation Tree Ownership, Decoding, Real [Span] Widening,
      Dynamic Migration Validation & Per-Group [Targets::collect] ([ObservationDecode])

    Models the observation and site-analysis operations of Stage 1.
    1. Exact [ObservationTree::matching_cases] ([src/whole_model/observation.rs:50-59]):
       forest scope check, unique-leaf matching, and all-cases-in-scope check
       (rejecting both foreign-forest references AND duplicate-leaf ambiguity);
    2. Occurrence indexing by [(ObservationSite, history)] and predecessor-order
       decoding [B_P] invariant under leaf-list permutation;
    3. Real [sites::register] abstract domain ([src/whole_model/inference/sites.rs:756-843],
       [src/whole_model/inference/sites/bounds.rs:10-95]):
       - [Span] bit-width interval + threshold widening ([span_widen_encloses]),
       - [SiteWord] with [gamma_word] covering BOTH
         numeric value enclosure AND [definition] consistency,
       - [widen_cells] (missing-cell removal, width-mismatch removal,
         [changed |= word.definition.is_some()] propagation),
       - canonical cell maps and a per-edge budget of eight distinct entries,
       - sound over-approximation ([widen_cells_overapproximates]), fixed-point
         flag soundness ([widen_cells_changed_false_exact]), and strict
         termination measure ([widen_cells_measure_decreases]);
    4. Exact dynamic migration / indirect-jump validation
       ([src/whole_model/inference/history.rs:64-111] & [inference/advance.rs:127-131]):
       both [(Some factor, Some relation)] and factor-free [(None, None)] paths,
       with observation-history preservation DERIVED from observation-free
       migration steps (never assumed in the validator);
    5. Per-pending-group [Targets::collect] ([src/whole_model/observation/frontier.rs:24-97]):
       each pending frontier independently classifies as closed-CFG reachable or
       [Unclassified], with multi-step site coverage PROVED by induction from
       single-step CFG edge soundness ([targets_collect_per_group_sound]).

    Zero custom axioms; compiles cleanly under Rocq 9.2 [Stdlib]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From SailspanStage1 Require Import SailStep LocalStep ForwardForest.
Import ListNotations.
Import SailStep.
Import LocalStep.
Import ForwardForest.

Module ObservationDecode.

(** ** 1. Exact [ObservationTree::matching_cases] ([src/whole_model/observation.rs:50-59]) *)

Record ForestRef : Type := mkForestRef {
  ref_forest : nat;
  ref_node : nat;
}.

Definition ref_eqb (a b : ForestRef) : bool :=
  Nat.eqb (ref_forest a) (ref_forest b) && Nat.eqb (ref_node a) (ref_node b).

Lemma ref_eqb_eq a b : ref_eqb a b = true <-> a = b.
Proof.
  destruct a as [fa na], b as [fb nb]. unfold ref_eqb; simpl.
  rewrite Bool.andb_true_iff, !Nat.eqb_eq.
  split; [intros [-> ->]; reflexivity | intro H; injection H as -> ->; auto].
Qed.

Record TreeLeaf : Type := mkTreeLeaf {
  leaf_history : nat;
  leaf_cases : list ForestRef;
}.

Record ObservationTree : Type := mkObsTree {
  tree_scope : nat;
  tree_leaves : list TreeLeaf;
}.

Definition mem_ref (r : ForestRef) (xs : list ForestRef) : bool :=
  existsb (ref_eqb r) xs.

Lemma mem_ref_true r xs : mem_ref r xs = true <-> In r xs.
Proof.
  unfold mem_ref. rewrite existsb_exists.
  split.
  - intros (y & Hy & Heq). apply ref_eqb_eq in Heq. subst. exact Hy.
  - intro Hin. exists r. split; [exact Hin | apply ref_eqb_eq; reflexivity].
Qed.

(** Exact Rust semantics of [ObservationTree::matching_cases] ([observation.rs:50-59]):
    1. [owner == reference.forest()]
    2. Exactly one leaf in [tree_leaves] contains [reference]
    3. Every case in that unique leaf belongs to [owner]. *)
Definition matching_cases (t : ObservationTree) (r : ForestRef) : option (list ForestRef) :=
  let owner := tree_scope t in
  if negb (Nat.eqb owner (ref_forest r)) then None
  else
    match filter (fun l => mem_ref r (leaf_cases l)) (tree_leaves t) with
    | [leaf] =>
        if forallb (fun c => Nat.eqb (ref_forest c) owner) (leaf_cases leaf) then
          Some (leaf_cases leaf)
        else None
    | _ => None
    end.

(** Theorem 3.1 (Exact [matching_cases] Specification — Closing B6):
    [matching_cases t r = Some cs] iff [r] belongs to [tree_scope t], there is a
    UNIQUE leaf [l] in [tree_leaves t] containing [r] with [leaf_cases l = cs],
    and every case in [cs] belongs to [tree_scope t]. *)
Theorem matching_cases_exact t r cs :
  matching_cases t r = Some cs <->
  ref_forest r = tree_scope t /\
  (exists l,
     filter (fun lf => mem_ref r (leaf_cases lf)) (tree_leaves t) = [l] /\
     leaf_cases l = cs /\
     forall c, In c cs -> ref_forest c = tree_scope t).
Proof.
  unfold matching_cases.
  destruct (Nat.eqb (tree_scope t) (ref_forest r)) eqn:Hsc; simpl.
  - apply Nat.eqb_eq in Hsc.
    destruct (filter (fun l => mem_ref r (leaf_cases l)) (tree_leaves t)) as [|l1 [|l2 rest]] eqn:Hf.
    + split; [discriminate | intros (_ & l & H & _); discriminate].
    + destruct (forallb (fun c => Nat.eqb (ref_forest c) (tree_scope t)) (leaf_cases l1)) eqn:Hall.
      * rewrite forallb_forall in Hall.
        split.
        -- intro H; injection H as <-.
           split; [symmetry; exact Hsc|].
           exists l1. split; [reflexivity | split; [reflexivity|]].
           intros c Hc. apply Nat.eqb_eq. apply Hall; exact Hc.
        -- intros (_ & l & Hl & Hcs & _).
           injection Hl as ->. rewrite Hcs. reflexivity.
      * split; [discriminate|].
        intros (_ & l & Hl & Hcs & Hfor).
        injection Hl as ->. rewrite Hcs in Hall.
        assert (Htrue : forallb (fun c => Nat.eqb (ref_forest c) (tree_scope t)) cs = true).
        { apply forallb_forall. intros c Hc. apply Nat.eqb_eq. apply Hfor; exact Hc. }
        congruence.
    + split; [discriminate | intros (_ & l & H & _); discriminate].
  - split; [discriminate|].
    intros [Heq _]. rewrite Heq, Nat.eqb_refl in Hsc. discriminate.
Qed.

(** Corollary 3.1b (Closes Codex's B6 Same-Scope Multi-Leaf Counterexample):
    If [r] appears in two distinct positions of [tree_leaves t] (even within
    the same forest scope), [matching_cases t r] returns [None]; and foreign
    forest references always return [None]. *)
Corollary matching_cases_rejects_foreign_and_ambiguous t r :
  (ref_forest r <> tree_scope t -> matching_cases t r = None) /\
  (forall l1 l2 rest,
     filter (fun l => mem_ref r (leaf_cases l)) (tree_leaves t) = l1 :: l2 :: rest ->
     matching_cases t r = None).
Proof.
  split.
  - intro Hneq. unfold matching_cases.
    destruct (Nat.eqb (tree_scope t) (ref_forest r)) eqn:Heq; [apply Nat.eqb_eq in Heq; congruence | reflexivity].
  - intros l1 l2 rest Hf. unfold matching_cases.
    destruct (Nat.eqb (tree_scope t) (ref_forest r)); simpl; [rewrite Hf; reflexivity | reflexivity].
Qed.

(** ** 2. Occurrence Indexing & Observation Forest Decoding [B_P] *)

Section Decoding.
Context (A : SailArch).

Let Input := ArchInput A.
Let State := ArchState A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

Record IndexedOcc : Type := mkIndexedOcc {
  iocc_prefix : list Occ;
  iocc_occ : Occ;
}.

Fixpoint index_events (prefix : list Occ) (ev : list Occ) : list IndexedOcc :=
  match ev with
  | [] => []
  | o :: rest => mkIndexedOcc prefix o :: index_events (prefix ++ [o]) rest
  end.

Lemma index_events_map_occ prefix ev :
  map iocc_occ (index_events prefix ev) = ev.
Proof.
  revert prefix. induction ev as [|o rest IH]; intro prefix; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma index_events_prefix_sound prefix ev :
  forall io, In io (index_events prefix ev) ->
    exists mid post, prefix ++ ev = iocc_prefix io ++ iocc_occ io :: post /\
                     iocc_prefix io = prefix ++ mid.
Proof.
  revert prefix. induction ev as [|o rest IH]; intros prefix io Hin; simpl in Hin; [contradiction|].
  destruct Hin as [<- | Hin]; simpl.
  - exists [], rest. split; [reflexivity | now rewrite app_nil_r].
  - destruct (IH (prefix ++ [o]) io Hin) as (mid & post & Heq & Hpre).
    exists (o :: mid), post. split; [rewrite <- app_assoc in Heq; exact Heq | rewrite Hpre, <- app_assoc; reflexivity].
Qed.

Theorem occurrence_index_reconstructs_events ev :
  map iocc_occ (index_events [] ev) = ev.
Proof. apply index_events_map_occ. Qed.

Definition B_P (st : ExplorerState A) (u : Input) (h : Hist) : Prop :=
  legal_input A u /\
  exists lf,
    In lf (exp_leaves A st) /\
    node_guard A lf u /\
    mkHistory (node_events A lf u) (node_outcome A lf u) = h.

Theorem decode_order_invariant st1 st2 u h :
  (forall lf, In lf (exp_leaves A st1) <-> In lf (exp_leaves A st2)) ->
  B_P st1 u h <-> B_P st2 u h.
Proof.
  intro Heq. unfold B_P.
  split; intros [Hleg (lf & Hlf & Hg & Hh)];
    split; try exact Hleg; exists lf; repeat split; try assumption; now apply Heq.
Qed.

Theorem decode_preserves_parent_prefix
    {ProfileKey InVals : Type}
    (D_at : N -> ThreeWayDispatcher A ProfileKey InVals)
    (RO : RuntimeOracle A)
    st lf pid u :
  ForwardRun A ProfileKey InVals D_at RO (init_explorer A) st ->
  In lf (exp_leaves A st) ->
  node_parent A lf = Some pid ->
  legal_input A u ->
  node_guard A lf u ->
  exists p,
    In p (exp_nodes A st) /\
    node_id A p = pid /\
    node_depth A lf = S (node_depth A p) /\
    node_guard A p u /\
    exists ev_step, node_events A lf u = node_events A p u ++ ev_step.
Proof.
  intros Hrun Hlf Hpar Hleg Hg.
  destruct (forward_invariants A ProfileKey InVals D_at RO st Hrun) as (_ & _ & _ & Hlin & Hpc & _).
  pose proof (Hlin lf Hlf) as Hnd.
  destruct (Hpc lf pid Hnd Hpar) as (p & Hp & Hid & Hdep & Hext).
  destruct (Hext u Hleg Hg) as (Hpg & ev_step & Hev).
  exists p. split; [exact Hp | split; [exact Hid | split; [exact Hdep | split; [exact Hpg | exists ev_step; exact Hev]]]].
Qed.

End Decoding.

(** ** 3. Real [sites::register] Widening: [Span * option N] & [MAX_EXACT_PER_EDGE = 8] (Closing B5) *)

Definition MAX_EXACT_PER_EDGE : nat := 8.
Definition U128_MAX : N := 340282366920938463463374607431768211455%N.
Lemma u128_max_succ : (U128_MAX + 1 = 2 ^ 128)%N.
Proof. reflexivity. Qed.
Opaque U128_MAX.

(** Bit-width-tagged unsigned interval matching [src/whole_model/inference/sites/bounds.rs:11-15]. *)
Record Span : Type := mkSpan {
  span_lo : N;
  span_hi : N;
  span_width : N;
}.

Definition span_eqb (a b : Span) : bool :=
  N.eqb (span_lo a) (span_lo b) &&
  N.eqb (span_hi a) (span_hi b) &&
  N.eqb (span_width a) (span_width b).

Lemma span_eqb_eq a b : span_eqb a b = true <-> a = b.
Proof.
  destruct a as [la ha wa], b as [lb hb wb]. unfold span_eqb; simpl.
  rewrite !Bool.andb_true_iff, !N.eqb_eq.
  split; [intros [[-> ->] ->]; reflexivity | intro H; injection H as -> -> ->; auto].
Qed.

Definition span_wf (s : Span) : Prop :=
  (span_lo s <= span_hi s <= U128_MAX)%N.

Definition in_span (s : Span) (v : N) : Prop :=
  (span_lo s <= v <= span_hi s)%N.

(** Threshold helpers matching [bounds.rs:77-93]:
    - [max_threshold_le th x]: largest [t in th] with [t <= x], defaulting to [0];
    - [min_threshold_ge th x]: smallest [t in th] with [t >= x], defaulting to [U128_MAX]. *)
Fixpoint max_threshold_le (th : list N) (x : N) : N :=
  match th with
  | [] => 0%N
  | t :: rest =>
      let r := max_threshold_le rest x in
      if N.leb t x then N.max t r else r
  end.

Fixpoint min_threshold_ge (th : list N) (x : N) : N :=
  match th with
  | [] => U128_MAX
  | t :: rest =>
      let r := min_threshold_ge rest x in
      if N.leb x t then N.min t r else r
  end.

Lemma max_threshold_le_bound th x : (max_threshold_le th x <= x)%N.
Proof.
  induction th as [|t rest IH]; simpl; [lia|].
  destruct (N.leb t x) eqn:Hle; [apply N.leb_le in Hle; lia | exact IH].
Qed.

Lemma min_threshold_ge_bound th x :
  (x <= U128_MAX)%N -> (x <= min_threshold_ge th x <= U128_MAX)%N.
Proof.
  intro Hx. induction th as [|t rest IH]; simpl; [lia|].
  destruct (N.leb x t) eqn:Hle; [apply N.leb_le in Hle; lia | exact IH].
Qed.

(** Prove [N.land a b <= a] and [a <= N.lor a b] cleanly in pure [NArith]. *)
Lemma land_le_l_aux : forall a b, (N.land a b <= a)%N.
Proof.
  assert (Hpos : forall p q, (Pos.land p q <= N.pos p)%N).
  { induction p as [p IH|p IH|]; intros [q|q|]; simpl; try lia.
    - destruct (Pos.land p q) eqn:H; simpl; try lia.
      specialize (IH q). rewrite H in IH. lia.
    - destruct (Pos.land p q) eqn:H; simpl; try lia.
      specialize (IH q). rewrite H in IH. lia.
    - destruct (Pos.land p q) eqn:H; simpl; try lia.
      specialize (IH q). rewrite H in IH. lia.
    - destruct (Pos.land p q) eqn:H; simpl; try lia.
      specialize (IH q). rewrite H in IH. lia. }
  intros [|p] [|q]; simpl; try lia. apply Hpos.
Qed.

Lemma lor_ge_l_aux : forall a b, (a <= N.lor a b)%N.
Proof.
  assert (Hpos : forall p q, (p <= Pos.lor p q)%positive).
  { induction p as [p IH|p IH|]; intros [q|q|]; simpl; try lia.
    - specialize (IH q). lia.
    - specialize (IH q). lia.
    - specialize (IH q). lia.
    - specialize (IH q). lia. }
  intros [|p] [|q]; simpl; try lia.
  specialize (Hpos p q). lia.
Qed.

Lemma lor_le_u128 a b :
  (a <= U128_MAX)%N -> (b <= U128_MAX)%N -> (N.lor a b <= U128_MAX)%N.
Proof.
  intros Ha Hb.
  assert (Hpow : (U128_MAX + 1 = 2 ^ 128)%N) by exact u128_max_succ.
  assert (Hlt : (N.lor a b < 2 ^ 128)%N).
  { destruct (N.eq_dec (N.lor a b) 0) as [-> | Hnz]; [lia|].
    apply N.log2_lt_pow2; [lia|].
    rewrite N.log2_lor.
    assert (Ha' : (a = 0 \/ N.log2 a < 128)%N).
    { destruct (N.eq_dec a 0); [left; assumption | right; apply N.log2_lt_pow2; lia]. }
    assert (Hb' : (b = 0 \/ N.log2 b < 128)%N).
    { destruct (N.eq_dec b 0); [left; assumption | right; apply N.log2_lt_pow2; lia]. }
    destruct Ha' as [-> | Ha']; destruct Hb' as [-> | Hb'];
      change (N.log2 0) with 0%N in *; lia. }
  lia.
Qed.

(** Faithful model of [Span::widen(self, other, thresholds)] ([bounds.rs:69-95]):
    parameterized by the tail bitmask [tail <= U128_MAX] computed from
    [(min lo ^ max hi).leading_zeros()]. *)
Definition span_widen_with_tail (s1 s2 : Span) (tail : N) (th : list N) : option Span :=
  if negb (N.eqb (span_width s1) (span_width s2)) then None
  else
    let new_lo :=
      if N.ltb (span_lo s2) (span_lo s1) then
        N.max (N.land (span_lo s2) (N.lxor U128_MAX tail)) (max_threshold_le th (span_lo s2))
      else span_lo s1 in
    let new_hi :=
      if N.ltb (span_hi s1) (span_hi s2) then
        N.min (N.lor (span_hi s2) tail) (min_threshold_ge th (span_hi s2))
      else span_hi s1 in
    Some (mkSpan new_lo new_hi (span_width s1)).

(** Theorem 3.2 (Exact Enclosure & Monotonicity of Real [Span::widen]):
    For any well-formed spans [s1, s2], any [tail <= U128_MAX], and any
    [thresholds], if [span_widen_with_tail s1 s2 tail th = Some s'], then:
    1. [s'] is well-formed ([span_lo s' <= span_hi s' <= U128_MAX]);
    2. [span_lo s' <= min(span_lo s1, span_lo s2)] and [max(span_hi s1, span_hi s2) <= span_hi s'];
    3. Every value in [s1] OR [s2] is enclosed in [s']! *)
Theorem span_widen_encloses s1 s2 tail th s' :
  span_wf s1 ->
  span_wf s2 ->
  (tail <= U128_MAX)%N ->
  span_widen_with_tail s1 s2 tail th = Some s' ->
  span_wf s' /\
  (span_lo s' <= N.min (span_lo s1) (span_lo s2))%N /\
  (N.max (span_hi s1) (span_hi s2) <= span_hi s')%N /\
  (forall v, in_span s1 v \/ in_span s2 v -> in_span s' v).
Proof.
  intros [Hlo1 Hhi1] [Hlo2 Hhi2] Htail Hw.
  unfold span_widen_with_tail in Hw.
  destruct (N.eqb (span_width s1) (span_width s2)) eqn:Hweq; [|discriminate].
  simpl in Hw. injection Hw as <-.
  assert (Hlo_bound :
    (let nl := if N.ltb (span_lo s2) (span_lo s1)
               then N.max (N.land (span_lo s2) (N.lxor U128_MAX tail)) (max_threshold_le th (span_lo s2))
               else span_lo s1 in
     nl <= N.min (span_lo s1) (span_lo s2))%N).
  { destruct (N.ltb (span_lo s2) (span_lo s1)) eqn:Hlt.
    - apply N.ltb_lt in Hlt.
      pose proof (land_le_l_aux (span_lo s2) (N.lxor U128_MAX tail)).
      pose proof (max_threshold_le_bound th (span_lo s2)). lia.
    - apply N.ltb_ge in Hlt. lia. }
  assert (Hhi_bound :
    (let nh := if N.ltb (span_hi s1) (span_hi s2)
               then N.min (N.lor (span_hi s2) tail) (min_threshold_ge th (span_hi s2))
               else span_hi s1 in
     N.max (span_hi s1) (span_hi s2) <= nh /\ nh <= U128_MAX)%N).
  { destruct (N.ltb (span_hi s1) (span_hi s2)) eqn:Hlt.
    - apply N.ltb_lt in Hlt.
      pose proof (lor_ge_l_aux (span_hi s2) tail).
      pose proof (lor_le_u128 (span_hi s2) tail ltac:(lia) Htail).
      pose proof (min_threshold_ge_bound th (span_hi s2) ltac:(lia)). lia.
    - apply N.ltb_ge in Hlt. lia. }
  simpl in *.
  split; [unfold span_wf; simpl; lia|].
  split; [exact Hlo_bound|].
  split; [exact (proj1 Hhi_bound)|].
  intros v [Hv1 | Hv2]; unfold in_span in *; simpl in *; lia.
Qed.

(** Strict interval growth whenever [span_widen_with_tail] changes [s1]. *)
Lemma span_widen_changed_grows s1 s2 tail th s' :
  span_wf s1 ->
  span_wf s2 ->
  (tail <= U128_MAX)%N ->
  span_widen_with_tail s1 s2 tail th = Some s' ->
  s' <> s1 ->
  (span_hi s' - span_lo s' > span_hi s1 - span_lo s1)%N.
Proof.
  intros Hwf1 Hwf2 Htail Hw Hneq.
  pose proof (span_widen_encloses s1 s2 tail th s' Hwf1 Hwf2 Htail Hw) as (Hwf' & Hlo' & Hhi' & _).
  unfold span_widen_with_tail in Hw.
  destruct (N.eqb (span_width s1) (span_width s2)); [|discriminate].
  simpl in Hw. injection Hw as <-.
  destruct s1 as [l1 h1 w1]; simpl in *.
  destruct (N.eq_dec
    (if N.ltb (span_lo s2) l1 then N.max (N.land (span_lo s2) (N.lxor U128_MAX tail)) (max_threshold_le th (span_lo s2)) else l1) l1) as [Hel | Hnel];
  destruct (N.eq_dec
    (if N.ltb h1 (span_hi s2) then N.min (N.lor (span_hi s2) tail) (min_threshold_ge th (span_hi s2)) else h1) h1) as [Heh | Hneh].
  - exfalso. apply Hneq. rewrite Hel, Heh. reflexivity.
  - unfold span_wf in Hwf1; simpl in Hwf1. lia.
  - unfold span_wf in Hwf1; simpl in Hwf1. lia.
  - unfold span_wf in Hwf1; simpl in Hwf1. lia.
Qed.

(** Full [AbstractWord] and [Cells] map matching [src/whole_model/inference/sites.rs:780-808]. *)
Record SiteWord : Type := mkSiteWord {
  sw_span : Span;
  sw_def : option N;
}.

Definition option_eqb_N (a b : option N) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => N.eqb x y
  | _, _ => false
  end.

Lemma option_eqb_N_eq a b : option_eqb_N a b = true <-> a = b.
Proof.
  destruct a as [x|], b as [y|]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply N.eqb_eq in H; congruence.
  - injection H as ->; apply N.eqb_refl.
Qed.

Definition is_some_N (o : option N) : bool :=
  match o with Some _ => true | None => false end.

(** Full concretization covering BOTH concrete numeric value AND [definition] tag! *)
Definition gamma_word (w : SiteWord) (v : N) (d : option N) : Prop :=
  in_span (sw_span w) v /\
  match sw_def w with
  | None => True
  | Some d0 => d = Some d0
  end.

Definition Cells := list (nat * SiteWord).

Fixpoint lookup_cell (slot : nat) (cs : Cells) : option SiteWord :=
  match cs with
  | [] => None
  | (k, w) :: rest => if Nat.eqb k slot then Some w else lookup_cell slot rest
  end.

(** Concretization of [Cells]: missing cell means Top ([True]), present cell
    enforces [gamma_word] (BOTH interval AND definition)! *)
Definition gamma_cells (cs : Cells) (env_val : nat -> N) (env_def : nat -> option N) : Prop :=
  forall slot w,
    lookup_cell slot cs = Some w ->
    gamma_word w (env_val slot) (env_def slot).

(** Exact model of [prior.retain(|slot, word| ...)] in [sites.rs:785-802],
    including missing-cell removal, width-mismatch removal,
    [changed |= word.definition.is_some()] on definition drop, and [Span::widen]. *)
Fixpoint widen_cells (prior incoming : Cells) (tail_for : Span -> Span -> N) (th : list N)
    : Cells * bool :=
  match prior with
  | [] => ([], false)
  | (slot, word) :: rest =>
      let '(rest', ch_rest) := widen_cells rest incoming tail_for th in
      match lookup_cell slot incoming with
      | None => (rest', true)
      | Some other =>
          match span_widen_with_tail (sw_span word) (sw_span other)
                  (tail_for (sw_span word) (sw_span other)) th with
          | None => (rest', true)
          | Some wider =>
              let same_def := option_eqb_N (sw_def word) (sw_def other) in
              let new_def := if same_def then sw_def word else None in
              let def_changed := if same_def then false else is_some_N (sw_def word) in
              let val_changed := negb (span_eqb wider (sw_span word)) in
              ((slot, mkSiteWord wider new_def) :: rest',
               def_changed || val_changed || ch_rest)
          end
      end
  end.

Definition cells_wf (cs : Cells) : Prop :=
  forall slot w, lookup_cell slot cs = Some w -> span_wf (sw_span w).

Lemma lookup_cell_in_cons slot k w rest :
  lookup_cell slot ((k, w) :: rest) =
  if Nat.eqb k slot then Some w else lookup_cell slot rest.
Proof. reflexivity. Qed.

(** Note: Rust's [Cells] is a [BTreeMap<Cell, Word>], so keys are unique ([NoDup (map fst cs)]). *)
Lemma lookup_cell_not_in slot cs :
  ~ In slot (map fst cs) -> lookup_cell slot cs = None.
Proof.
  induction cs as [|[k w] rest IH]; intro Hnin; simpl in *; [reflexivity|].
  destruct (Nat.eqb k slot) eqn:Heq.
  - apply Nat.eqb_eq in Heq. exfalso. apply Hnin. left; exact Heq.
  - apply IH. intro Hin. apply Hnin. right; exact Hin.
Qed.

Lemma widen_cells_keys_subset prior incoming tail_for th s :
  In s (map fst (fst (widen_cells prior incoming tail_for th))) ->
  In s (map fst prior).
Proof.
  induction prior as [|[k word] rest IH]; simpl; [contradiction|].
  destruct (widen_cells rest incoming tail_for th) as [rest' ch] eqn:Hr.
  destruct (lookup_cell k incoming) as [other|]; simpl; [|right; apply IH; exact H].
  destruct (span_widen_with_tail _ _ _ _); simpl; [|right; apply IH; exact H].
  intros [<- | Hrest]; [left; reflexivity | right; apply IH; exact Hrest].
Qed.

Theorem widen_cells_overapproximates prior incoming tail_for th env_val env_def :
  NoDup (map fst prior) ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  (forall k w, In (k, w) prior -> span_wf (sw_span w)) ->
  cells_wf incoming ->
  (gamma_cells prior env_val env_def \/ gamma_cells incoming env_val env_def) ->
  gamma_cells (fst (widen_cells prior incoming tail_for th)) env_val env_def.
Proof.
  intros Hnd Htail Hwf_p Hwf_i Hdisj.
  induction prior as [|[k word] rest IH]; simpl in *.
  - intros slot w H; discriminate.
  - inversion Hnd as [|? ? Hnin Hnd_rest]; subst.
    assert (Hwf_rest : forall k0 w0, In (k0, w0) rest -> span_wf (sw_span w0))
      by (intros k0 w0 Hin; apply (Hwf_p k0 w0); right; exact Hin).
    assert (Hwf_word : span_wf (sw_span word))
      by (apply (Hwf_p k word); left; reflexivity).
    assert (Hdisj_rest : gamma_cells rest env_val env_def \/ gamma_cells incoming env_val env_def).
    { destruct Hdisj as [Hp | Hi]; [|right; exact Hi].
      left. intros slot w Hlu.
      apply (Hp slot w). simpl.
      destruct (Nat.eqb k slot) eqn:Hks; [|exact Hlu].
      apply Nat.eqb_eq in Hks; subst.
      rewrite (lookup_cell_not_in slot rest Hnin) in Hlu. discriminate. }
    specialize (IH Hnd_rest Hwf_rest Hdisj_rest).
    destruct (widen_cells rest incoming tail_for th) as [rest' ch] eqn:Hr; simpl in *.
    destruct (lookup_cell k incoming) as [other|] eqn:Hinc; simpl; [|exact IH].
    destruct (span_widen_with_tail (sw_span word) (sw_span other)
                (tail_for (sw_span word) (sw_span other)) th) as [wider|] eqn:Hw; simpl; [|exact IH].
    intros slot w Hlu. simpl in Hlu.
    destruct (Nat.eqb k slot) eqn:Hks; [|apply IH; exact Hlu].
    apply Nat.eqb_eq in Hks; subst. injection Hlu as <-.
    pose proof (span_widen_encloses (sw_span word) (sw_span other) _ th wider
                  Hwf_word (Hwf_i slot other Hinc) (Htail _ _) Hw) as (_ & _ & _ & Henc).
    unfold gamma_word; simpl.
    destruct Hdisj as [Hp | Hi].
    + assert (Hwp : gamma_word word (env_val slot) (env_def slot)).
      { apply (Hp slot word). simpl. rewrite Nat.eqb_refl. reflexivity. }
      destruct Hwp as [Hsp Hdp].
      split; [apply Henc; left; exact Hsp|].
      destruct (option_eqb_N (sw_def word) (sw_def other)); [exact Hdp | exact I].
    + assert (Hwi : gamma_word other (env_val slot) (env_def slot)) by (apply (Hi slot other Hinc)).
      destruct Hwi as [Hsi Hdi].
      split; [apply Henc; right; exact Hsi|].
      destruct (option_eqb_N (sw_def word) (sw_def other)) eqn:Hdeq; [|exact I].
      apply option_eqb_N_eq in Hdeq. rewrite Hdeq. exact Hdi.
Qed.

(** Theorem 3.4 (Fixed-Point [changed = false] Soundness — Dots #1650 Audit Fix):
    Whenever [widen_cells] reports [changed = false], the output [Cells] (BOTH
    every [Span] AND every [sw_def]) is strictly equal to [prior]. In particular,
    dropping [sw_def] from [Some _] to [None] ALWAYS forces [changed = true]. *)
Theorem widen_cells_changed_false_exact prior incoming tail_for th :
  snd (widen_cells prior incoming tail_for th) = false ->
  fst (widen_cells prior incoming tail_for th) = prior.
Proof.
  induction prior as [|[k word] rest IH]; simpl; [reflexivity|].
  destruct (widen_cells rest incoming tail_for th) as [rest' ch] eqn:Hr; simpl in *.
  destruct (lookup_cell k incoming) as [other|]; simpl; [|intro H; discriminate].
  destruct (span_widen_with_tail _ _ _ _) as [wider|]; simpl; [|intro H; discriminate].
  rewrite !Bool.orb_false_iff, Bool.negb_false_iff, span_eqb_eq.
  intros [[Hdef Hval] Hch].
  f_equal; [|apply IH; exact Hch].
  f_equal. destruct word as [sp df]; simpl in *.
  rewrite Hval.
  destruct (option_eqb_N df (sw_def other)); [reflexivity|].
  destruct df; simpl in Hdef; [discriminate | reflexivity].
Qed.

(** Strict well-founded termination measure for [widen_cells]:
    each [changed = true] step either removes a cell, drops a [Some] definition
    to [None], or strictly shrinks a cell's slack [U128_MAX - (hi - lo)]. *)
Definition word_slack (w : SiteWord) : N :=
  (U128_MAX - (span_hi (sw_span w) - span_lo (sw_span w)))%N.

Fixpoint cells_measure (cs : Cells) : N :=
  match cs with
  | [] => 0%N
  | (_, w) :: rest =>
      (1 + (if is_some_N (sw_def w) then 1 else 0) + word_slack w + cells_measure rest)%N
  end.

Lemma widen_cells_measure_le prior incoming tail_for th :
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  (forall k w, In (k, w) prior -> span_wf (sw_span w)) ->
  cells_wf incoming ->
  (cells_measure (fst (widen_cells prior incoming tail_for th)) <= cells_measure prior)%N.
Proof.
  intros Htail Hwf_p Hwf_i.
  induction prior as [|[k word] rest IH]; simpl; [lia|].
  assert (Hwf_rest : forall k0 w0, In (k0, w0) rest -> span_wf (sw_span w0))
    by (intros k0 w0 Hin; apply (Hwf_p k0 w0); right; exact Hin).
  assert (Hwf_word : span_wf (sw_span word))
    by (apply (Hwf_p k word); left; reflexivity).
  specialize (IH Hwf_rest).
  destruct (widen_cells rest incoming tail_for th) as [rest' ch]; simpl in *.
  destruct (lookup_cell k incoming) as [other|] eqn:Hinc; simpl; [|lia].
  destruct (span_widen_with_tail (sw_span word) (sw_span other)
              (tail_for (sw_span word) (sw_span other)) th) as [wider|] eqn:Hw; simpl; [|lia].
  pose proof (span_widen_encloses _ _ _ _ wider Hwf_word (Hwf_i k other Hinc) (Htail _ _) Hw)
    as (Hwf' & Hlo' & Hhi' & _).
  assert (Hlo_w : (span_lo wider <= span_lo (sw_span word))%N)
    by (eapply N.le_trans; [exact Hlo' | apply N.le_min_l]).
  assert (Hhi_w : (span_hi (sw_span word) <= span_hi wider)%N)
    by (eapply N.le_trans; [apply N.le_max_l | exact Hhi']).
  unfold word_slack, span_wf in *; cbn [sw_span sw_def] in *.
  destruct (option_eqb_N (sw_def word) (sw_def other)); destruct (sw_def word); unfold is_some_N; lia.
Qed.

(** Theorem 3.5 (Termination Measure Strictly Decreases on [changed = true]):
    Every [widen_cells] update that reports [changed = true] strictly decreases
    [cells_measure : Cells -> N], guaranteeing finite convergence of the
    per-edge widening loop in [sites.rs:780-808]. *)
Theorem widen_cells_measure_decreases prior incoming tail_for th :
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  (forall k w, In (k, w) prior -> span_wf (sw_span w)) ->
  cells_wf incoming ->
  snd (widen_cells prior incoming tail_for th) = true ->
  (cells_measure (fst (widen_cells prior incoming tail_for th)) < cells_measure prior)%N.
Proof.
  intros Htail Hwf_p Hwf_i.
  induction prior as [|[k word] rest IH]; simpl; [intro H; discriminate|].
  assert (Hwf_rest : forall k0 w0, In (k0, w0) rest -> span_wf (sw_span w0))
    by (intros k0 w0 Hin; apply (Hwf_p k0 w0); right; exact Hin).
  assert (Hwf_word : span_wf (sw_span word))
    by (apply (Hwf_p k word); left; reflexivity).
  pose proof (widen_cells_measure_le rest incoming tail_for th Htail Hwf_rest Hwf_i) as Hle_rest.
  destruct (widen_cells rest incoming tail_for th) as [rest' ch] eqn:Hr; cbn [fst snd] in *.
  destruct (lookup_cell k incoming) as [other|] eqn:Hinc; cbn [fst snd cells_measure];
    [|intros _; destruct (is_some_N (sw_def word)); lia].
  destruct (span_widen_with_tail (sw_span word) (sw_span other)
              (tail_for (sw_span word) (sw_span other)) th) as [wider|] eqn:Hw; cbn [fst snd cells_measure];
    [|intros _; destruct (is_some_N (sw_def word)); lia].
  pose proof (span_widen_encloses _ _ _ _ wider Hwf_word (Hwf_i k other Hinc) (Htail _ _) Hw)
    as (Hwf' & Hlo' & Hhi' & _).
  assert (Hlo_w : (span_lo wider <= span_lo (sw_span word))%N)
    by (eapply N.le_trans; [exact Hlo' | apply N.le_min_l]).
  assert (Hhi_w : (span_hi (sw_span word) <= span_hi wider)%N)
    by (eapply N.le_trans; [apply N.le_max_l | exact Hhi']).
  rewrite !Bool.orb_true_iff.
  intros [[Hdef | Hval] | Hch].
  - (* Definition dropped from [Some _] to [None] *)
    unfold word_slack, span_wf in *; cbn [sw_span sw_def] in *.
    destruct (option_eqb_N (sw_def word) (sw_def other)); [discriminate|].
    destruct (sw_def word); [unfold is_some_N in *; lia | discriminate].
  - (* Span strictly grew *)
    apply Bool.negb_true_iff in Hval.
    assert (Hneq : wider <> sw_span word).
    { intro Heq. rewrite Heq in Hval.
      pose proof (proj2 (span_eqb_eq (sw_span word) (sw_span word)) eq_refl). congruence. }
    pose proof (span_widen_changed_grows _ _ _ _ wider Hwf_word (Hwf_i k other Hinc) (Htail _ _) Hw Hneq) as Hgrow.
    unfold word_slack, span_wf in *; cbn [sw_span sw_def] in *.
    destruct (option_eqb_N (sw_def word) (sw_def other)); destruct (sw_def word); unfold is_some_N; lia.
  - (* Rest strictly decreased *)
    specialize (IH Hwf_rest Hch).
    unfold word_slack, span_wf in *; cbn [sw_span sw_def] in *.
    destruct (option_eqb_N (sw_def word) (sw_def other)); destruct (sw_def word); unfold is_some_N; lia.
Qed.

(** ** 3b. Canonical cell maps and per-edge arrival sequences ([sites.rs:72,775-843]) *)

(** Strict ascending key invariant modeling Rust's [BTreeMap<Cell, Word>] ([sites.rs:72]). *)
Fixpoint cells_sorted_above (lb : nat) (cs : Cells) : Prop :=
  match cs with
  | [] => True
  | (k, _) :: rest => (lb < k)%nat /\ cells_sorted_above k rest
  end.

Definition cells_sorted (cs : Cells) : Prop :=
  match cs with
  | [] => True
  | (k, _) :: rest => cells_sorted_above k rest
  end.

Lemma cells_sorted_above_weaken lb1 lb2 cs :
  (lb1 <= lb2)%nat -> cells_sorted_above lb2 cs -> cells_sorted_above lb1 cs.
Proof.
  intros Hle Hs. destruct cs as [|[k w] rest]; [exact I|].
  destruct Hs as [Hlt Hr]. split; [lia | exact Hr].
Qed.

Lemma cells_sorted_above_gt lb cs s :
  cells_sorted_above lb cs -> In s (map fst cs) -> (lb < s)%nat.
Proof.
  revert lb. induction cs as [|[k w] rest IH]; intros lb Hs Hin; simpl in Hin; [contradiction|].
  destruct Hs as [Hlt Hrest]. destruct Hin as [<- | Htl]; [exact Hlt|].
  pose proof (IH k Hrest Htl). lia.
Qed.

Lemma cells_sorted_above_not_in lb cs :
  cells_sorted_above lb cs -> ~ In lb (map fst cs).
Proof.
  intros Hs Hin. pose proof (cells_sorted_above_gt lb cs lb Hs Hin). lia.
Qed.

Lemma cells_sorted_implies_nodup cs :
  cells_sorted cs -> NoDup (map fst cs).
Proof.
  induction cs as [|[k w] rest IH]; intro Hs; simpl; [constructor|].
  constructor; [exact (cells_sorted_above_not_in k rest Hs)|].
  apply IH. destruct rest as [|[k2 w2] r2]; [exact I | exact (proj2 Hs)].
Qed.

Lemma lookup_cell_sorted_above_none lb cs s :
  cells_sorted_above lb cs -> (s <= lb)%nat -> lookup_cell s cs = None.
Proof.
  intros Hs Hle. apply lookup_cell_not_in. intro Hin.
  pose proof (cells_sorted_above_gt lb cs s Hs Hin). lia.
Qed.

Lemma cells_sorted_in_lookup cs k w :
  cells_sorted cs -> In (k, w) cs -> lookup_cell k cs = Some w.
Proof.
  induction cs as [|[k0 w0] rest IH]; intros Hs Hin; simpl in *; [contradiction|].
  destruct Hin as [Heq | Htl].
  - injection Heq as <- <-. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb k0 k) eqn:Hk.
    + apply Nat.eqb_eq in Hk; subst k0.
      exfalso. apply (cells_sorted_above_not_in k rest Hs).
      apply in_map_iff. exists (k, w); split; [reflexivity | exact Htl].
    + apply IH; [destruct rest as [|[k2 w2] r2]; [exact I | exact (proj2 Hs)] | exact Htl].
Qed.

(** Canonicality theorem: two strictly-sorted [Cells] with identical lookup
    semantics are structurally equal ([=]), matching Rust's [BTreeMap]. *)
Theorem cells_sorted_extensional c1 c2 :
  cells_sorted c1 ->
  cells_sorted c2 ->
  (forall s, lookup_cell s c1 = lookup_cell s c2) ->
  c1 = c2.
Proof.
  revert c2. induction c1 as [|[k1 w1] r1 IH]; intros [|[k2 w2] r2] Hs1 Hs2 Hlu.
  - reflexivity.
  - specialize (Hlu k2); simpl in Hlu; rewrite Nat.eqb_refl in Hlu; discriminate.
  - specialize (Hlu k1); simpl in Hlu; rewrite Nat.eqb_refl in Hlu; discriminate.
  - assert (Hk : k1 = k2).
    { destruct (Nat.lt_trichotomy k1 k2) as [Hlt | [Heq | Hgt]].
      - pose proof (Hlu k1) as H1; simpl in H1; rewrite Nat.eqb_refl in H1.
        destruct (Nat.eqb k2 k1) eqn:E; [apply Nat.eqb_eq in E; lia|].
        rewrite (lookup_cell_sorted_above_none k2 r2 k1 Hs2 ltac:(lia)) in H1; discriminate.
      - exact Heq.
      - pose proof (Hlu k2) as H2; simpl in H2; rewrite Nat.eqb_refl in H2.
        destruct (Nat.eqb k1 k2) eqn:E; [apply Nat.eqb_eq in E; lia|].
        rewrite (lookup_cell_sorted_above_none k1 r1 k2 Hs1 ltac:(lia)) in H2; discriminate. }
    subst k2.
    assert (Hw : w1 = w2).
    { specialize (Hlu k1); simpl in Hlu; rewrite Nat.eqb_refl in Hlu; injection Hlu; auto. }
    subst w2. f_equal.
    apply IH.
    + destruct r1 as [|[k1' w1'] r1']; [exact I | exact (proj2 Hs1)].
    + destruct r2 as [|[k2' w2'] r2']; [exact I | exact (proj2 Hs2)].
    + intro s. destruct (Nat.eq_dec s k1) as [-> | Hneq].
      * rewrite (lookup_cell_sorted_above_none k1 r1 k1 Hs1 ltac:(lia)),
                (lookup_cell_sorted_above_none k1 r2 k1 Hs2 ltac:(lia)); reflexivity.
      * specialize (Hlu s); simpl in Hlu.
        destruct (Nat.eqb k1 s) eqn:E; [apply Nat.eqb_eq in E; lia | exact Hlu].
Qed.

(** Canonical insertion-sort normalizer preserving exact first-match [lookup_cell]
    semantics on arbitrary (unsorted or duplicate-key) association lists. *)
Fixpoint insert_cell (k : nat) (w : SiteWord) (cs : Cells) : Cells :=
  match cs with
  | [] => [(k, w)]
  | (k0, w0) :: rest =>
      if Nat.ltb k k0 then (k, w) :: (k0, w0) :: rest
      else if Nat.eqb k k0 then (k, w) :: rest
      else (k0, w0) :: insert_cell k w rest
  end.

Definition normalize_cells (cs : Cells) : Cells :=
  fold_right (fun '(k, w) acc => insert_cell k w acc) [] cs.

Lemma insert_cell_sorted_above lb k w cs :
  (lb < k)%nat ->
  cells_sorted_above lb cs ->
  cells_sorted_above lb (insert_cell k w cs).
Proof.
  revert lb. induction cs as [|[k0 w0] rest IH]; intros lb Hlk Hs; simpl.
  - split; [exact Hlk | exact I].
  - destruct Hs as [Hlk0 Hrest].
    destruct (Nat.ltb k k0) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt. split; [exact Hlk | split; [exact Hlt | exact Hrest]].
    + apply Nat.ltb_ge in Hlt. destruct (Nat.eqb k k0) eqn:Heq.
      * apply Nat.eqb_eq in Heq; subst k0. split; [exact Hlk | exact Hrest].
      * apply Nat.eqb_neq in Heq. split; [exact Hlk0 | apply IH; [lia | exact Hrest]].
Qed.

Lemma insert_cell_sorted k w cs :
  cells_sorted cs -> cells_sorted (insert_cell k w cs).
Proof.
  induction cs as [|[k0 w0] rest IH]; intro Hs; simpl; [exact I|].
  destruct (Nat.ltb k k0) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. split; [exact Hlt | exact Hs].
  - apply Nat.ltb_ge in Hlt. destruct (Nat.eqb k k0) eqn:Heq.
    + apply Nat.eqb_eq in Heq; subst k0. exact Hs.
    + apply Nat.eqb_neq in Heq. apply insert_cell_sorted_above; [lia | exact Hs].
Qed.

Lemma normalize_cells_sorted cs : cells_sorted (normalize_cells cs).
Proof.
  induction cs as [|[k w] rest IH]; simpl; [exact I | apply insert_cell_sorted; exact IH].
Qed.

Lemma lookup_insert_cell s k w cs :
  lookup_cell s (insert_cell k w cs) =
  if Nat.eqb k s then Some w else lookup_cell s cs.
Proof.
  induction cs as [|[k0 w0] rest IH]; simpl; [reflexivity|].
  destruct (Nat.ltb k k0) eqn:Hlt; simpl; [reflexivity|].
  destruct (Nat.eqb k k0) eqn:Heq; simpl.
  - apply Nat.eqb_eq in Heq; subst k0. destruct (Nat.eqb k s); reflexivity.
  - destruct (Nat.eqb k0 s) eqn:Hk0s.
    + apply Nat.eqb_eq in Hk0s; subst k0.
      rewrite Heq. reflexivity.
    + exact IH.
Qed.

Theorem normalize_cells_lookup cs s :
  lookup_cell s (normalize_cells cs) = lookup_cell s cs.
Proof.
  induction cs as [|[k w] rest IH]; simpl; [reflexivity|].
  rewrite lookup_insert_cell, IH. reflexivity.
Qed.

Theorem normalize_cells_gamma cs env_val env_def :
  gamma_cells (normalize_cells cs) env_val env_def <->
  gamma_cells cs env_val env_def.
Proof.
  unfold gamma_cells. split; intros H s w Hlu; apply H;
    [rewrite normalize_cells_lookup; exact Hlu | rewrite <- normalize_cells_lookup; exact Hlu].
Qed.

Lemma normalize_cells_wf cs :
  cells_wf cs -> cells_wf (normalize_cells cs).
Proof.
  intros Hwf s w Hlu. rewrite normalize_cells_lookup in Hlu. exact (Hwf s w Hlu).
Qed.

Lemma normalize_cells_in_span_wf cs :
  cells_wf cs ->
  forall k w, In (k, w) (normalize_cells cs) -> span_wf (sw_span w).
Proof.
  intros Hwf k w Hin.
  apply (Hwf k w). rewrite <- normalize_cells_lookup.
  apply cells_sorted_in_lookup; [apply normalize_cells_sorted | exact Hin].
Qed.

Theorem normalize_cells_extensional c1 c2 :
  (forall s, lookup_cell s c1 = lookup_cell s c2) ->
  normalize_cells c1 = normalize_cells c2.
Proof.
  intro Hlu. apply cells_sorted_extensional;
    [apply normalize_cells_sorted | apply normalize_cells_sorted|].
  intro s. rewrite !normalize_cells_lookup. apply Hlu.
Qed.

Lemma widen_cells_preserves_sorted_above lb prior incoming tail_for th :
  cells_sorted_above lb prior ->
  cells_sorted_above lb (fst (widen_cells prior incoming tail_for th)).
Proof.
  revert lb. induction prior as [|[k word] rest IH]; intros lb Hs; simpl; [exact I|].
  destruct Hs as [Hlk Hrest].
  destruct (widen_cells rest incoming tail_for th) as [rest' ch] eqn:Hr; simpl in *.
  destruct (lookup_cell k incoming) as [other|]; simpl.
  - destruct (span_widen_with_tail _ _ _ _); simpl.
    + split; [exact Hlk | apply (IH k Hrest)].
    + apply (cells_sorted_above_weaken lb k _ ltac:(lia) (IH k Hrest)).
  - apply (cells_sorted_above_weaken lb k _ ltac:(lia) (IH k Hrest)).
Qed.

Lemma widen_cells_preserves_sorted prior incoming tail_for th :
  cells_sorted prior ->
  cells_sorted (fst (widen_cells prior incoming tail_for th)).
Proof.
  induction prior as [|[k word] rest IH]; intro Hs; simpl; [exact I|].
  destruct (widen_cells rest incoming tail_for th) as [rest' ch] eqn:Hr; simpl in *.
  assert (Hrest_s : cells_sorted rest)
    by (destruct rest as [|[k2 w2] r2]; [exact I | exact (proj2 Hs)]).
  destruct (lookup_cell k incoming) as [other|]; simpl.
  - destruct (span_widen_with_tail _ _ _ _); simpl.
    + pose proof (widen_cells_preserves_sorted_above k rest incoming tail_for th Hs) as H.
      rewrite Hr in H. exact H.
    + exact (IH Hrest_s).
  - exact (IH Hrest_s).
Qed.

Lemma widen_cells_preserves_span_wf prior incoming tail_for th :
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  (forall k w, In (k, w) prior -> span_wf (sw_span w)) ->
  cells_wf incoming ->
  forall k w, In (k, w) (fst (widen_cells prior incoming tail_for th)) -> span_wf (sw_span w).
Proof.
  intros Htail Hwfp Hwfi.
  induction prior as [|[k0 word] rest IH]; simpl; [intros k w []|].
  assert (Hwf0 : span_wf (sw_span word)) by (apply (Hwfp k0 word); left; reflexivity).
  assert (Hwf_rest : forall k w, In (k, w) rest -> span_wf (sw_span w))
    by (intros k w Hin; apply (Hwfp k w); right; exact Hin).
  destruct (widen_cells rest incoming tail_for th) as [rest' ch] eqn:Hr; simpl in *.
  destruct (lookup_cell k0 incoming) as [other|] eqn:Hinc; simpl; [|apply IH; exact Hwf_rest].
  destruct (span_widen_with_tail (sw_span word) (sw_span other)
              (tail_for (sw_span word) (sw_span other)) th) as [wider|] eqn:Hw; simpl;
    [|apply IH; exact Hwf_rest].
  intros k w [Heq | Htl].
  - injection Heq as <- <-; simpl.
    exact (proj1 (span_widen_encloses _ _ _ _ wider Hwf0 (Hwfi k0 other Hinc) (Htail _ _) Hw)).
  - exact (IH Hwf_rest k w Htl).
Qed.

Definition site_word_eqb (w1 w2 : SiteWord) : bool :=
  span_eqb (sw_span w1) (sw_span w2) && option_eqb_N (sw_def w1) (sw_def w2).

Lemma site_word_eqb_eq w1 w2 :
  site_word_eqb w1 w2 = true <-> w1 = w2.
Proof.
  destruct w1 as [s1 d1], w2 as [s2 d2].
  unfold site_word_eqb; simpl.
  rewrite Bool.andb_true_iff, span_eqb_eq, option_eqb_N_eq.
  split; [intros [-> ->]; reflexivity | intro H; injection H; auto].
Qed.

Fixpoint cells_eqb (c1 c2 : Cells) : bool :=
  match c1, c2 with
  | [], [] => true
  | (k1, w1) :: r1, (k2, w2) :: r2 =>
      Nat.eqb k1 k2 && site_word_eqb w1 w2 && cells_eqb r1 r2
  | _, _ => false
  end.

Lemma cells_eqb_eq c1 c2 :
  cells_eqb c1 c2 = true <-> c1 = c2.
Proof.
  revert c2; induction c1 as [|[k1 w1] r1 IH]; intros [|[k2 w2] r2]; simpl;
    try (split; [intro H; discriminate | intro H; discriminate]).
  - split; reflexivity.
  - rewrite !Bool.andb_true_iff, Nat.eqb_eq, site_word_eqb_eq, IH.
    split; [intros [[-> ->] ->]; reflexivity | intro H; injection H; auto].
Qed.

Definition CellIdentity := list (nat * option N).

Definition cell_identity (cs : Cells) : CellIdentity :=
  map (fun '(s, w) => (s, sw_def w)) cs.

Fixpoint cell_id_eqb (i1 i2 : CellIdentity) : bool :=
  match i1, i2 with
  | [], [] => true
  | (k1, d1) :: r1, (k2, d2) :: r2 =>
      Nat.eqb k1 k2 && option_eqb_N d1 d2 && cell_id_eqb r1 r2
  | _, _ => false
  end.

Lemma cell_id_eqb_eq i1 i2 :
  cell_id_eqb i1 i2 = true <-> i1 = i2.
Proof.
  revert i2; induction i1 as [|[k1 d1] r1 IH]; intros [|[k2 d2] r2]; simpl;
    try (split; [intro H; discriminate | intro H; discriminate]).
  - split; reflexivity.
  - rewrite !Bool.andb_true_iff, Nat.eqb_eq, option_eqb_N_eq, IH.
    split; [intros [[-> ->] ->]; reflexivity | intro H; injection H; auto].
Qed.

Fixpoint update_feedback
    (fb : list (CellIdentity * Cells)) (id : CellIdentity) (incoming : Cells)
    (tail_for : Span -> Span -> N) (th : list N)
    : option (list (CellIdentity * Cells) * bool) :=
  match fb with
  | [] => None
  | (id0, prior) :: rest =>
      if cell_id_eqb id0 id then
        let '(wider, ch) := widen_cells prior incoming tail_for th in
        Some ((id0, wider) :: rest, ch)
      else
        match update_feedback rest id incoming tail_for th with
        | None => None
        | Some (rest', ch) => Some ((id0, prior) :: rest', ch)
        end
  end.

Definition feedback_measure (fb : list (CellIdentity * Cells)) : N :=
  fold_right (fun '(_, c) acc => (cells_measure c + acc)%N) 0%N fb.

Record EdgeEntry : Type := mkEdgeEntry {
  ee_is_feedback : bool;
  ee_hits : nat;
  ee_ordinary : list Cells;
  ee_feedback : list (CellIdentity * Cells);
  ee_widened : option Cells;
}.

Definition empty_edge_entry (is_feedback : bool) : EdgeEntry :=
  mkEdgeEntry is_feedback 0 [] [] None.

Definition CellsCanonicalWf (cs : Cells) : Prop :=
  cells_sorted cs /\ (forall k w, In (k, w) cs -> span_wf (sw_span w)).

Definition EdgeInv (ent : EdgeEntry) : Prop :=
  (forall cs, In cs (ee_ordinary ent) -> CellsCanonicalWf cs) /\
  (forall id cs, In (id, cs) (ee_feedback ent) -> CellsCanonicalWf cs) /\
  (forall cs, ee_widened ent = Some cs -> CellsCanonicalWf cs).

Lemma empty_edge_entry_inv is_fb : EdgeInv (empty_edge_entry is_fb).
Proof. unfold EdgeInv; simpl. split; [intros c H; contradiction|].
  split; [intros id c H; contradiction | intros c H; discriminate]. Qed.

Definition edge_covers (ent : EdgeEntry) (env_val : nat -> N) (env_def : nat -> option N) : Prop :=
  (exists cs, In cs (ee_ordinary ent) /\ gamma_cells cs env_val env_def) \/
  (exists id cs, In (id, cs) (ee_feedback ent) /\ gamma_cells cs env_val env_def) \/
  (exists cs, ee_widened ent = Some cs /\ gamma_cells cs env_val env_def).

(** Exact per-edge arrival handler matching [src/whole_model/inference/sites.rs:72, 780-843]:
    normalizes every incoming [Cells] to canonical strictly-ascending [BTreeMap]
    order via [normalize_cells] (eliminating permutation and duplicate-key
    discrepancies), then dispatches across the exact 3 Rust branches:
    1. Once [ee_hits >= MAX_EXACT_PER_EDGE] (after eight distinct entries,
       even a duplicate arrival enters widened mode): initialize [ee_widened] or widen
       in place via [widen_cells] (lines 780-808);
    2. Else if [ee_is_feedback = true] ([edge.source >= pc]): key by canonical
       [cell_identity incoming]; vacant inserts and increments [ee_hits],
       occupied widens in place WITHOUT incrementing [ee_hits] (lines 809-836);
    3. Else (ordinary edge): deduplicate via [cells_eqb]; duplicate arrivals
       return [changed = false] WITHOUT incrementing [ee_hits], while distinct
       arrivals insert and increment [ee_hits] (lines 837-843). *)
Definition edge_record_arrival
    (ent : EdgeEntry) (incoming_raw : Cells)
    (tail_for : Span -> Span -> N) (th : list N) : EdgeEntry * bool :=
  let incoming := normalize_cells incoming_raw in
  if Nat.leb MAX_EXACT_PER_EDGE (ee_hits ent) then
    match ee_widened ent with
    | None =>
        (mkEdgeEntry (ee_is_feedback ent) (ee_hits ent) (ee_ordinary ent)
           (ee_feedback ent) (Some incoming), true)
    | Some prior =>
        let '(wider, ch) := widen_cells prior incoming tail_for th in
        (mkEdgeEntry (ee_is_feedback ent) (ee_hits ent) (ee_ordinary ent)
           (ee_feedback ent) (Some wider), ch)
    end
  else if ee_is_feedback ent then
    let id := cell_identity incoming in
    match update_feedback (ee_feedback ent) id incoming tail_for th with
    | None =>
        (mkEdgeEntry true (S (ee_hits ent)) (ee_ordinary ent)
           ((id, incoming) :: ee_feedback ent) (ee_widened ent), true)
    | Some (fb', ch) =>
        (mkEdgeEntry true (ee_hits ent) (ee_ordinary ent) fb' (ee_widened ent), ch)
    end
  else
    if existsb (cells_eqb incoming) (ee_ordinary ent) then
      (ent, false)
    else
      (mkEdgeEntry false (S (ee_hits ent)) (incoming :: ee_ordinary ent)
         (ee_feedback ent) (ee_widened ent), true).

Theorem edge_arrival_extensional ent a b tail_for th :
  (forall k, lookup_cell k a = lookup_cell k b) ->
  edge_record_arrival ent a tail_for th = edge_record_arrival ent b tail_for th.
Proof.
  intro H. unfold edge_record_arrival. rewrite (normalize_cells_extensional a b H).
  reflexivity.
Qed.

Lemma update_feedback_unchanged fb id incoming tail_for th fb' :
  update_feedback fb id incoming tail_for th = Some (fb', false) -> fb' = fb.
Proof.
  revert fb'. induction fb as [|[k c] rest IH]; intros fb' H; simpl in H;
    [discriminate|].
  destruct (cell_id_eqb k id).
  - destruct (widen_cells c incoming tail_for th) as [w ch] eqn:Hw.
    injection H as <- Hch. subst ch. pose proof
      (widen_cells_changed_false_exact c incoming tail_for th) as E.
    rewrite Hw in E. specialize (E eq_refl). cbn [fst] in E. now subst w.
  - destruct (update_feedback rest id incoming tail_for th) as [[r ch]|];
      [|discriminate].
    injection H as <- Hch. subst ch. rewrite (IH r eq_refl). reflexivity.
Qed.

Theorem edge_arrival_unchanged ent incoming tail_for th :
  snd (edge_record_arrival ent incoming tail_for th) = false ->
  fst (edge_record_arrival ent incoming tail_for th) = ent.
Proof.
  destruct ent as [fb n seen cache prior].
  unfold edge_record_arrival. cbn [ee_hits ee_widened ee_feedback ee_is_feedback ee_ordinary].
  set (c := normalize_cells incoming).
  destruct (Nat.leb MAX_EXACT_PER_EDGE n).
  - destruct prior as [p|]; [|discriminate].
    destruct (widen_cells p c tail_for th) as [w ch] eqn:Hw.
    cbn [fst snd]. intro H. subst ch.
    pose proof (widen_cells_changed_false_exact p c tail_for th) as E.
    rewrite Hw in E. specialize (E eq_refl). cbn [fst] in E. now subst w.
  - destruct fb.
    + destruct (update_feedback cache (cell_identity c) c tail_for th)
        as [[updated ch]|] eqn:Hu; [|discriminate].
      cbn [fst snd]. intro H. subst ch.
      rewrite (update_feedback_unchanged _ _ _ _ _ _ Hu). reflexivity.
    + destruct (existsb _ _); [reflexivity|discriminate].
Qed.

Lemma update_feedback_preserves_inv fb id incoming tail_for th fb' ch :
  (forall id0 prior, In (id0, prior) fb -> CellsCanonicalWf prior) ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  cells_wf incoming ->
  update_feedback fb id incoming tail_for th = Some (fb', ch) ->
  forall id0 cs, In (id0, cs) fb' -> CellsCanonicalWf cs.
Proof.
  intros Hwf Htail Hwfi. revert fb' ch.
  induction fb as [|[id1 prior] rest IH]; intros fb' ch Hupd; simpl in Hupd; [discriminate|].
  assert (Hwf1 : CellsCanonicalWf prior) by (apply (Hwf id1 prior); left; reflexivity).
  assert (Hwf_rest : forall id2 p2, In (id2, p2) rest -> CellsCanonicalWf p2)
    by (intros id2 p2 Hin; apply (Hwf id2 p2); right; exact Hin).
  destruct (cell_id_eqb id1 id) eqn:Hid.
  - destruct (widen_cells prior incoming tail_for th) as [wider ch0] eqn:Hwc.
    injection Hupd as <- <-.
    intros id0 cs [Heq | Htl].
    + injection Heq as <- <-.
      destruct Hwf1 as [Hs1 Hw1].
      split; replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
      * apply widen_cells_preserves_sorted; exact Hs1.
      * apply widen_cells_preserves_span_wf; assumption.
    + exact (Hwf_rest id0 cs Htl).
  - destruct (update_feedback rest id incoming tail_for th) as [[rest' ch0]|] eqn:Hrec; [|discriminate].
    injection Hupd as <- <-.
    intros id0 cs [Heq | Htl].
    + injection Heq as <- <-; exact Hwf1.
    + exact (IH Hwf_rest rest' ch0 eq_refl id0 cs Htl).
Qed.

Theorem edge_record_arrival_preserves_inv ent incoming_raw tail_for th :
  EdgeInv ent ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  cells_wf incoming_raw ->
  EdgeInv (fst (edge_record_arrival ent incoming_raw tail_for th)).
Proof.
  intros (Hord & Hfb & Hwid) Htail Hwfi.
  set (incoming := normalize_cells incoming_raw).
  assert (Hinc_cwf : CellsCanonicalWf incoming)
    by (split; [apply normalize_cells_sorted | apply normalize_cells_in_span_wf; exact Hwfi]).
  assert (Hinc_wf : cells_wf incoming) by (apply normalize_cells_wf; exact Hwfi).
  unfold edge_record_arrival; fold incoming.
  destruct (Nat.leb MAX_EXACT_PER_EDGE (ee_hits ent)); simpl.
  - destruct (ee_widened ent) as [prior|] eqn:Hw; simpl.
    + destruct (widen_cells prior incoming tail_for th) as [wider ch] eqn:Hwc; simpl.
      split; [|split]; [exact Hord | exact Hfb|].
      intros cs Heq; injection Heq as <-.
      destruct (Hwid prior eq_refl) as [Hsp Hwfp].
      split; replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
      * apply widen_cells_preserves_sorted; exact Hsp.
      * apply widen_cells_preserves_span_wf; assumption.
    + split; [|split]; [exact Hord | exact Hfb|].
      intros cs Heq; injection Heq as <-; exact Hinc_cwf.
  - destruct (ee_is_feedback ent).
    + destruct (update_feedback (ee_feedback ent) (cell_identity incoming) incoming tail_for th)
        as [[fb' ch]|] eqn:Hupd; simpl.
      * split; [|split]; [exact Hord | eapply update_feedback_preserves_inv; eauto | exact Hwid].
      * split; [|split]; [exact Hord | | exact Hwid].
        intros id0 cs [Heq | Htl]; [injection Heq as <- <-; exact Hinc_cwf | exact (Hfb id0 cs Htl)].
    + destruct (existsb (cells_eqb incoming) (ee_ordinary ent)); simpl.
      * split; [|split]; assumption.
      * split; [|split]; [|exact Hfb | exact Hwid].
        intros cs [<- | Htl]; [exact Hinc_cwf | exact (Hord cs Htl)].
Qed.

Lemma update_feedback_covers fb id incoming tail_for th fb' ch env_val env_def :
  (forall id0 prior, In (id0, prior) fb -> CellsCanonicalWf prior) ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  cells_wf incoming ->
  update_feedback fb id incoming tail_for th = Some (fb', ch) ->
  ((exists id0 cs, In (id0, cs) fb /\ gamma_cells cs env_val env_def) \/
   gamma_cells incoming env_val env_def) ->
  exists id0 cs, In (id0, cs) fb' /\ gamma_cells cs env_val env_def.
Proof.
  intros Hwf Htail Hwfi. revert fb' ch.
  induction fb as [|[id0 prior] rest IH]; intros fb' ch Hupd Hcov; simpl in Hupd; [discriminate|].
  assert (Hwf0 : CellsCanonicalWf prior) by (apply (Hwf id0 prior); left; reflexivity).
  assert (Hwf_rest : forall id1 p1, In (id1, p1) rest -> CellsCanonicalWf p1)
    by (intros id1 p1 Hin; apply (Hwf id1 p1); right; exact Hin).
  destruct (cell_id_eqb id0 id) eqn:Hid.
  - destruct (widen_cells prior incoming tail_for th) as [wider ch0] eqn:Hwc.
    injection Hupd as <- <-.
    destruct Hcov as [(id1 & cs & [Hhd | Htl] & Hg) | Hinc].
    + injection Hhd as <- <-. exists id0, wider. split; [left; reflexivity|].
      replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
      destruct Hwf0 as [Hs Hwfp].
      eapply widen_cells_overapproximates; [apply cells_sorted_implies_nodup; exact Hs | exact Htail | exact Hwfp | exact Hwfi | left; exact Hg].
    + exists id1, cs. split; [right; exact Htl | exact Hg].
    + exists id0, wider. split; [left; reflexivity|].
      replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
      destruct Hwf0 as [Hs Hwfp].
      eapply widen_cells_overapproximates; [apply cells_sorted_implies_nodup; exact Hs | exact Htail | exact Hwfp | exact Hwfi | right; exact Hinc].
  - destruct (update_feedback rest id incoming tail_for th) as [[rest' ch0]|] eqn:Hrec; [|discriminate].
    injection Hupd as <- <-.
    destruct Hcov as [(id1 & cs & [Hhd | Htl] & Hg) | Hinc].
    + injection Hhd as <- <-. exists id0, prior. split; [left; reflexivity | exact Hg].
    + destruct (IH Hwf_rest rest' ch0 eq_refl (or_introl (ex_intro _ id1 (ex_intro _ cs (conj Htl Hg)))))
        as (id2 & cs2 & Hin2 & Hg2).
      exists id2, cs2. split; [right; exact Hin2 | exact Hg2].
    + destruct (IH Hwf_rest rest' ch0 eq_refl (or_intror Hinc)) as (id2 & cs2 & Hin2 & Hg2).
      exists id2, cs2. split; [right; exact Hin2 | exact Hg2].
Qed.

Lemma update_feedback_measure_decreases fb id incoming tail_for th fb' :
  (forall id0 prior, In (id0, prior) fb -> CellsCanonicalWf prior) ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  cells_wf incoming ->
  update_feedback fb id incoming tail_for th = Some (fb', true) ->
  (feedback_measure fb' < feedback_measure fb)%N.
Proof.
  intros Hwf Htail Hwfi. revert fb'.
  induction fb as [|[id0 prior] rest IH]; intros fb' Hupd; simpl in Hupd; [discriminate|].
  assert (Hwf0 : CellsCanonicalWf prior) by (apply (Hwf id0 prior); left; reflexivity).
  assert (Hwf_rest : forall id1 p1, In (id1, p1) rest -> CellsCanonicalWf p1)
    by (intros id1 p1 Hin; apply (Hwf id1 p1); right; exact Hin).
  destruct (cell_id_eqb id0 id) eqn:Hid.
  - destruct (widen_cells prior incoming tail_for th) as [wider ch0] eqn:Hwc.
    injection Hupd as <- Hch0; subst ch0.
    unfold feedback_measure; simpl.
    assert (Hdec : (cells_measure wider < cells_measure prior)%N).
    { replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
      apply widen_cells_measure_decreases; [exact Htail | exact (proj2 Hwf0) | exact Hwfi | rewrite Hwc; reflexivity]. }
    lia.
  - destruct (update_feedback rest id incoming tail_for th) as [[rest' ch0]|] eqn:Hrec; [|discriminate].
    injection Hupd as <- Hch0; subst ch0.
    specialize (IH Hwf_rest rest' eq_refl).
    unfold feedback_measure in *; simpl in *. lia.
Qed.

(** Theorem 3.5b (Per-Edge Sound Coverage Under [EdgeInv] for Arbitrary [cells_wf] Inputs):
    Every concrete state [(env_val, env_def)] covered before the arrival OR
    satisfying [incoming_raw] (even if unsorted or with duplicate keys) remains
    covered after [edge_record_arrival]. *)
Theorem edge_record_arrival_covers ent incoming_raw tail_for th env_val env_def :
  EdgeInv ent ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  cells_wf incoming_raw ->
  (edge_covers ent env_val env_def \/ gamma_cells incoming_raw env_val env_def) ->
  edge_covers (fst (edge_record_arrival ent incoming_raw tail_for th)) env_val env_def.
Proof.
  intros (_ & Hwf_fb & Hwf_w) Htail Hwf_i Hcov.
  set (incoming := normalize_cells incoming_raw).
  assert (Hinc_wf : cells_wf incoming) by (apply normalize_cells_wf; exact Hwf_i).
  assert (Hcov' : edge_covers ent env_val env_def \/ gamma_cells incoming env_val env_def).
  { destruct Hcov as [He | Hi]; [left; exact He | right; apply normalize_cells_gamma; exact Hi]. }
  unfold edge_record_arrival; fold incoming.
  destruct (Nat.leb MAX_EXACT_PER_EDGE (ee_hits ent)) eqn:Hge; simpl.
  - (* Widened mode (9th+ qualifying arrival) *)
    destruct (ee_widened ent) as [prior|] eqn:Hw; simpl.
    + destruct (Hwf_w prior eq_refl) as [Hs Hwfp].
      destruct (widen_cells prior incoming tail_for th) as [wider ch] eqn:Hwc; simpl.
      destruct Hcov' as [[(cs & Hin & Hg) | [(id & cs & Hin & Hg) | (cs & Hweq & Hg)]] | Hinc].
      * left; exists cs; split; assumption.
      * right; left; exists id, cs; split; assumption.
      * rewrite Hw in Hweq; injection Hweq as <-. right; right; exists wider; split; [reflexivity|].
        replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
        eapply widen_cells_overapproximates; [apply cells_sorted_implies_nodup; exact Hs | exact Htail | exact Hwfp | exact Hinc_wf | left; exact Hg].
      * right; right; exists wider; split; [reflexivity|].
        replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
        eapply widen_cells_overapproximates; [apply cells_sorted_implies_nodup; exact Hs | exact Htail | exact Hwfp | exact Hinc_wf | right; exact Hinc].
    + destruct Hcov' as [[(cs & Hin & Hg) | [(id & cs & Hin & Hg) | (cs & Hweq & _)]] | Hinc].
      * left; exists cs; split; assumption.
      * right; left; exists id, cs; split; assumption.
      * rewrite Hw in Hweq; discriminate.
      * right; right; exists incoming; split; [reflexivity | exact Hinc].
  - destruct (ee_is_feedback ent) eqn:Hfb.
    + (* Feedback edge *)
      destruct (update_feedback (ee_feedback ent) (cell_identity incoming) incoming tail_for th)
        as [[fb' ch]|] eqn:Hupd; simpl.
      * destruct Hcov' as [[(cs & Hin & Hg) | [(id & cs & Hin & Hg) | (cs & Hweq & Hg)]] | Hinc].
        -- left; exists cs; split; assumption.
        -- right; left; eapply update_feedback_covers; eauto.
        -- right; right; exists cs; split; assumption.
        -- right; left; eapply update_feedback_covers; eauto.
      * destruct Hcov' as [[(cs & Hin & Hg) | [(id & cs & Hin & Hg) | (cs & Hweq & Hg)]] | Hinc].
        -- left; exists cs; split; assumption.
        -- right; left; exists id, cs; split; [right; exact Hin | exact Hg].
        -- right; right; exists cs; split; assumption.
        -- right; left; exists (cell_identity incoming), incoming; split; [left; reflexivity | exact Hinc].
    + (* Ordinary edge with canonical deduplication *)
      destruct (existsb (cells_eqb incoming) (ee_ordinary ent)) eqn:Hdup; simpl.
      * destruct Hcov' as [Hold | Hinc]; [exact Hold|].
        apply existsb_exists in Hdup as (cs & Hin & Heqb).
        apply cells_eqb_eq in Heqb; subst cs.
        left; exists incoming; split; [exact Hin | exact Hinc].
      * destruct Hcov' as [[(cs & Hin & Hg) | [(id & cs & Hin & Hg) | (cs & Hweq & Hg)]] | Hinc].
        -- left; exists cs; split; [right; exact Hin | exact Hg].
        -- right; left; exists id, cs; split; assumption.
        -- right; right; exists cs; split; assumption.
        -- left; exists incoming; split; [left; reflexivity | exact Hinc].
Qed.

(** 4-component lexicographic well-founded measure
    [(exact_budget_rem, feedback_measure, widened_uninit, widened_measure)]
    proving finite per-edge termination of [edge_record_arrival] across all 3
    Rust branches (ordinary dedup, feedback identity widening, and 8->9 widening). *)
Definition edge_lex_lt (e1 e2 : EdgeEntry) : Prop :=
  ((MAX_EXACT_PER_EDGE - ee_hits e1 < MAX_EXACT_PER_EDGE - ee_hits e2)%nat) \/
  ((MAX_EXACT_PER_EDGE - ee_hits e1 = MAX_EXACT_PER_EDGE - ee_hits e2)%nat /\
   (feedback_measure (ee_feedback e1) < feedback_measure (ee_feedback e2))%N) \/
  ((MAX_EXACT_PER_EDGE - ee_hits e1 = MAX_EXACT_PER_EDGE - ee_hits e2)%nat /\
   feedback_measure (ee_feedback e1) = feedback_measure (ee_feedback e2) /\
   ee_widened e2 = None /\ exists c1, ee_widened e1 = Some c1) \/
  ((MAX_EXACT_PER_EDGE - ee_hits e1 = MAX_EXACT_PER_EDGE - ee_hits e2)%nat /\
   feedback_measure (ee_feedback e1) = feedback_measure (ee_feedback e2) /\
   exists c1 c2, ee_widened e1 = Some c1 /\ ee_widened e2 = Some c2 /\
                 (cells_measure c1 < cells_measure c2)%N).

(** Lexicographic descent is well founded even when inserting a new
    feedback entry increases the lower-priority measures. *)
Theorem edge_lex_well_founded : well_founded edge_lex_lt.
Proof.
  intro e. remember (MAX_EXACT_PER_EDGE - ee_hits e)%nat as n eqn:Hn.
  revert e Hn. induction n as [n IHn] using (well_founded_induction lt_wf).
  intros e Hn. remember (feedback_measure (ee_feedback e)) as m eqn:Hm.
  revert e Hn Hm. induction m as [m IHm] using (well_founded_induction N.lt_wf_0).
  intros e Hn Hm.
  remember (ee_widened e) as last eqn:Hl.
  revert e Hn Hm Hl.
  assert (Hsome : forall c e, n = (MAX_EXACT_PER_EDGE - ee_hits e)%nat ->
    m = feedback_measure (ee_feedback e) -> Some c = ee_widened e ->
    Acc edge_lex_lt e).
  { intro c. remember (cells_measure c) as size eqn:Hs.
    revert c Hs. induction size as [size IH] using (well_founded_induction N.lt_wf_0).
    intros c Hs e Hn Hm Hl. constructor. intros y Hy.
    destruct Hy as [H | [[H E] | [(H & E & Z & _) | (H & E & a & b & Ha & Hb & L)]]].
    - eapply IHn; [rewrite Hn; exact H|reflexivity].
    - eapply IHm; [rewrite Hm; exact E|congruence|reflexivity].
    - congruence.
    - rewrite <- Hl in Hb. injection Hb as <-.
      apply (IH (cells_measure a) ltac:(rewrite Hs; exact L) a eq_refl y); congruence. }
  destruct last as [c|]; [apply Hsome|].
  intros e Hn Hm Hl. constructor. intros y Hy.
  destruct Hy as [H | [[H E] | [(H & E & _ & a & Ha) | (H & E & a & b & Ha & Hb & L)]]].
  - eapply IHn; [rewrite Hn; exact H|reflexivity].
  - eapply IHm; [rewrite Hm; exact E|congruence|reflexivity].
  - apply (Hsome a); congruence.
  - congruence.
Qed.

Theorem edge_record_arrival_terminates_step ent incoming_raw tail_for th :
  EdgeInv ent ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  cells_wf incoming_raw ->
  snd (edge_record_arrival ent incoming_raw tail_for th) = true ->
  edge_lex_lt (fst (edge_record_arrival ent incoming_raw tail_for th)) ent.
Proof.
  intros (_ & Hwf_fb & Hwf_w) Htail Hwf_i Hch.
  set (incoming := normalize_cells incoming_raw) in *.
  assert (Hinc_wf : cells_wf incoming) by (apply normalize_cells_wf; exact Hwf_i).
  unfold edge_record_arrival in Hch |- *; fold incoming in Hch |- *.
  destruct (Nat.leb MAX_EXACT_PER_EDGE (ee_hits ent)) eqn:Hge; cbn [fst snd] in *.
  - destruct (ee_widened ent) as [prior|] eqn:Hw; cbn [fst snd] in *.
    + destruct (widen_cells prior incoming tail_for th) as [wider ch] eqn:Hwc; cbn [fst snd] in *.
      subst ch. right; right; right. split; [reflexivity | split; [reflexivity|]].
      exists wider, prior. split; [reflexivity | split; [exact Hw|]].
      replace wider with (fst (widen_cells prior incoming tail_for th)) by (rewrite Hwc; reflexivity).
      apply widen_cells_measure_decreases; try assumption.
      * exact (proj2 (Hwf_w prior eq_refl)).
      * rewrite Hwc; reflexivity.
    + right; right; left.
      split; [reflexivity | split; [reflexivity | split; [exact Hw | exists incoming; reflexivity]]].
  - apply Nat.leb_gt in Hge.
    destruct (ee_is_feedback ent) eqn:Hfb.
    + destruct (update_feedback (ee_feedback ent) (cell_identity incoming) incoming tail_for th)
        as [[fb' ch]|] eqn:Hupd; cbn [fst snd] in *.
      * subst ch. right; left. split; [reflexivity|].
        eapply update_feedback_measure_decreases; eauto.
      * left; cbn [ee_hits]; unfold MAX_EXACT_PER_EDGE in *; lia.
    + destruct (existsb (cells_eqb incoming) (ee_ordinary ent)) eqn:Hdup; cbn [fst snd] in *; [discriminate|].
      left; cbn [ee_hits]; unfold MAX_EXACT_PER_EDGE in *; lia.
Qed.

Fixpoint run_edge_arrivals (ent : EdgeEntry) (xs : list Cells)
    (tail_for : Span -> Span -> N) (th : list N) : EdgeEntry :=
  match xs with
  | [] => ent
  | c :: rest => run_edge_arrivals (fst (edge_record_arrival ent c tail_for th)) rest tail_for th
  end.

(** Theorem 3.5c (Multi-Arrival Sequence Soundness & Invariant Preservation — Closing R4-B2):
    Starting from any canonical [EdgeInv] entry (including [empty_edge_entry]),
    recording ANY sequence of [cells_wf] arrivals (regardless of key ordering
    or duplicate keys) preserves [EdgeInv] and covers every concrete state
    covered initially OR by any arrival in the sequence. *)
Theorem run_edge_arrivals_sound_and_preserves_inv ent xs tail_for th :
  EdgeInv ent ->
  (forall s1 s2, (tail_for s1 s2 <= U128_MAX)%N) ->
  (forall c, In c xs -> cells_wf c) ->
  EdgeInv (run_edge_arrivals ent xs tail_for th) /\
  forall env_val env_def,
    (edge_covers ent env_val env_def \/
     exists c, In c xs /\ gamma_cells c env_val env_def) ->
    edge_covers (run_edge_arrivals ent xs tail_for th) env_val env_def.
Proof.
  revert ent. induction xs as [|c rest IH]; intros ent Hinv Htail Hwfs; simpl.
  - split; [exact Hinv|]. intros env_val env_def [Hc | (c0 & [] & _)]; exact Hc.
  - assert (Hwfc : cells_wf c) by (apply Hwfs; left; reflexivity).
    assert (Hinv1 : EdgeInv (fst (edge_record_arrival ent c tail_for th)))
      by (apply edge_record_arrival_preserves_inv; assumption).
    destruct (IH _ Hinv1 Htail (fun c0 Hin => Hwfs c0 (or_intror Hin))) as [Hinv_end Hcov_end].
    split; [exact Hinv_end|].
    intros env_val env_def [Hent | (c0 & [<- | Htl] & Hgc)].
    + apply Hcov_end. left. apply edge_record_arrival_covers; [exact Hinv | exact Htail | exact Hwfc | left; exact Hent].
    + apply Hcov_end. left. apply edge_record_arrival_covers; [exact Hinv | exact Htail | exact Hwfc | right; exact Hgc].
    + apply Hcov_end. right. exists c0; split; assumption.
Qed.

(** An occupied feedback entry may lose cells while widening. Its original
    identity is still the key, just as in the Rust feedback map. *)
Lemma update_feedback_keys fb id c tail_for th :
  match update_feedback fb id c tail_for th with
  | None => ~ In id (map fst fb)
  | Some (fb', _) => map fst fb' = map fst fb
  end.
Proof.
  induction fb as [|[key prior] rest IH]; simpl; [tauto|].
  destruct (cell_id_eqb key id) eqn:E.
  - destruct (widen_cells prior c tail_for th). reflexivity.
  - destruct (update_feedback rest id c tail_for th) as [[updated ch]|].
    + simpl. now rewrite IH.
    + intros [H|H]; [apply cell_id_eqb_eq in H; congruence | contradiction].
Qed.

Definition edge_budget_ok (e : EdgeEntry) : Prop :=
  NoDup (ee_ordinary e) /\
  NoDup (map fst (ee_feedback e)) /\
  ee_hits e = length (ee_ordinary e) + length (map fst (ee_feedback e)) /\
  ee_hits e <= MAX_EXACT_PER_EDGE.

Lemma edge_budget_step e c tail_for th :
  edge_budget_ok e ->
  edge_budget_ok (fst (edge_record_arrival e c tail_for th)).
Proof.
  destruct e as [fb n seen cache prior].
  unfold edge_budget_ok, edge_record_arrival.
  cbn [ee_hits ee_ordinary ee_feedback ee_is_feedback ee_widened].
  intros (Hs & Hc & Hn & Hbound).
  destruct (Nat.leb MAX_EXACT_PER_EDGE n) eqn:E.
  - destruct prior as [p|].
    + destruct (widen_cells p _ _ _). repeat split; assumption.
    + repeat split; assumption.
  - apply Nat.leb_gt in E. set (cs := normalize_cells c).
    destruct fb.
    + pose proof (update_feedback_keys cache (cell_identity cs) cs tail_for th) as Hkeys.
      destruct (update_feedback cache (cell_identity cs) cs tail_for th)
        as [[updated ch]|].
      * cbn [fst ee_hits ee_ordinary ee_feedback]. rewrite Hkeys. auto.
      * cbn [fst map length ee_hits ee_ordinary ee_feedback].
        split; [assumption|]. split; [constructor; assumption|]. split; lia.
    + destruct (existsb (cells_eqb cs) seen) eqn:D; [auto|].
      cbn [fst length ee_hits ee_ordinary ee_feedback].
      split.
      * constructor; [|assumption]. intro Hin.
        assert (existsb (cells_eqb cs) seen = true).
        { apply existsb_exists. exists cs. split; [assumption|apply cells_eqb_eq; reflexivity]. }
        congruence.
      * split; [assumption|]. split; lia.
Qed.

Theorem edge_budget_counts_distinct_entries fb xs tail_for th :
  edge_budget_ok (run_edge_arrivals (empty_edge_entry fb) xs tail_for th).
Proof.
  assert (H : edge_budget_ok (empty_edge_entry fb)).
  { unfold edge_budget_ok; simpl. repeat split; try apply NoDup_nil; apply Nat.le_0_l. }
  generalize (empty_edge_entry fb) H.
  induction xs as [|c rest IH]; intros e He; simpl; [assumption|].
  apply IH. apply edge_budget_step. assumption.
Qed.

(** Permanent regression probes (closing Round-3 B4, Round-4 R4-B2 & protecting MAX_EXACT_PER_EDGE = 8): *)
Lemma edge_ordinary_dedup_9_identical :
  let e9 := run_edge_arrivals (empty_edge_entry false)
              [[]; []; []; []; []; []; []; []; []] (fun _ _ => 0%N) [] in
  ee_hits e9 = 1%nat /\ ee_widened e9 = None /\
  snd (edge_record_arrival e9 [] (fun _ _ => 0%N) []) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Lemma edge_ordinary_8_distinct_exact_9th_widens :
  let mkc (k : N) : Cells := [(0%nat, mkSiteWord (mkSpan k k 64%N) None)] in
  let xs8 := [mkc 0%N; mkc 1%N; mkc 2%N; mkc 3%N; mkc 4%N; mkc 5%N; mkc 6%N; mkc 7%N] in
  let e8 := run_edge_arrivals (empty_edge_entry false) xs8 (fun _ _ => 0%N) [] in
  let e9 := fst (edge_record_arrival e8 (mkc 8%N) (fun _ _ => 0%N) []) in
  ee_hits e8 = 8%nat /\ ee_widened e8 = None /\
  ee_hits e9 = 8%nat /\ ee_widened e9 = Some (mkc 8%N).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Lemma edge_feedback_same_identity_widens_no_hit_inc :
  let c0 : Cells := [(0%nat, mkSiteWord (mkSpan 1%N 1%N 64%N) None)] in
  let c1 : Cells := [(0%nat, mkSiteWord (mkSpan 2%N 2%N 64%N) None)] in
  let c2 : Cells := [(1%nat, mkSiteWord (mkSpan 5%N 5%N 64%N) None)] in
  let e1 := fst (edge_record_arrival (empty_edge_entry true) c0 (fun _ _ => 2%N) []) in
  let e2 := fst (edge_record_arrival e1 c1 (fun _ _ => 2%N) []) in
  let e3 := fst (edge_record_arrival e2 c2 (fun _ _ => 2%N) []) in
  ee_hits e1 = 1%nat /\ ee_hits e2 = 1%nat /\ ee_hits e3 = 2%nat /\ ee_widened e3 = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** Regression Probe (Closing Round-4 R4-B2 — Permutation Invariance on Ordinary & Feedback Edges):
    [a = [(0, w); (1, w)]] and [b = [(1, w); (0, w)]] collapse to 1 hit on BOTH
    ordinary and feedback edges, matching Rust's [BTreeMap<Cell, Word>]. *)
Lemma edge_permutation_invariant_ordinary_and_feedback :
  let w := mkSiteWord (mkSpan 1%N 1%N 64%N) None in
  let a : Cells := [(0%nat, w); (1%nat, w)] in
  let b : Cells := [(1%nat, w); (0%nat, w)] in
  let eo := run_edge_arrivals (empty_edge_entry false) [a; b] (fun _ _ => 1%N) [] in
  let ef := run_edge_arrivals (empty_edge_entry true) [a; b] (fun _ _ => 1%N) [] in
  ee_hits eo = 1%nat /\ ee_hits ef = 1%nat.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** A shadowed 32-bit word must not replace the visible 64-bit word
    during widening. The width mismatch discards the cell entirely. *)
Lemma edge_duplicate_keys_sequence_preserves_coverage :
  let a := mkSiteWord (mkSpan 1 1 64) None in
  let b := mkSiteWord (mkSpan 2 2 32) None in
  let xs : list Cells := [[(0,a); (0,b)]; [(0,b); (0,b)]] in
  let ent := run_edge_arrivals (empty_edge_entry true) xs (fun _ _ => 0%N) [] in
  ee_hits ent = 1 /\
  forall v d, edge_covers ent v d.
Proof.
  intros a b xs ent. split; [reflexivity|].
  intros v d. right; left. exists (cell_identity [(0,a)]), [].
  split; [left; reflexivity | intros k w H; discriminate].
Qed.

(** ** 4. Exact Dynamic Migration / Indirect-Jump Validation ([history.rs:28-35, 64-111], Closing B6) *)

Inductive BranchArm : Type := ArmTaken | ArmFallthrough | ArmJump.

Definition arm_taken (a : BranchArm) : option bool :=
  match a with
  | ArmTaken => Some true
  | ArmFallthrough => Some false
  | ArmJump => None
  end.

Record CfgEdge : Type := mkCfgEdge {
  edge_source : N;
  edge_arm : BranchArm;
  edge_target : option N;
}.

Record FactorInfo : Type := mkFactorInfo {
  fi_pc : N;
}.

Record NativeExitInfo : Type := mkNativeExitInfo {
  nei_fault : option N;
  nei_disposition : option N;
  nei_taken : option bool;
  nei_target : option N;
}.

(** Models BOTH [step.factor] and [step.relation] independently so that
    half-present [(Some _, None)] / [(None, Some _)] are rejected, matching
    [src/whole_model/inference/history.rs:70-104]. *)
Record MigrationStepInfo : Type := mkMigStep {
  ms_factor : option FactorInfo;
  ms_relation : option NativeExitInfo;
  ms_post_xdp_pc : option N;
  ms_direction : option bool;
}.

(** Exact validator matching [src/whole_model/inference/history.rs:28-35, 70-110]:
    1. Top-level resolved edge target [edge_target edge = Some target] (lines 28-35);
    2. Membership [In edge migration_edges] (line 105);
    3. Exact 2-case match on [(ms_factor, ms_relation)] rejecting mismatches (lines 70-104). *)
Definition valid_migration_step
    (migration_edges : list CfgEdge)
    (edge : CfgEdge) (target : N) (step : MigrationStepInfo) : Prop :=
  edge_target edge = Some target /\
  In edge migration_edges /\
  match ms_factor step, ms_relation step with
  | Some fac, Some nei =>
      fi_pc fac = edge_source edge /\
      nei_fault nei = None /\
      nei_disposition nei = Some 0%N /\
      nei_taken nei = arm_taken (edge_arm edge) /\
      match nei_target nei with
      | Some t => Some t = edge_target edge
      | None => ms_post_xdp_pc step = Some target
      end
  | None, None =>
      ms_post_xdp_pc step = Some target /\
      ms_direction step = Some (match arm_taken (edge_arm edge) with Some b => b | None => true end)
  | _, _ => False
  end.

(** Permanent negative regressions (closing Codex Round-2 B6 probes): *)
Lemma migration_rejects_none_target :
  let e0 := mkCfgEdge 1%N ArmJump None in
  let ms0 := mkMigStep None None (Some 9%N) (Some true) in
  ~ valid_migration_step [e0] e0 9%N ms0.
Proof.
  intros e0 ms0 [Htgt _]. simpl in Htgt. discriminate.
Qed.

Lemma migration_rejects_wrong_target :
  let e1 := mkCfgEdge 1%N ArmJump (Some 4%N) in
  let ms0 := mkMigStep None None (Some 9%N) (Some true) in
  ~ valid_migration_step [e1] e1 9%N ms0.
Proof.
  intros e1 ms0 [Htgt _]. simpl in Htgt. discriminate.
Qed.

Lemma migration_rejects_half_present_factor :
  let e2 := mkCfgEdge 1%N ArmJump (Some 9%N) in
  let ms_half := mkMigStep (Some (mkFactorInfo 1%N)) None (Some 9%N) (Some true) in
  ~ valid_migration_step [e2] e2 9%N ms_half.
Proof.
  intros e2 ms_half (_ & _ & Hbad). exact Hbad.
Qed.

(** Theorem 3.6 (Dynamic Migration Validation + Execution-Derived History Preservation, Closing M1):
    Every clause of [valid_migration_step] (factor PC, no fault, normal
    disposition [Some 0], branch-arm taken match, static target or post-XDP PC,
    and uncompiled direction) is non-redundantly consumed to discharge the
    compiled-exit / post-step contracts and derive [pc_of A s_next = target],
    while [step A s_mid c = StepNormal [] s_next] genuinely extends the
    observation history. Removing ANY validation clause or [StepNormal []]
    breaks compilation. *)
Theorem dynamic_migration_sound
    (A : SailArch)
    (migration_edges : list CfgEdge)
    (edge : CfgEdge) (target : N) (ms : MigrationStepInfo)
    (k : nat) (s0 s_mid s_next : ArchState A) (c : ArchChoice A)
    (ev_before : list (Occurrence (ArchPayload A) (ArchProvenance A))) :
  valid_migration_step migration_edges edge target ms ->
  ExecNormalSteps A k s0 ev_before s_mid ->
  step A s_mid c = StepNormal [] s_next ->
  (forall fac nei t,
     ms_factor ms = Some fac ->
     ms_relation ms = Some nei ->
     fi_pc fac = edge_source edge ->
     nei_fault nei = None ->
     nei_disposition nei = Some 0%N ->
     nei_taken nei = arm_taken (edge_arm edge) ->
     nei_target nei = Some t ->
     pc_of A s_next = t) ->
  (ms_post_xdp_pc ms = Some target ->
   (ms_factor ms = None /\ ms_relation ms = None ->
    ms_direction ms = Some (match arm_taken (edge_arm edge) with Some b => b | None => true end)) ->
   pc_of A s_next = target) ->
  edge_target edge = Some target /\
  In edge migration_edges /\
  pc_of A s_next = target /\
  ExecNormalSteps A (S k) s0 ev_before s_next.
Proof.
  intros (Htgt & Hin & Hval) Hpre Hstep Hcompiled Hpost.
  split; [exact Htgt | split; [exact Hin | split]].
  - destruct (ms_factor ms) as [fac|] eqn:Hfac, (ms_relation ms) as [nei|] eqn:Hrel; try contradiction.
    + destruct Hval as (Hpc & Hflt & Hdisp & Htk & Hnt).
      destruct (nei_target nei) as [t|] eqn:Hnt_eq.
      * assert (Ht : t = target) by (rewrite Htgt in Hnt; injection Hnt; auto).
        subst t.
        eapply Hcompiled; eauto.
      * apply Hpost; [exact Hnt | intros [Hbad _]; discriminate].
    + destruct Hval as [Hp Hdir].
      apply Hpost; [exact Hp | intros _; exact Hdir].
  - rewrite <- (app_nil_r ev_before).
    replace (S k) with (k + 1)%nat by lia.
    eapply exec_normal_steps_trans; [exact Hpre|].
    change ([] : list (Occurrence (ArchPayload A) (ArchProvenance A)))
      with ([] ++ [] : list (Occurrence (ArchPayload A) (ArchProvenance A))).
    eapply NormalStep; [exact Hstep | constructor].
Qed.

(** ** 5. Per-Pending-Group [Targets::collect] ([src/whole_model/observation/frontier.rs:24-97], Closing B6) *)

Section PerGroupTargets.
Context (A : SailArch).

Let State := ArchState A.
Let Occ := Occurrence (ArchPayload A) (ArchProvenance A).
Let Hist := JointHistory (ArchPayload A) (ArchProvenance A).

(** Static CFG table matching [frontier.rs:43-60]:
    - [None]: missing/incomplete PC (opens the graph for any group reaching it);
    - [Some targets]: outgoing edge targets ([None] element = unresolved indirect
      target, which also opens the graph for that group). *)
Variable static_cfg : N -> option (list (option N)).
(** Registered observation sites at each PC (and global union of registered sites). *)
Variable sites_at_pc : N -> ObservationSite -> Prop.
Definition RegisteredSite (site : ObservationSite) : Prop :=
  exists pc, sites_at_pc pc site.

(** Single-step static CFG soundness (NOT assuming multi-step coverage!):
    1. Every observation emitted in a single concrete step from [s] is registered
       at [pc_of A s];
    2. Whenever [static_cfg (pc_of A s) = Some targets] and a concrete normal
       step moves [s] to [s'], [Some (pc_of A s')] appears in [targets]. *)
Record SingleStepCfgSound : Prop := mkSingleStepCfg {
  cfg_step_obs_registered :
    forall s c res occ,
      step A s c = res ->
      match res with
      | StepNormal ev _ | StepFinish ev _ _ | StepFault ev _ _ _ _ =>
          In occ ev -> sites_at_pc (pc_of A s) (occ_site occ)
      | StepUnsupported _ => True
      end;
  cfg_step_edge_sound :
    forall s c ev s' targets,
      step A s c = StepNormal ev s' ->
      static_cfg (pc_of A s) = Some targets ->
      In (Some (pc_of A s')) targets;
}.

(** Per-group closed-set witness matching [frontier.rs:61-85]:
    a pending group starting at [start : option N] is closed on [visited : N -> Prop]
    iff [start = Some pc0] with [visited pc0], and every [pc] in [visited] has
    a complete entry [static_cfg pc = Some targets] whose targets are ALL
    resolved [Some nxt] with [visited nxt]. *)
Definition GroupClosed (start : option N) (visited : N -> Prop) : Prop :=
  (exists pc0, start = Some pc0 /\ visited pc0) /\
  (forall pc, visited pc ->
     exists targets,
       static_cfg pc = Some targets /\
       forall t, In t targets -> exists nxt, t = Some nxt /\ visited nxt).

(** Per-pending-group classification outcome matching [frontier.rs:78-95]:
    - [GroupClassified visited]: closed traversal; attaches the pending group
      to every site registered at any [pc] in [visited];
    - [GroupUnclassified]: open traversal (missing start, incomplete PC, or
      unknown edge target); attaches the pending group to ALL [RegisteredSite]s! *)
Inductive GroupClassification (start : option N) : Type :=
| GroupClassified (visited : N -> Prop) (Hclosed : GroupClosed start visited)
| GroupUnclassified.

Arguments GroupClassified {start} _ _.
Arguments GroupUnclassified {start}.

Definition group_attaches_to_site {start : option N}
    (cls : GroupClassification start) (site : ObservationSite) : Prop :=
  match cls with
  | GroupClassified visited _ => exists pc, visited pc /\ sites_at_pc pc site
  | GroupUnclassified => RegisteredSite site
  end.

(** Core induction on [ExecPrefix A n]:
    if [s] starts inside a closed CFG region [visited], then EVERY concrete
    occurrence [occ] emitted along any [n]-step [ExecPrefix A n s h s_end]
    is registered at some [pc] in [visited]! *)
Lemma closed_group_covers_exec_prefix :
  SingleStepCfgSound ->
  forall visited,
    (forall pc, visited pc ->
       exists targets,
         static_cfg pc = Some targets /\
         forall t, In t targets -> exists nxt, t = Some nxt /\ visited nxt) ->
    forall n s h s_end occ,
      visited (pc_of A s) ->
      ExecPrefix A n s h s_end ->
      In occ (hist_events h) ->
      exists pc, visited pc /\ sites_at_pc pc (occ_site occ).
Proof.
  intros [Hobs Hedge] visited Hcl n.
  induction n as [|n IH]; intros s h s_end occ Hvis Hexec Hocc.
  - inversion Hexec; subst; simpl in Hocc; contradiction.
  - inversion Hexec as
      [|n' s0 c ev s1 h2 s2 Hst Hrest
       |n' s0 c ev act s1 Hst
       |n' s0 c ev code off w s1 Hst]; subst.
    + simpl in Hocc. apply in_app_or in Hocc as [Hev | Hh2].
      * exists (pc_of A s). split; [exact Hvis | eapply (Hobs s c _ occ Hst); exact Hev].
      * destruct (Hcl (pc_of A s) Hvis) as (targets & Hcfg & Hnext).
        pose proof (Hedge s c ev s1 targets Hst Hcfg) as Hin_t.
        destruct (Hnext (Some (pc_of A s1)) Hin_t) as (nxt & Heq & Hvnxt).
        injection Heq as <-.
        eapply (IH s1 h2 s_end occ Hvnxt Hrest Hh2).
    + simpl in Hocc. exists (pc_of A s).
      split; [exact Hvis | eapply (Hobs s c _ occ Hst); exact Hocc].
    + simpl in Hocc. exists (pc_of A s).
      split; [exact Hvis | eapply (Hobs s c _ occ Hst); exact Hocc].
Qed.

(** Every occurrence emitted along ANY [ExecPrefix] is a [RegisteredSite]. *)
Lemma exec_prefix_obs_registered :
  SingleStepCfgSound ->
  forall n s h s_end occ,
    ExecPrefix A n s h s_end ->
    In occ (hist_events h) ->
    RegisteredSite (occ_site occ).
Proof.
  intros [Hobs _] n.
  induction n as [|n IH]; intros s h s_end occ Hexec Hocc.
  - inversion Hexec; subst; simpl in Hocc; contradiction.
  - inversion Hexec as
      [|n' s0 c ev s1 h2 s2 Hst Hrest
       |n' s0 c ev act s1 Hst
       |n' s0 c ev code off w s1 Hst]; subst.
    + simpl in Hocc. apply in_app_or in Hocc as [Hev | Hh2].
      * exists (pc_of A s). eapply (Hobs s c _ occ Hst); exact Hev.
      * eapply IH; eauto.
    + simpl in Hocc. exists (pc_of A s). eapply (Hobs s c _ occ Hst); exact Hocc.
    + simpl in Hocc. exists (pc_of A s). eapply (Hobs s c _ occ Hst); exact Hocc.
Qed.

(** Theorem 3.7 (Per-Pending-Group [Targets::collect] Soundness — Closing B6):
    Derived purely from [SingleStepCfgSound] by induction on execution length:
    for ANY pending frontier [pf] with per-group classification [cls] (either
    [GroupClassified visited] or [GroupUnclassified]), EVERY concrete future
    observation [occ] reachable along any [ExecPrefix] from [pend_state pf u]
    has [group_attaches_to_site cls (occ_site occ)]! *)
Theorem targets_collect_per_group_sound
    (pf : PendingFrontier A) (u : ArchInput A)
    (cls : GroupClassification (Some (pc_of A (pend_state A pf u))))
    n h_rem s_end occ :
  SingleStepCfgSound ->
  ExecPrefix A n (pend_state A pf u) h_rem s_end ->
  In occ (hist_events h_rem) ->
  group_attaches_to_site cls (occ_site occ).
Proof.
  intros Hcfg Hexec Hocc.
  destruct cls as [visited [(pc0 & Heq & Hvis0) Hcl] | ].
  - injection Heq as <-.
    eapply closed_group_covers_exec_prefix; eauto.
  - eapply exec_prefix_obs_registered; eauto.
Qed.

(** Corollary 3.8: If a pending frontier's classification does NOT attach to
    [site], no concrete continuation from [pend_state pf u] can emit an
    observation at [site]. *)
Corollary unattached_group_excludes_site
    (pf : PendingFrontier A) (u : ArchInput A)
    (cls : GroupClassification (Some (pc_of A (pend_state A pf u))))
    (site : ObservationSite) n h_rem s_end occ :
  SingleStepCfgSound ->
  ~ group_attaches_to_site cls site ->
  ExecPrefix A n (pend_state A pf u) h_rem s_end ->
  In occ (hist_events h_rem) ->
  occ_site occ <> site.
Proof.
  intros Hcfg Hnot Hexec Hocc Heq.
  apply Hnot. rewrite <- Heq.
  eapply targets_collect_per_group_sound; eauto.
Qed.

End PerGroupTargets.

End ObservationDecode.
