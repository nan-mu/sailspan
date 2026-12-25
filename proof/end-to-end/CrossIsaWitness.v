(** Compare the original occurrences of one eBPF packet copy with RV32
    whole-word and two-store implementations on a common legal domain. *)
From Stdlib Require Import List NArith ZArith Bool Lia.
From SailspanStage1 Require Import SailStep LocalStep ForwardForest.
From Sailspan.commutation Require Import Effects.
From SailspanModel Require Import XdpSail PacketCopy.
From SailspanModel Require SailArchBridge ClosedForest.
From SailspanEndToEnd Require Import EndToEnd ClosedPrograms.
Import ListNotations SailStep LocalStep ForwardForest.
Open Scope N_scope.

Record PacketCase := packet_case {
  data : Memory;
  legal_data : legal_memory SA.demo_layout data;
  two_words : SA.packet_domain data
}.
Definition sample b := packet_case (SA.packet_input b) SA.demo_memory_legal (N.le_refl 8).
Definition first_word b := SA.packet_value (data b).

Definition ebpf_copy := on_inputs copy_closed data.
Definition rv32_copy := on_inputs SA.rv32_closed data.
Definition rv32_split mutated := on_inputs (split_closed mutated) data.

Theorem ebpf_copy_ready : ready ebpf_copy.
Proof.
  apply (on_inputs_ready _ AbiEbpf). intro b. apply copy_legal; [apply legal_data|apply two_words].
Qed.
Theorem rv32_copy_ready : ready rv32_copy.
Proof.
  apply (on_inputs_ready _ AbiRv32Registers). intro b.
  apply word_legal; [apply legal_data|apply two_words].
Qed.
Theorem rv32_split_ready mutated : ready (rv32_split mutated).
Proof.
  apply (on_inputs_ready _ AbiRv32Registers). intro b.
  apply split_legal; [apply legal_data|apply two_words].
Qed.

(* Read both the raw replay rows and the effect rows from guarded leaves.
   Completeness covers the full legal domain of each fixed image. *)
Definition rows {T C X} (p : SA.ClosedImage T C) b
    (read : JointHistory Marker SA.Source -> X) :=
  rows_from_leaves (on_inputs p data) b (fun _ => true) read.

Lemma rows_exact {T C X} (p : SA.ClosedImage T C) b
    (read : JointHistory Marker SA.Source -> X) :
  ready (on_inputs p data) ->
  enumerates (active (on_inputs p data) b) read (rows p b read).
Proof.
  intro R. apply rows_from_leaves_exact; [exact R|].
  intros lf H. destruct (CF.closed_forest_shape p) as [_ [_ (one & L & G)]].
  change (In lf (exp_leaves (SA.sail_arch p) (CF.closed_forest p))) in H.
  rewrite L in H. destruct H as [<-|[]].
  change (true = true <-> node_guard (SA.sail_arch p) one (data b)).
  rewrite G. split; [intro; exact (proj1 (proj2 R b))|reflexivity].
Qed.

(* The calculated native run fixes the contents of the single enabled
   leaf. This connects the instruction proofs to the actual decision lists. *)
Lemma rows_of_run {T C X} (p : SA.ClosedImage T C) b n h
    (read : JointHistory Marker SA.Source -> X) :
  ready (on_inputs p data) ->
  SA.play (SA.sail_arch p) (repeat tt n) (SA.boot (SA.artifact p) (data b)) = Some h ->
  rows p b read = [read h].
Proof.
  intros R Play. pose proof (SA.play_complete_history (SA.sail_arch p) (data b)
    (repeat tt n) h (proj1 (proj2 R b)) Play) as N.
  apply (leaves_exact _ _ (proj1 R)) in N.
  destruct (CF.closed_forest_shape p) as [_ [_ (one & L & _)]].
  destruct N as [_ (lf & I & _ & H)].
  change (In lf (exp_leaves (SA.sail_arch p) (CF.closed_forest p))) in I.
  rewrite L in I. destruct I as [<-|[]].
  unfold rows, rows_from_leaves. cbn [on_inputs arch final input].
  rewrite L. subst h. reflexivity.
Qed.

Theorem packet_raw_rows {X} (read : JointHistory Marker SA.Source -> X) mutated b :
  rows copy_closed b read = [read (copy_history (first_word b))] /\
  rows SA.rv32_closed b read = [read (SA.word_history (first_word b))] /\
  rows (split_closed mutated) b read = [read (split_history mutated (first_word b))].
Proof.
  split; [|split].
  - exact (rows_of_run _ b 4 _ read ebpf_copy_ready (copy_play _ (two_words b))).
  - exact (rows_of_run _ b 4 _ read rv32_copy_ready (SA.word_play _ (two_words b))).
  - exact (rows_of_run _ b 5 _ read (rv32_split_ready mutated)
             (split_play mutated _ (two_words b))).
Qed.

Lemma native_row {T C} (p : SA.ClosedImage T C) b h :
  ready (on_inputs p data) -> rows p b (fun x => x) = [h] ->
  forall g, native (on_inputs p data) b g <-> h = g.
Proof.
  intros R E g.
  pose proof (native_list _ _ _ _ R (rows_exact p b (fun x => x) R) g) as N.
  rewrite E in N. split.
  - intro H. assert (In g [h]) by (apply N; now exists g).
    now destruct H0 as [<-|[]].
  - intros <-. destruct (proj1 (native_list _ _ _ _ R
      (rows_exact p b (fun x => x) R) h) ltac:(rewrite E; now left)) as (x & X & ->).
    exact X.
Qed.

(* These are the only observable effects in these programs. Keep a partial
   projection and check its domain on all native histories before using the
   total function required by strict_view. No other marker is a pure read. *)
Definition store_bytes e :=
  map (fun i => N.to_nat (byte (value e) (N.of_nat i))) (seq 0 (N.to_nat (width e))).
Definition project (e : Occurrence Marker SA.Source) :=
  match occ_payload e with
  | Notice 1 _ x =>
      if kind x =? packet_read then Some Effects.Read
      else if kind x =? 2 then Some (Effects.Store (N.to_nat (offset x)) (store_bytes x))
      else None
  | Notice 2 _ x => if kind x =? context_read then Some Effects.Read else None
  | Notice 0 _ x => if kind x =? 1 then Some (Effects.Barrier 1) else None
  | _ => None
  end.
Definition effect (_ : PacketCase) e :=
  match project e with Some ev => ev | None => Effects.Barrier 0 end.
Definition projected_input b : Effects.memory :=
  fun i => N.to_nat (u8 (packet (data b) (N.of_nat i))).
Definition projected_rows {T C} (p : SA.ClosedImage T C) b :=
  rows p b (strict_view (SA.sail_arch p) (effect b)).
(* The unique finish marker is a barrier. Its full u32 payload already
   lives in strict_view's binary outcome. Converting it to a unary nat
   would make a high-bit return action impractical to replay. *)
Definition finish_payload (e : Occurrence Marker SA.Source) : list N :=
  match occ_payload e with
  | Notice 0 _ x => if kind x =? 1 then [value x] else []
  | _ => []
  end.
Definition fully_projected (h : JointHistory Marker SA.Source) :=
  Forall (fun e => exists ev, project e = Some ev) (hist_events h) /\
  flat_map finish_payload (hist_events h) =
    match hist_outcome h with OutFinish v => [v] | _ => [] end.

Theorem packet_projection_total mutated b :
  (forall h, native ebpf_copy b h -> fully_projected h) /\
  (forall h, native rv32_copy b h -> fully_projected h) /\
  (forall h, native (rv32_split mutated) b h -> fully_projected h).
Proof.
  destruct (packet_raw_rows (fun x => x) mutated b) as [L [W R]].
  assert (Payload : [u64 (first_word b)] = [first_word b]).
  { unfold first_word, u64, bits.
    pose proof (SA.packet_value_bound (data b)). rewrite N.mod_small by lia. reflexivity. }
  split; [|split]; intros h H.
  - apply (native_row _ _ _ ebpf_copy_ready L) in H. subst h.
    split; [repeat constructor; eexists; reflexivity|exact Payload].
  - apply (native_row _ _ _ rv32_copy_ready W) in H. subst h.
    split; [repeat constructor; eexists; reflexivity|exact Payload].
  - apply (native_row _ _ _ (rv32_split_ready mutated) R) in H. subst h.
    split; [repeat constructor; eexists; reflexivity|exact Payload].
Qed.

Lemma packet_comparison {T C} (p : SA.ClosedImage T C) :
  ready (on_inputs p data) -> forall b,
  (strict_difference projected_input (projected_rows copy_closed) (projected_rows p) b = false <->
   strict_equivalence ebpf_copy (on_inputs p data) projected_input effect effect b) /\
  (strict_difference projected_input (projected_rows copy_closed) (projected_rows p) b = true <->
   strict_counterexample ebpf_copy (on_inputs p data) projected_input effect effect b).
Proof.
  intro R. apply end_to_end_strict_effects_sound; [exact ebpf_copy_ready|exact R| |].
  - intro b. apply rows_exact, ebpf_copy_ready.
  - intro b. apply rows_exact, R.
Qed.

(* Two adjacent stores refine the one little-endian store here. This
   calculation allows no intervening barrier, and says nothing about
   commuting separate accesses in a whole-event comparison. *)
Lemma consecutive_stores lo hi a suffix m i :
  Effects.observe (Effects.Store a (lo ++ hi) :: suffix) m i =
  Effects.observe (Effects.Store a lo :: Effects.Store (a + length lo) hi :: suffix) m i.
Proof. cbn [Effects.observe]. now rewrite Effects.split_write. Qed.

Lemma byte_of_low_bytes v n i : i < n -> byte (low_bytes n v) i = byte v i.
Proof.
  intro I. apply N.bits_inj. intro j. unfold byte, slice, low_bytes, bits.
  destruct (N.lt_ge_cases j (8 * 1)) as [H|H].
  - rewrite !N.mod_pow2_bits_low by lia. rewrite !N.shiftr_spec'.
    now rewrite N.mod_pow2_bits_low by lia.
  - now rewrite !N.mod_pow2_bits_high by lia.
Qed.

Definition low_pair v := [N.to_nat (byte v 0); N.to_nat (byte v 1)].
Definition high_pair v := [N.to_nat (byte v 2); N.to_nat (byte v 3)].
Definition high_result (mutated : bool) v :=
  if mutated then low_pair v else [0%nat; 0%nat].
Definition final_barriers := [Effects.Barrier 1; Effects.Barrier 0].
Definition view b := strict_view (arch ebpf_copy) (effect b).

Lemma bytes_four v :
  store_bytes (emit 2 4 4 v) = low_pair v ++ high_pair v.
Proof.
  change ([N.to_nat (byte (low_bytes 8 v) 0); N.to_nat (byte (low_bytes 8 v) 1);
           N.to_nat (byte (low_bytes 8 v) 2); N.to_nat (byte (low_bytes 8 v) 3)] =
          low_pair v ++ high_pair v).
  rewrite !byte_of_low_bytes by lia. reflexivity.
Qed.

Lemma bytes_two a v :
  store_bytes (emit 2 a 2 (low_bytes 2 v)) = low_pair v.
Proof.
  change ([N.to_nat (byte (low_bytes 8 (low_bytes 2 v)) 0);
           N.to_nat (byte (low_bytes 8 (low_bytes 2 v)) 1)] = low_pair v).
  rewrite !byte_of_low_bytes by lia. reflexivity.
Qed.

Lemma copy_view b v :
  view b (copy_history v) =
    (OutFinish v, Effects.Read :: Effects.Read ::
     Effects.Store 4 (low_pair v ++ high_pair v) :: final_barriers).
Proof. rewrite <- bytes_four. reflexivity. Qed.

Lemma split_view b mutated v :
  view b (split_history mutated v) =
    (OutFinish v, Effects.Read :: Effects.Read ::
     Effects.Store 4 (low_pair v) :: Effects.Store 6 (high_result mutated v) :: final_barriers).
Proof.
  destruct mutated; unfold high_result; rewrite <- (bytes_two 4 v) at 1.
  - rewrite <- (bytes_two 6 v). reflexivity.
  - reflexivity.
Qed.

Lemma projected_rows_spec mutated b :
  projected_rows copy_closed b = [view b (copy_history (first_word b))] /\
  projected_rows SA.rv32_closed b = [view b (SA.word_history (first_word b))] /\
  projected_rows (split_closed mutated) b = [view b (split_history mutated (first_word b))].
Proof. exact (packet_raw_rows (view b) mutated b). Qed.

Lemma singleton_agreement m x y :
  Effects.different strict_trace (trace_same m) [x] [y] = false <-> strict_agree m x y.
Proof.
  unfold Effects.different, Effects.missing. cbn [existsb].
  rewrite !Bool.orb_false_r, Bool.orb_false_iff, !negb_false_iff, !trace_same_spec.
  split; [tauto|]. intro E. split; [exact E|].
  destruct E as [O F]. split; [symmetry; exact O|intro i; symmetry; apply F].
Qed.

Theorem cross_isa_word_equiv b :
  strict_difference projected_input (projected_rows copy_closed)
    (projected_rows SA.rv32_closed) b = false /\
  strict_equivalence ebpf_copy rv32_copy projected_input effect effect b.
Proof.
  assert (D : strict_difference projected_input (projected_rows copy_closed)
                (projected_rows SA.rv32_closed) b = false).
  { unfold strict_difference. destruct (projected_rows_spec false b) as [L [W _]].
    rewrite L, W. apply singleton_agreement. split; [reflexivity|intro; reflexivity]. }
  split; [exact D|]. apply (proj1 (packet_comparison SA.rv32_closed rv32_copy_ready b)), D.
Qed.

Definition first_barrier_byte (xs : list (nat * nat)) := snd (hd (0%nat, 0%nat) xs).

Lemma observed_high_bytes m mutated v :
  let same_at i :=
    Effects.observe (Effects.Store 4 (low_pair v ++ high_pair v) :: final_barriers) m i =
    Effects.observe (Effects.Store 4 (low_pair v) ::
                     Effects.Store 6 (high_result mutated v) :: final_barriers) m i in
  same_at 6%nat -> same_at 7%nat -> high_pair v = high_result mutated v.
Proof.
  intros same_at A B.
  pose proof (f_equal first_barrier_byte A) as X.
  pose proof (f_equal first_barrier_byte B) as Y.
  destruct mutated; unfold high_result, high_pair, low_pair;
    f_equal; [exact X|f_equal; exact Y|exact X|f_equal; exact Y].
Qed.

(* An exact criterion over the entire input domain. The stores have no
   intervening observation, and the two high bytes are read at the final
   barrier. A mismatching byte at either position is observable. *)
Theorem split_decision mutated b :
  strict_difference projected_input (projected_rows copy_closed)
    (projected_rows (split_closed mutated)) b = false <->
  high_pair (first_word b) = high_result mutated (first_word b).
Proof.
  unfold strict_difference. destruct (projected_rows_spec mutated b) as [L [_ R]].
  rewrite L, R, singleton_agreement, copy_view, split_view.
  split.
  - intros [_ Observed]. apply (observed_high_bytes (projected_input b) mutated).
    + exact (Observed 6%nat).
    + exact (Observed 7%nat).
  - intro H. split; [reflexivity|]. intro i. rewrite H.
    exact (consecutive_stores (low_pair (first_word b)) (high_result mutated (first_word b))
             4 final_barriers (projected_input b) i).
Qed.

Theorem cross_isa_split_equiv b :
  high_pair (first_word b) = [0%nat; 0%nat] ->
  ready ebpf_copy /\ ready (rv32_split false) /\
  strict_difference projected_input (projected_rows copy_closed)
    (projected_rows (split_closed false)) b = false /\
  strict_equivalence ebpf_copy (rv32_split false) projected_input effect effect b.
Proof.
  intro H. split; [apply ebpf_copy_ready|]. split; [apply rv32_split_ready|].
  pose proof (proj2 (split_decision false b) H) as D.
  split; [exact D|]. apply (proj1 (packet_comparison _ (rv32_split_ready false) b)), D.
Qed.

Theorem cross_isa_split_diff b :
  high_pair (first_word b) <> low_pair (first_word b) ->
  ready ebpf_copy /\ ready (rv32_split true) /\
  strict_difference projected_input (projected_rows copy_closed)
    (projected_rows (split_closed true)) b = true /\
  strict_counterexample ebpf_copy (rv32_split true) projected_input effect effect b /\
  forall h g, native ebpf_copy b h -> native (rv32_split true) b g ->
    hist_outcome h = hist_outcome g /\
    exists i, (i = 6%nat \/ i = 7%nat) /\
    Effects.observe (snd (view b h)) (projected_input b) i <>
    Effects.observe (snd (view b g)) (projected_input b) i.
Proof.
  intro Hdiff. split; [apply ebpf_copy_ready|]. split; [apply rv32_split_ready|].
  assert (D : strict_difference projected_input (projected_rows copy_closed)
                (projected_rows (split_closed true)) b = true).
  { apply not_false_is_true. intro E. apply Hdiff. now apply (split_decision true b). }
  split; [exact D|]. split.
  - apply (proj2 (packet_comparison _ (rv32_split_ready true) b)), D.
  - intros h g H G. destruct (packet_raw_rows (fun x => x) true b) as [L [_ R]].
    apply (native_row _ _ _ ebpf_copy_ready L) in H.
    apply (native_row _ _ _ (rv32_split_ready true) R) in G. subst h g.
    split; [reflexivity|]. rewrite copy_view, split_view.
    set (v := first_word b).
    destruct (Nat.eq_dec (N.to_nat (byte v 2)) (N.to_nat (byte v 0))) as [A|A].
    + exists 7%nat. split; [now right|]. intro E. apply Hdiff.
      pose proof (f_equal first_barrier_byte E) as B.
      unfold high_pair, low_pair. f_equal; [exact A|f_equal; exact B].
    + exists 6%nat. split; [now left|]. intro E. apply A.
      exact (f_equal first_barrier_byte E).
Qed.

(* The hypotheses on the high half are inhabited. In each replay the two
   outcomes agree. Byte six alone distinguishes the changed instruction. *)
Theorem concrete_cross_isa_replay flag :
  let b := sample flag in
  active ebpf_copy b (copy_history (first_word b)) /\
  active (rv32_split false) b (split_history false (first_word b)) /\
  active (rv32_split true) b (split_history true (first_word b)) /\
  strict_equivalence ebpf_copy (rv32_split false) projected_input effect effect b /\
  strict_counterexample ebpf_copy (rv32_split true) projected_input effect effect b /\
  Effects.observe (snd (view b (copy_history (first_word b)))) (projected_input b) 6 <>
  Effects.observe (snd (view b (split_history true (first_word b)))) (projected_input b) 6.
Proof.
  intro b.
  destruct (packet_raw_rows (fun x => x) false b) as [L [_ R]].
  destruct (packet_raw_rows (fun x => x) true b) as [_ [_ M]].
  split.
  - apply (active_exact _ ebpf_copy_ready), (native_row _ _ _ ebpf_copy_ready L). reflexivity.
  - split.
    + apply (active_exact _ (rv32_split_ready false)),
        (native_row _ _ _ (rv32_split_ready false) R). reflexivity.
    + split.
      * apply (active_exact _ (rv32_split_ready true)),
          (native_row _ _ _ (rv32_split_ready true) M). reflexivity.
      * assert (Z : high_pair (first_word b) = [0%nat; 0%nat]) by (destruct flag; reflexivity).
        assert (D : high_pair (first_word b) <> low_pair (first_word b))
          by (destruct flag; discriminate).
        split; [exact (proj2 (proj2 (proj2 (cross_isa_split_equiv b Z))))|].
        split; [exact (proj1 (proj2 (proj2 (proj2 (cross_isa_split_diff b D)))))|].
        destruct flag; vm_compute; discriminate.
Qed.

Example decision_replays flag :
  let b := sample flag in
  (strict_difference projected_input (projected_rows copy_closed)
     (projected_rows (split_closed false)) b,
   strict_difference projected_input (projected_rows copy_closed)
     (projected_rows (split_closed true)) b) = (false, true).
Proof. destruct flag; vm_compute; reflexivity. Qed.

(* Exercise all four comparison outcomes and the full u32 action range.
   A repeated halfword makes the modified SH agree even on nonzero data. *)
Definition replay_word v :=
  let m := with_packet SA.demo_mem (fun i => if i <? 4 then byte v i else 0) in
  let b := packet_case m SA.demo_memory_legal (N.le_refl 8) in
  let difference := fun mutated =>
    strict_difference projected_input (projected_rows copy_closed)
      (projected_rows (split_closed mutated)) b in
  (difference false, difference true).

Example split_replay_matrix :
  map replay_word [0; 1; 0x100; 0x10000; 0x12341234; 0xffffffff; 0x80000000] =
    [(false, false); (false, true); (false, true); (true, true);
     (true, false); (true, false); (true, true)].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions split_replay_matrix.

Print Assumptions cross_isa_word_equiv.
Print Assumptions split_decision.
Print Assumptions cross_isa_split_equiv.
Print Assumptions cross_isa_split_diff.
Print Assumptions concrete_cross_isa_replay.
Print Assumptions decision_replays.

Print Assumptions ebpf_copy_ready.
Print Assumptions rv32_copy_ready.
Print Assumptions rv32_split_ready.
Print Assumptions packet_raw_rows.
Print Assumptions packet_projection_total.
