(** Concrete adapter instances and refinements into the stage-1 library. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From SailspanStage1 Require Import SailStep HashLookup Rv32Reductions RouteBBridge.
From SailspanModel Require Import XdpSail Rv32Sail EbpfSail.
Import ListNotations.
Open Scope N_scope.

Module S := SailStep.SailStep.
Module H := HashLookup.HashLookup.
Module B := RouteBBridge.RouteBBridge.
Module V := Rv32Sail.
Module E := EbpfSail.

(* A static code image, layout and hardware profile are immutable, including
   the actual PMP count. Choices cannot supply a next state, result, or PC. *)
Record Entry (C : Type) := entry {
  image : C; start : N; registers : Bank; backing : Memory
}.
Arguments entry {C} _ _ _ _.
Arguments image {C} _.
Arguments start {C} _.
Arguments registers {C} _.
Arguments backing {C} _.

Record Source := source { isa : N; at_pc : N; raw : N; second : N }.
Definition marker_kind marker :=
  match marker with
  | Notice _ _ e => kind e
  | Request _ _ _ => 6
  | KeyRead _ _ _ _ e => kind e
  end.
Fixpoint occurrences src i markers : list (S.Occurrence Marker Source) :=
  match markers with
  | [] => []
  | x :: xs =>
      S.mkOccurrence (S.mkSite (at_pc src) i (marker_kind x)) x src ::
      occurrences src (Datatypes.S i) xs
  end.

Definition expose {C T : Type} (cfg : C) src (r : Run T) :
    S.StepResult (C * T) Marker Source :=
  let events := occurrences src 0 (trace r) in
  let final := (cfg, next r) in
  if code r =? 0 then S.StepNormal events final
  else if code r =? 1 then S.StepFinish events (action r) final
  else if (code r =? 4) || (code r =? 10)
       then S.StepFault events (code r) (at_offset r) (fault_width r) final
       else S.StepUnsupported (code r).

Lemma expose_keeps_config {C T} (cfg : C) src (r : Run T) :
  match expose cfg src r with
  | S.StepNormal _ s' | S.StepFinish _ _ s' | S.StepFault _ _ _ _ s' => fst s' = cfg
  | S.StepUnsupported _ => True
  end.
Proof.
  unfold expose. destruct (code r =? 0), (code r =? 1), ((code r =? 4) || (code r =? 10)); auto.
Qed.

Definition ebpf_legal (u : Entry E.Config) :=
  let cfg := image u in
  let l := E.environment cfg in
  E.can_initialize 0 (start u) = true /\ start u < 2 ^ 64 /\
  registers u 1%nat = ctx_base l /\ registers u 10%nat = stack_top l /\
  E.map_handle cfg = map_base l /\ legal_memory l (backing u) /\
  exists ins, E.program cfg (start u) = Some ins.
Definition ebpf_init (u : Entry E.Config) :=
  (image u, E.initial (start u) (registers u) (backing u)).
Definition ebpf_step (s : E.Config * E.State) (_ : unit) :=
  let cfg := fst s in
  let pc := E.pc (snd s) in
  let src := match E.program cfg pc with
             | Some ins => source 0 pc (E.canonical ins) (E.extra ins)
             | None => source 0 pc 0 0 end in
  expose cfg src (E.xdp_step cfg (snd s) 0).

Theorem ebpf_step_preserves_lets s c :
  match ebpf_step s c with
  | S.StepNormal _ t | S.StepFinish _ _ t | S.StepFault _ _ _ _ t => fst t = fst s
  | S.StepUnsupported _ => True
  end.
Proof. apply expose_keeps_config. Qed.

Definition ebpf_sail_arch : S.SailArch :=
  S.mkSailArch (Entry E.Config) (E.Config * E.State) unit Marker Source E.Config
    ebpf_legal ebpf_init (fun s => E.pc (snd s)) fst ebpf_step ebpf_step_preserves_lets.

Definition rv32_legal (u : Entry V.Config) :=
  let cfg := image u in
  let l := V.environment cfg in
  V.can_initialize cfg 1 32 (start u) = true /\ start u < 2 ^ 32 /\
  registers u 10%nat = ctx_base l /\ registers u 2%nat = stack_top l /\
  stack_top l < 2 ^ 32 /\ ctx_base l < 2 ^ 32 /\
  legal_memory l (backing u) /\
  (exists rest, V.regions (V.hw cfg) = V.main_ram :: rest) /\
  exists ins, V.program cfg (start u) = Some ins.
Definition rv32_init (u : Entry V.Config) :=
  (image u, V.initial (start u) (registers u) (backing u)).
Definition rv32_step (s : V.Config * V.State) (_ : unit) :=
  let cfg := fst s in
  let pc := V.pc (snd s) in
  let src := match V.program cfg pc with
             | Some ins => source 1 pc (V.word ins) (V.size ins)
             | None => source 1 pc 0 0 end in
  expose cfg src (V.xdp_step cfg (snd s) 1).

Theorem rv32_step_preserves_lets s c :
  match rv32_step s c with
  | S.StepNormal _ t | S.StepFinish _ _ t | S.StepFault _ _ _ _ t => fst t = fst s
  | S.StepUnsupported _ => True
  end.
Proof. apply expose_keeps_config. Qed.

Definition rv32_sail_arch : S.SailArch :=
  S.mkSailArch (Entry V.Config) (V.Config * V.State) unit Marker Source V.Config
    rv32_legal rv32_init (fun s => V.pc (snd s)) fst rv32_step rv32_step_preserves_lets.

(* The Sail loop ORs masked indices, whereas Rust folds candidates and
   reduces their flags.  Relate both algorithms through the sequential scan. *)
Definition keys32 m :=
  forall i, (i < H.map_entries m)%nat -> H.map_keys m i < 2 ^ 32.
Definition live m key i := Nat.ltb i (H.map_entries m) && H.hit_at m key i.
Definition scan m key := hash_scan (H.map_entries m) (H.map_present m) (H.map_keys m) key.

Lemma scan_succ m key i :
  keys32 m -> key < 2 ^ 32 -> (i < 256)%nat ->
  scan m key (Datatypes.S i) =
  let '(found, slot) := scan m key i in
  (found || live m key i, N.lor slot (if live m key i then N.of_nat i else 0)).
Proof.
  intros Hkeys Hkey Hi. unfold scan, live, H.hit_at. cbn [hash_scan].
  destruct (hash_scan _ _ _ _ i) as [found slot].
  destruct (Nat.ltb i (H.map_entries m)) eqn:Hin.
  - apply Nat.ltb_lt in Hin. rewrite sail_hit_exact by auto.
    rewrite masked_slot_exact by assumption. reflexivity.
  - cbn [andb]. now rewrite Bool.orb_false_r, N.lor_0_r.
Qed.

Lemma scan_none m key n :
  keys32 m -> key < 2 ^ 32 -> (n <= 256)%nat ->
  (forall i, (i < n)%nat -> live m key i = false) ->
  scan m key n = (false, 0).
Proof.
  intros Hkeys Hkey. induction n as [|i IH]; intros Hn Hnone; [reflexivity|].
  rewrite scan_succ by (auto; lia).
  rewrite (IH ltac:(lia) ltac:(intros; apply Hnone; lia)).
  rewrite Hnone by lia. reflexivity.
Qed.

Lemma scan_one m key n j :
  keys32 m -> key < 2 ^ 32 -> (n <= 256)%nat -> (j < n)%nat ->
  live m key j = true ->
  (forall i, (i < n)%nat -> live m key i = true -> i = j) ->
  scan m key n = (true, N.of_nat j).
Proof.
  intros Hkeys Hkey. induction n as [|i IH]; intros Hn Hj Hhit Huniq; [lia|].
  rewrite scan_succ by (auto; lia).
  destruct (Nat.eq_dec i j) as [->|Hne].
  - assert (Hmiss : forall k, (k < j)%nat -> live m key k = false).
    { intros k Hk. destruct (live m key k) eqn:H; [|reflexivity].
      specialize (Huniq k ltac:(lia) H). lia. }
    rewrite (scan_none m key j Hkeys Hkey ltac:(lia) Hmiss), Hhit. reflexivity.
  - assert (Hmiss : live m key i = false).
    { destruct (live m key i) eqn:H; [|reflexivity].
      exfalso. apply Hne, Huniq; auto. }
    rewrite IH by (auto; try lia; intros; apply Huniq; auto; lia).
    rewrite Hmiss, N.lor_0_r. reflexivity.
Qed.

Theorem hash_slot_exact m key :
  H.hash_ownership m -> keys32 m -> key < 2 ^ 32 -> (H.map_entries m <= 256)%nat ->
  hash_slot m key = option_map N.of_nat (H.seq_lookup m key).
Proof.
  intros Hown Hkeys Hkey Hcap.
  change ((let '(f, i) := scan m key 256 in if f then Some i else None) =
          option_map N.of_nat (H.seq_lookup m key)).
  destruct (H.seq_lookup m key) as [j|] eqn:Hseq; unfold H.seq_lookup in Hseq.
  - apply H.seq_lookup_aux_some in Hseq as [Hj Hhit].
    assert (Hlive : live m key j = true).
    { unfold live. apply Bool.andb_true_iff. split; [apply Nat.ltb_lt; lia|exact Hhit]. }
    assert (Huniq : forall i, (i < 256)%nat -> live m key i = true -> i = j).
    { intros i Hi. unfold live, H.hit_at in *. rewrite !Bool.andb_true_iff, Nat.ltb_lt, N.eqb_eq.
      rewrite Bool.andb_true_iff, N.eqb_eq in Hhit.
      intros (Hin & Hp & Heq). destruct Hhit as [Hpj Hjkey].
      apply (H.ownership_implies_unique m Hown); auto; lia. }
    rewrite (scan_one m key 256 j Hkeys Hkey ltac:(lia) ltac:(lia) Hlive Huniq).
    reflexivity.
  - assert (Hnone : forall i, (i < 256)%nat -> live m key i = false).
    { intros i Hi. unfold live. destruct (Nat.ltb i (H.map_entries m)) eqn:Hin; [|reflexivity].
      apply Nat.ltb_lt in Hin. apply (H.seq_lookup_aux_none _ _ _ _ Hseq). lia. }
    rewrite (scan_none m key 256 Hkeys Hkey ltac:(lia) Hnone). reflexivity.
Qed.

(* AccessValueAt denotes the selected address, not a speculative fetch of
   the payload.  The Sail pointer ABI on None is the integer zero. *)
Definition hash_access m key base :=
  let slot := hash_slot m key in
  (slot, match slot with
         | None => H.AccessNone
         | Some _ => H.AccessValueAt (value_pointer base slot)
         end).

Theorem sail_hash_lookup_exact m key skip base :
  H.hash_ownership m -> keys32 m -> key < 2 ^ 32 ->
  (forall i, skip i = true -> H.hit_at m key i = false) ->
  (H.map_entries m <= 256)%nat -> base + N.of_nat (H.map_entries m) * 8 < 2 ^ 64 ->
  hash_access m key base = H.rust_hash_lookup m key skip base.
Proof.
  intros Hown Hkeys Hkey Hskip Hcap Hbase.
  rewrite (H.rust_hash_lookup_exact m key skip base Hown Hskip Hcap Hbase).
  unfold hash_access, H.ref_hash_lookup.
  rewrite (hash_slot_exact m key Hown Hkeys Hkey Hcap).
  destruct (H.seq_lookup m key) as [i|] eqn:Hs; [|reflexivity].
  unfold H.seq_lookup in Hs. apply H.seq_lookup_aux_some in Hs as [Hi _].
  cbn [option_map value_pointer]. unfold u64, bits.
  rewrite N.mod_small by lia. reflexivity.
Qed.

Corollary sail_miss_no_slot0_read m key skip base :
  H.hash_ownership m -> keys32 m -> key < 2 ^ 32 ->
  (forall i, skip i = true -> H.hit_at m key i = false) ->
  (H.map_entries m <= 256)%nat -> base + N.of_nat (H.map_entries m) * 8 < 2 ^ 64 ->
  H.seq_lookup m key = None ->
  hash_access m key base = (None, H.AccessNone) /\
  xdp_lookup_hash m key base = 0 /\
  H.rust_hash_lookup m key skip base = (None, H.AccessNone).
Proof.
  intros Hown Hkeys Hkey Hskip Hcap Hbase Hnone.
  rewrite (sail_hash_lookup_exact m key skip base Hown Hkeys Hkey Hskip Hcap Hbase).
  rewrite (H.rust_hash_lookup_miss_no_slot0_read m key skip base Hown Hskip Hcap Hbase Hnone).
  unfold xdp_lookup_hash. rewrite (hash_slot_exact m key Hown Hkeys Hkey Hcap), Hnone.
  repeat split; reflexivity.
Qed.

Theorem hash_lookup_ignores_values m key base i v :
  xdp_lookup_hash (H.write_value m i v) key base = xdp_lookup_hash m key base.
Proof. reflexivity. Qed.

Theorem helper_hash_miss l site lo hi x :
  let m := table (after x) in
  is_array l = false -> H.hash_ownership m -> keys32 m -> (H.map_entries m <= 256)%nat ->
  H.seq_lookup m (u32 (answer x)) = None ->
  let h := finish_lookup l site lo hi x in
  answer (reply h) = 0 /\ width (event2 h) = 0 /\ last_ptr (after (reply h)) = 0 /\
  table (after (reply h)) = m.
Proof.
  intros m Hhash Hown Hkeys Hcap Hnone.
  assert (Hkey : u32 (answer x) < 2 ^ 32) by (apply N.mod_upper_bound; discriminate).
  unfold finish_lookup, lookup_ptr, lookup_slot. rewrite Hhash.
  subst m. rewrite (hash_slot_exact _ _ Hown Hkeys Hkey Hcap), Hnone.
  repeat split; reflexivity.
Qed.

(* The platform profile and the guarded Jib reductions. *)
Theorem pmp_refines hw access a w :
  R.pmp_disabled_guard (V.priv hw) (N.to_nat (R.let_pmp_count (V.lets hw))) (V.pmp hw) ->
  V.pmp_allows hw access a w =
  R.upstream_pmp_check (V.priv hw) access (V.pmp hw) a w 0.
Proof.
  intro H. rewrite <- (R.off_pmp_exact _ access _ a w _ H).
  unfold V.pmp_allows. destruct (N.to_nat (R.let_pmp_count (V.lets hw))); reflexivity.
Qed.

Theorem pma_refines hw rest a w :
  V.regions hw = V.main_ram :: rest -> 1 <= w <= 8 -> a <= 2 ^ 32 - w ->
  V.pma_allows hw a w = true /\
  R.matching_pma_region (V.regions hw) a w = Some V.main_ram.
Proof.
  intros Hrs Hw Ha.
  assert (Hp : a < 2 ^ 34) by lia.
  assert (Hg : R.covered_guard (V.main_ram :: rest) a w).
  { cbn [R.covered_guard V.main_ram R.pma_base R.pma_size]. auto. }
  destruct (R.first_pma_exact _ _ _ _ Hg) as [Hfirst _].
  unfold V.pma_allows. rewrite Hrs, Hfirst, (proj2 (N.ltb_lt _ _) Hp).
  split; reflexivity.
Qed.

Theorem alignment_refines hw a w :
  w = 1 \/ w = 2 \/ w = 4 \/ w = 8 ->
  V.alignment hw a w = R.fast_mag_pma_check (V.misaligned hw) a w.
Proof. intro Hw. rewrite R.aligned_mag_exact by assumption. reflexivity. Qed.

Theorem record_fragment_refines s a w :
  a < 2 ^ 64 -> R.req_addr s < 2 ^ 64 ->
  V.record_fragment s a w = R.fast_record_fragment s a w.
Proof. intros. symmetry. apply R.first_fragment_exact; assumption. Qed.

Theorem fragment_assembly_refines s off w v :
  V.put_fragment s off w v = R.insert_fragment_bytes s (Some off) w v.
Proof. reflexivity. Qed.

Theorem end_request_refines s expected :
  V.end_request s expected = R.rv32_end_request s expected.
Proof. reflexivity. Qed.

Lemma writes_aborted s fs :
  R.req_kind s = R.ReqUnsupported ->
  R.req_kind (V.writes s fs) = R.ReqUnsupported.
Proof.
  revert s. induction fs as [|[[a w] v] rest IH]; intros s Hbad; [assumption|].
  cbn [V.writes]. apply IH. unfold V.write_ram. rewrite Hbad.
  destruct (width_ok w); reflexivity.
Qed.

Lemma reads_aborted win read fetch s fs :
  R.req_kind s = R.ReqUnsupported ->
  R.req_kind (fst (V.reads win read fetch s fs)) = R.ReqUnsupported.
Proof.
  intro Hbad. destruct fs as [|[a w] rest]; [exact Hbad|].
  cbn [V.reads]. unfold V.read_ram. rewrite Hbad.
  destruct fetch, (width_ok w); reflexivity.
Qed.

(* On an invalid prefix the reduction's raw record_fragment loop may still
   change mask/data.  Actual RAM callbacks already reject the invalid kind.
   Compare registers exactly until abort, and the invalid kind thereafter. *)
Definition same_request s t : Prop :=
  s = t \/ (R.req_kind s = R.ReqUnsupported /\ R.req_kind t = R.ReqUnsupported).

Lemma ram_store_record s a w v :
  R.req_kind s = R.ReqStore -> width_ok w = true ->
  fst (V.write_ram s true a w v) =
  let '(r, off) := R.upstream_record_fragment s a w in R.insert_fragment_bytes r off w v.
Proof.
  intros Hkind Hw. unfold V.write_ram. rewrite Hkind, Hw.
  change (V.record_fragment s a w) with (R.upstream_record_fragment s a w).
  destruct (R.upstream_record_fragment s a w) as [r [off|]]; reflexivity.
Qed.

Lemma raw_store_kind s a w r off :
  R.req_kind s = R.ReqStore ->
  R.upstream_record_fragment s a w = (r, off) ->
  R.req_kind r = R.ReqStore \/ R.req_kind r = R.ReqUnsupported.
Proof.
  intros Hk H. unfold R.upstream_record_fragment in H.
  destruct (N.ltb _ _) in H; [injection H as <- _; right; reflexivity|].
  destruct (negb _) in H; injection H as <- _; [right; reflexivity|left; exact Hk].
Qed.

Theorem writes_refine_registers s fs :
  (R.req_kind s = R.ReqStore \/ R.req_kind s = R.ReqUnsupported) ->
  Forall (fun f => width_ok (snd (fst f)) = true) fs ->
  same_request (V.writes s fs)
    (fst (R.run_fragments R.upstream_record_fragment R.insert_fragment_bytes s fs)).
Proof.
  intros Hkind Hall. revert s Hkind.
  induction Hall as [|[[a w] v] rest Hw Hall IH]; intros s Hkind; [left; reflexivity|].
  destruct Hkind as [Hgood|Hbad].
  - cbn [V.writes R.run_fragments]. rewrite (ram_store_record s a w v Hgood Hw).
    destruct (R.upstream_record_fragment s a w) as [r off] eqn:Hr.
    specialize (IH (R.insert_fragment_bytes r off w v)).
    assert (Hk : R.req_kind (R.insert_fragment_bytes r off w v) = R.req_kind r)
      by (destruct off; reflexivity).
    rewrite Hk in IH. specialize (IH (raw_store_kind _ _ _ _ _ Hgood Hr)).
    destruct (R.run_fragments _ _ _ rest); exact IH.
  - right. split; [now apply writes_aborted|].
    apply R.run_fragments_unsupported_stays_unsupported; [intros st [o|] n p; reflexivity|exact Hbad].
Qed.

Lemma same_request_end s t v :
  same_request s t -> V.end_request s v = R.rv32_end_request t v.
Proof.
  intros [-> | [Hs Ht]]; [reflexivity|].
  rewrite end_request_refines, (R.end_request_unsupported_aborts s v Hs),
    (R.end_request_unsupported_aborts t v Ht). reflexivity.
Qed.

Theorem writes_refine_fast_end s fs expected :
  (R.req_kind s = R.ReqStore \/ R.req_kind s = R.ReqUnsupported) ->
  Forall (fun f => width_ok (snd (fst f)) = true) fs ->
  R.req_addr s < 2 ^ 64 ->
  (forall a w p, In (a, w, p) fs -> a < 2 ^ 64) ->
  V.end_request (V.writes s fs) expected =
  R.rv32_end_request
    (fst (R.run_fragments R.fast_record_fragment R.insert_fragment_bytes s fs)) expected.
Proof.
  intros Hk Hw Ha Hfs.
  rewrite (same_request_end _ _ expected (writes_refine_registers s fs Hk Hw)).
  pose proof (R.first_fragment_list_and_end_request_exact R.insert_fragment_bytes
    s fs expected R.insert_fragment_bytes_preserves_addr Ha Hfs) as H.
  destruct (R.run_fragments R.fast_record_fragment _ _ _) as [f fs1].
  destruct (R.run_fragments R.upstream_record_fragment _ _ _) as [u fs2].
  destruct H as [_ [_ Heq]]. symmetry. exact Heq.
Qed.

(* Embed a completed flat request into the actual RouteBBridge contract.
   A begin_request is a separate transition, not a continuation of an
   aborted fragment sequence. *)
Definition completed_state s (c : V.Completion Bytes) :=
  B.mkRouteBState (B.rb_pc s) (B.rb_priv s) (B.rb_mstatus s)
    (B.rb_pmp_entries s) (B.rb_pma_regions s) (B.rb_lets s) (V.final_memory c)
    (B.rb_map s) (V.latched (V.final_port c)) (B.rb_branch_cond s)
    (B.rb_last_lookup s) (B.rb_last_bytes s) (B.rb_last_mag s)
    (B.rb_last_pma s) (V.last_end c).

Lemma completion_post s seen r expected :
  (R.req_kind (B.rb_req s) = R.ReqUnsupported -> R.req_kind r = R.ReqUnsupported) ->
  B.request_post s
    (completed_state s (V.complete V.flat_write (B.rb_mem s) seen r expected)).
Proof.
  intro Hbad. unfold B.request_post, completed_state, V.complete.
  cbn [B.rb_last_end_req B.rb_req B.rb_mem V.last_end V.final_port V.latched V.final_memory].
  split.
  - intro H. apply R.end_request_unsupported_aborts, Hbad, H.
  - intro H. rewrite H. repeat split; reflexivity.
Qed.

Theorem sail_store_request_post s seen fs expected :
  B.request_post s (completed_state s
    (V.complete V.flat_write (B.rb_mem s) seen (V.writes (B.rb_req s) fs) expected)).
Proof. apply completion_post, writes_aborted. Qed.

Theorem sail_read_request_post s seen win read fetch fs expected :
  B.request_post s (completed_state s
    (V.complete V.flat_write (B.rb_mem s) seen
      (fst (V.reads win read fetch (B.rb_req s) fs)) expected)).
Proof. apply completion_post, reads_aborted. Qed.

Theorem abort_preserves_memory {M} (write : M -> N -> N -> N -> M) m seen r expected :
  R.rv32_end_request r expected = R.EndAbort ->
  let c := V.complete write m seen r expected in
  V.final_memory c = m /\ V.phase (V.final_port c) = V.ReqUnsupported /\
  R.req_kind (V.latched (V.final_port c)) = R.ReqUnsupported /\
  R.req_aborted (V.latched (V.final_port c)) = true.
Proof.
  intro H. unfold V.complete. rewrite end_request_refines, H. repeat split; reflexivity.
Qed.

Theorem commit_store_truncates mem seen r expected :
  R.req_kind r = R.ReqStore -> 1 <= R.req_width r ->
  R.req_mask r = R.byte_mask8 (R.req_width r) -> R.req_data r = expected ->
  let c := V.complete V.flat_write mem seen r expected in
  let v := expected mod 2 ^ (8 * R.req_width r) in
  V.last_end c = R.EndOkStoreCommit (R.req_addr r) (R.req_width r) v /\
  V.final_memory c =
    R.write_bytes_phys mem (R.req_addr r) (R.encode_le_bytes (N.to_nat (R.req_width r)) v) /\
  V.latched (V.final_port c) = r.
Proof.
  intros Hk Hw Hm Hd. unfold V.complete. rewrite end_request_refines.
  unfold R.rv32_end_request. rewrite Hk, Hm, Hd, !N.eqb_refl, (proj2 (N.ltb_ge _ _) Hw).
  repeat split; reflexivity.
Qed.

Theorem flat_commit_refines mem r v :
  R.req_addr r < 2 ^ 32 ->
  V.commit V.flat_write mem (V.end_request r v) = B.commit_store_fast mem (R.rv32_end_request r v).
Proof.
  intro Ha. rewrite end_request_refines. unfold R.rv32_end_request.
  destruct (_ || _ || _); [reflexivity|].
  destruct (R.req_kind_eqb _ _); [|reflexivity].
  destruct (N.ltb _ _); [reflexivity|].
  unfold B.commit_store_fast, R.translate_bare. rewrite (N.mod_small _ _ Ha). reflexivity.
Qed.

Theorem xdp_store_abort l m win p a n v fs :
  let c := V.data_request l m win p a n (Some v) fs in
  V.last_end c = R.EndAbort -> after (V.final_memory c) = m.
Proof.
  cbn [V.data_request V.complete V.last_end V.final_memory].
  intro H. rewrite H. reflexivity.
Qed.

(* Nontrivial boundary probes. *)
Example store_out_of_order :
  let p := V.begin_request V.idle 64 4 R.ReqStore in
  let r := V.writes (V.latched p) [(66, 2, 0x1234); (64, 1, 0xab); (65, 1, 0xcd)] in
  V.end_request r 0x1234cdab = R.EndOkStoreCommit 64 4 0x1234cdab.
Proof. reflexivity. Qed.

Example overlap_cannot_recommit :
  let p := V.begin_request V.idle 64 2 R.ReqStore in
  let r := V.writes (V.latched p) [(64, 1, 0xab); (64, 1, 0xab); (65, 1, 0xcd)] in
  V.end_request r 0xcdab = R.EndAbort.
Proof. reflexivity. Qed.

Example second_load_uses_latched_word :
  let win := V.window 0 0 4 in
  let p := V.begin_request V.idle 64 4 R.ReqLoad in
  let '(s, lo) := V.read_ram win (fun _ _ => 0xddccbbaa) (V.latched p) false true 64 2 in
  let '(t, hi) := V.read_ram win (fun _ _ => 0) s false true 66 2 in
  (lo, hi, V.end_request t 0xddccbbaa) = (0xbbaa, 0xddcc, R.EndOkNoCommit).
Proof. reflexivity. Qed.

(* Executable witnesses use the stage-1 semantics.  A blocked prefix or a
   timeout never fabricates a terminal history. *)
Fixpoint play (A : S.SailArch) (choices : list (S.ArchChoice A)) (s : S.ArchState A)
    : option (S.JointHistory (S.ArchPayload A) (S.ArchProvenance A)) :=
  match choices with
  | [] => None
  | c :: rest =>
      match S.step A s c with
      | S.StepNormal events t => option_map (S.append_events events) (play A rest t)
      | S.StepFinish events a _ => Some (S.mkHistory events (S.OutFinish a))
      | S.StepFault events k off w _ => Some (S.mkHistory events (S.OutFault k off w))
      | S.StepUnsupported _ => None
      end
  end.

Lemma play_sound A cs s h :
  play A cs s = Some h ->
  (exists t, S.ExecPrefix A (length cs) s h t) /\ S.is_terminal (S.hist_outcome h) = true.
Proof.
  revert s h. induction cs as [|c rest IH]; intros s h Hrun; [discriminate|].
  cbn [play] in Hrun. cbn [length].
  destruct (S.step A s c) as [events t|events action t|events k off w t|reason] eqn:Hstep.
  - destruct (play A rest t) as [tail|] eqn:Ht; [|discriminate].
    injection Hrun as <-. destruct (IH _ _ Ht) as [[last Hlast] Hterminal].
    split; [exists last; eapply S.ExecNormal; eauto|exact Hterminal].
  - injection Hrun as <-. split; [exists t; eapply S.ExecFinish; eauto|reflexivity].
  - injection Hrun as <-. split; [exists t; eapply S.ExecFault; eauto|reflexivity].
  - discriminate.
Qed.

Theorem play_complete_history A u cs h :
  S.legal_input A u -> play A cs (S.init_state A u) = Some h -> S.O_P A u h.
Proof.
  intros Hlegal Hrun. destruct (play_sound _ _ _ _ Hrun) as [[t Hexec] Hterm].
  exists (length cs), t. split; [split; assumption|assumption].
Qed.

(* Shared concrete layout: a single present hash entry at slot zero. *)
Definition demo_layout := layout 0x1000 4096 0x3000 0x5000 0 0 0x8000 0x9000 17 false 4 true.
Definition demo_table := H.mkMapState 1 (fun _ => true) (fun _ => 42) (fun _ => 2)
                                     (fun _ => 0%nat).
Definition demo_mem :=
  memory (fun i => if i =? 0 then 2 else 0) 8 (fun _ => 0) (fun _ => 0)
         (fun _ => false) (fun _ => 0) demo_table 0 0.

Lemma demo_memory_legal : legal_memory demo_layout demo_mem.
Proof.
  unfold legal_memory, demo_layout, demo_mem, demo_table, H.hash_ownership.
  cbn [packet_len packet_extent stack_top ro_len last_ptr map_base value_width values_base
       table H.map_entries H.map_keys H.map_owner H.map_present is_array].
  repeat split; try reflexivity; try (intros; lia).
  all: repeat apply Forall_cons; try apply Forall_nil; try (unfold disjoint; left);
    vm_compute; discriminate.
Qed.

(* r2 <- r10 - 4; store key; LDDW bound handle; call lookup; load [r0]; exit. *)
Definition ebpf_program pc :=
  match pc with
  | 0 => Some (E.instruction 0xa2bf 0 (Some (E.Move 2 (E.Register 10))) E.Unbound)
  | 8 => Some (E.instruction 0xfffffffc00000207 0 (Some (E.Add 2 (E.Immediate (-4)))) E.Unbound)
  | 16 => Some (E.instruction 0x2a00000262 0 (Some (E.Store 2 0 E.MemWord (E.Immediate 42))) E.Stack)
  | 24 => Some (E.instruction 0x800000001118 0 (Some (E.Lddw 1 E.MapFd)) E.Unbound)
  | 40 => Some (E.instruction 0x100000085 0 (Some (E.Helper E.StaticID 1)) E.Stack)
  | 48 => Some (E.instruction 0x61 0 (Some (E.Load 0 0 0 E.MemWord false)) E.LastLookup)
  | 56 => Some (E.instruction 0x95 0 (Some E.Exit) E.Unbound)
  | _ => None
  end.
Definition ebpf_regs (i : nat) := if Nat.eqb i 1 then 0x3000 else if Nat.eqb i 10 then 0x5000 else 0.
Definition ebpf_demo := entry (E.config demo_layout 0x8000 ebpf_program) 0 ebpf_regs demo_mem.
Definition ebpf_history :=
  S.mkHistory
    (occurrences (source 0 40 0x100000085 0) 0
       [Request (call 1 0x8000 0x4ffc) 0x4e00 0x5000;
        KeyRead 3 0x4ffc (sub64 0x4ffc 0x5000) 42 quiet;
        Notice 5 0x9000 (observation 7 0 1 0 17 42)] ++
     occurrences (source 0 48 0x61 0) 0 [Notice 5 0x9000 (observation 8 0 4 2 17 42)] ++
     occurrences (source 0 56 0x95 0) 0 [Notice 0 0 (emit 1 0 0 2)])
    (S.OutFinish (action_code XDP_PASS)).

Theorem ebpf_lookup_to_exit : S.O_P ebpf_sail_arch ebpf_demo ebpf_history.
Proof.
  apply (play_complete_history ebpf_sail_arch ebpf_demo (repeat tt 7)).
  - change (ebpf_legal ebpf_demo). unfold ebpf_legal.
    repeat first [exact demo_memory_legal | reflexivity | split].
    eexists. reflexivity.
  - vm_compute. reflexivity.
Qed.

Definition demo_hardware :=
  V.hardware (R.mkRv32Lets 16 0) R.PrivMachine
    (fun _ => R.mkPmpEntry 0 (fun _ _ => R.PmpNoMatch)) [V.main_ram]
    (fun _ _ => R.MagErr 4).

(* lw a1,0(a0); lw a0,0(a1); sw a0,4(a1); jalr zero,0(ra). *)
Definition rv32_program pc :=
  match pc with
  | 0 => Some (V.instruction 0x52583 4 (V.Load 11 10 0 4 true [(0, 4)]) false false)
  | 4 => Some (V.instruction 0x5a503 4 (V.Load 10 11 0 4 true [(0, 4)]) false false)
  | 8 => Some (V.instruction 0xa5a223 4 (V.Store 10 11 4 4 [(0, 4)]) false false)
  | 12 => Some (V.instruction 0x8067 4 (V.Jalr 0 1 0) false false)
  | _ => None
  end.
Definition rv32_regs (i : nat) :=
  match i with 1%nat => 0xfffffffe | 2%nat => 0x5000 | 10%nat => 0x3000 | _ => 0 end.
Definition rv32_demo :=
  entry (V.config demo_layout demo_hardware 0 false false false rv32_program) 0 rv32_regs demo_mem.
Definition rv32_history :=
  S.mkHistory
    (occurrences (source 1 8 0xa5a223 4) 0 [Notice 1 0x1004 (emit 2 4 4 2)] ++
     occurrences (source 1 12 0x8067 4) 0 [Notice 0 0 (emit 1 0 0 2)])
    (S.OutFinish (action_code XDP_PASS)).

Theorem rv32_memory_to_exit : S.O_P rv32_sail_arch rv32_demo rv32_history.
Proof.
  apply (play_complete_history rv32_sail_arch rv32_demo (repeat tt 4)).
  - change (rv32_legal rv32_demo). unfold rv32_legal.
    repeat first [exact demo_memory_legal | reflexivity | split]; eexists; reflexivity.
  - vm_compute. reflexivity.
Qed.

Definition fault_program pc :=
  match pc with
  | 0 => Some (E.instruction 0x1061 0 (Some (E.Load 0 1 0 E.MemWord false)) E.ContextBytes)
  | 8 => Some (E.instruction 0x80071 0 (Some (E.Load 0 0 8 E.MemByte false)) E.Packet)
  | _ => None
  end.
Definition fault_demo := entry (E.config demo_layout 0x8000 fault_program) 0 ebpf_regs demo_mem.
Definition fault_history :=
  S.mkHistory (occurrences (source 0 8 0x80071 0) 0 [Notice 1 0x1008 (emit 4 8 1 0)])
              (S.OutFault 4 8 1).

Theorem ebpf_packet_fault : S.O_P ebpf_sail_arch fault_demo fault_history.
Proof.
  apply (play_complete_history ebpf_sail_arch fault_demo (repeat tt 2)).
  - change (ebpf_legal fault_demo). unfold ebpf_legal.
    repeat first [exact demo_memory_legal | reflexivity | split]; eexists; reflexivity.
  - vm_compute. reflexivity.
Qed.

(* The exact lookup result used by the eBPF adapter does not authorize a
   typed map access on a miss, even if the old slot zero contains a value. *)
Corollary ebpf_miss_denies_map_access l site lo hi x s slot ins a n writing :
  let m := table (after x) in
  is_array l = false -> H.hash_ownership m -> keys32 m -> (H.map_entries m <= 256)%nat ->
  H.seq_lookup m (u32 (answer x)) = None -> width_ok n = true ->
  let h := finish_lookup l site lo hi x in
  E.reason (E.check_request l (E.helper_return s slot ins h) E.LastLookup
              a n writing true false) = 0x26.
Proof.
  intros m Hhash Hown Hkeys Hcap Hnone Hw h.
  apply E.null_map_pointer_refused; [|exact Hw].
  exact (proj1 (proj2 (proj2 (helper_hash_miss l site lo hi x Hhash Hown Hkeys Hcap Hnone)))).
Qed.

Theorem store_request_matches_fast l m win p a n v fs :
  let s := V.latched (V.begin_request p a n R.ReqStore) in
  let fragments := V.pieces a v fs in
  R.req_addr s < 2 ^ 64 ->
  Forall (fun f => width_ok (snd f) = true) fs ->
  V.last_end (V.data_request l m win p a n (Some v) fs) =
  R.rv32_end_request
    (fst (R.run_fragments R.fast_record_fragment R.insert_fragment_bytes s fragments))
    (low_bytes n v).
Proof.
  intros s fragments Ha Hfs. apply writes_refine_fast_end; [| |exact Ha|].
  - unfold s, V.begin_request. destruct (_ || _ || _); [right|left]; reflexivity.
  - unfold fragments, V.pieces. rewrite Forall_map. eapply Forall_impl; [|exact Hfs].
    intros [i w] H. exact H.
  - intros addr w payload Hin. apply in_map_iff in Hin as [[off size] [Heq _]].
    injection Heq as <- _ _. apply N.mod_upper_bound. discriminate.
Qed.

Example slot_zero_hit_and_miss :
  (hash_access demo_table 42 0x9000, hash_access demo_table 43 0x9000) =
  ((Some 0, H.AccessValueAt 0x9000), (None, H.AccessNone)).
Proof. vm_compute. reflexivity. Qed.

Example array_last_slot_and_limit :
  let l := layout 0x1000 4096 0x3000 0x5000 0 0 0x8000 0x9000 17 true 4 true in
  let t := H.mkMapState 256 (fun _ => false) (fun _ => 0) (fun _ => 0) (fun _ => 0%nat) in
  (lookup_ptr l t 255, lookup_ptr l t 256) = (0x97f8, 0).
Proof. reflexivity. Qed.

Example live_value_is_not_its_business_key :
  let m := remember_lookup demo_mem 0x9000 42 in
  let site := call 1 0x8000 0x9000 in
  let h := invoke_helper demo_layout m site 0x4e00 0x5000 0 in
  markers h =
    [Request site 0x4e00 0x5000;
     KeyRead 5 0x9000 0 2 (observation 8 0 4 2 17 42);
     Notice 5 0 (observation 7 0 0 0 17 2)].
Proof. vm_compute. reflexivity. Qed.

Example uninitialized_key_stops_before_lookup :
  let site := call 1 0x8000 0x4ffc in
  let h := invoke_helper demo_layout demo_mem site 0x4e00 0x5000 0 in
  (status (event (reply h)), event2 h, markers h) =
    (10, quiet, [Request site 0x4e00 0x5000; Notice 3 0x4ffc (emit 10 (sub64 0x4ffc 0x5000) 4 0)]).
Proof. reflexivity. Qed.

Example rv32_zero_helper_requires_token :
  let r := fun i => match i with
                    | 1%nat => 8 | 2%nat => 0x4ff0 | 10%nat => 1
                    | 11%nat => 0x8000 | 12%nat => 0x1000 | _ => 0 end in
  let g := V.gprs r 0 in
  let s token := V.state 4 g demo_mem V.idle (V.frame 0 0 true) 0 token 1 in
  let ins := V.instruction 0xe7 4 (V.Jalr 1 0 0) true false in
  let cfg := V.config demo_layout demo_hardware 0 false true false (fun _ => Some ins) in
  let step token := V.xdp_step cfg (s token) 1 in
  (code (step false), code (step true), V.pc (next (step true)),
   V.dirty (V.bank (next (step true))), V.prepared (next (step true))) =
  (5, 0, 8, 0xf003f8e2, false).
Proof. vm_compute. reflexivity. Qed.

Theorem rv32_prefix_preserves_pmp_count n s h t :
  S.ExecPrefix rv32_sail_arch n s h t ->
  R.let_pmp_count (V.lets (V.hw (fst t))) = R.let_pmp_count (V.lets (V.hw (fst s))).
Proof.
  intro Hex. pose proof (S.exec_prefix_preserves_lets _ _ _ _ _ Hex) as H.
  change (fst t = fst s) in H. now rewrite H.
Qed.

Theorem ebpf_prefix_preserves_map_handle n s h t :
  S.ExecPrefix ebpf_sail_arch n s h t ->
  E.map_handle (fst t) = E.map_handle (fst s).
Proof.
  intro Hex. pose proof (S.exec_prefix_preserves_lets _ _ _ _ _ Hex) as H.
  change (fst t = fst s) in H. now rewrite H.
Qed.

Theorem xdp_store_commit_refines l m win p a n v fs :
  let s := V.latched (V.begin_request p a n R.ReqStore) in
  let fragments := V.pieces a v fs in
  R.req_addr s < 2 ^ 64 ->
  Forall (fun f => width_ok (snd f) = true) fs ->
  let r := fst (R.run_fragments R.fast_record_fragment R.insert_fragment_bytes s fragments) in
  V.final_memory (V.data_request l m win p a n (Some v) fs) =
  V.commit (V.xdp_write l (V.code_word win)) (transfer m 0 0 0 quiet)
           (R.rv32_end_request r (low_bytes n v)).
Proof.
  intros s pieces Ha Hfs r. unfold r, pieces, s.
  rewrite <- (store_request_matches_fast l m win p a n v fs Ha Hfs). reflexivity.
Qed.

Example invalid_store_hole_is_not_a_write :
  let c := V.data_request demo_layout demo_mem (V.window 8 0xa5a223 4) V.idle
             0x1004 4 (Some 0x1020304) [(0, 1); (2, 2)] in
  (V.last_end c, packet (after (V.final_memory c)) 4, event (V.final_memory c)) =
  (R.EndAbort, 0, quiet).
Proof. reflexivity. Qed.

Example dirty_copy_cannot_be_consumed :
  let g := V.gprs rv32_regs 0x20 in
  let '(g', failed) := V.finish_copy (V.write_gpr g 5 0) 5 4 (V.dirty_read g 5) in
  let '(_, non_scratch) := V.finish_copy (V.write_gpr g' 10 0) 10 4 (V.dirty_read g' 5) in
  (failed, V.dirty_read g' 5, non_scratch) = (false, true, true).
Proof. reflexivity. Qed.
