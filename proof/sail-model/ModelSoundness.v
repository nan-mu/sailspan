(** Determinism of terminal histories and executable boundary regressions. *)
From Stdlib Require Import List NArith Bool ZArith.
From SailspanStage1 Require Import SailStep.
From SailspanModel Require Import XdpSail SailArchBridge.
Import ListNotations.
Open Scope N_scope.

Lemma terminal_play {T C : Type} (p : Image T C) n s h t :
  S.ExecPrefix (fixed_arch p) n s h t -> S.is_terminal (S.hist_outcome h) = true ->
  play (fixed_arch p) (repeat tt n) s = Some h.
Proof.
  induction 1 as [s|n s [] es t h r H _ IH|n s [] es a t H|n s [] es f i w t H];
    intro Hterminal; [discriminate| | |]; cbn [repeat play]; rewrite H.
  - rewrite (IH Hterminal). reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Section Determinism.
Context {T C : Type} (p q : Image T C).

(* The two successful runs need not have the same fuel. *)
Lemma play_unique (agree : forall s, fire p s = fire q s) n k s h g :
  play (fixed_arch p) (repeat tt n) s = Some h ->
  play (fixed_arch q) (repeat tt k) s = Some g -> h = g.
Proof.
  revert k s h g. induction n as [|n IH]; intros [|k] s h g; try discriminate.
  cbn [repeat play S.step fixed_arch]. rewrite agree.
  destruct (fire q s) as [es t|es a t|es f i w t|why]; [| | |discriminate].
  2-3: intros H G; injection H as <-; injection G as <-; reflexivity.
  destruct (play (fixed_arch p) (repeat tt n) t) as [x|] eqn:Hx; [|discriminate].
  destruct (play (fixed_arch q) (repeat tt k) t) as [y|] eqn:Hy; [|discriminate].
  rewrite (IH k t x y Hx Hy). intros H G. injection H as <-. injection G as <-. reflexivity.
Qed.

Lemma terminal_unique (agree : forall s, fire p s = fire q s) m h g :
  boot p m = boot q m ->
  S.O_P (fixed_arch p) m h -> S.O_P (fixed_arch q) m g -> h = g.
Proof.
  intros Hboot (n & t & [_ H] & Th) (k & r & [_ G] & Tg).
  change (S.ExecPrefix (fixed_arch q) k (boot q m) g r) in G. rewrite <- Hboot in G.
  exact (play_unique agree n k _ h g (terminal_play p n _ _ _ H Th)
                                    (terminal_play q k _ _ _ G Tg)).
Qed.
End Determinism.

(* Hardware, ABI, relocation sites and entry registers are fixed. Only
   pointwise equality of the raw slots is needed, never function equality
   or equality of externally supplied operation tags. *)
Theorem raw_words_determine_outcome l handle p q addr regs domain m h g :
  (forall pc, E.raw_at p pc = E.raw_at q pc) ->
  S.O_P (fixed_arch (ebpf_image (E.config l handle p) addr regs domain)) m h ->
  S.O_P (fixed_arch (ebpf_image (E.config l handle q) addr regs domain)) m g ->
  h = g.
Proof.
  intro H. apply terminal_unique; [|reflexivity].
  intro s. unfold ebpf_image, ebpf_step. cbn [fire E.program].
  rewrite (E.same_fetch p q _ (H (E.pc s))), (E.raw_words_determine_step _ _ p q s H).
  reflexivity.
Qed.

Theorem rv32_raw_words_determine_outcome l hw target jit zero e sites p q addr regs domain m h g :
  (forall pc, V.raw_at p pc = V.raw_at q pc) ->
  S.O_P (fixed_arch (rv32_image (V.config l hw target jit zero e sites p) addr regs domain)) m h ->
  S.O_P (fixed_arch (rv32_image (V.config l hw target jit zero e sites q) addr regs domain)) m g ->
  h = g.
Proof.
  intro H. apply terminal_unique; [|reflexivity].
  intro s. unfold rv32_image, rv32_step. cbn [fire V.program].
  rewrite (V.same_fetch p q _ (H (V.pc s))),
          (V.raw_words_determine_step _ _ _ _ _ _ _ p q s H).
  reflexivity.
Qed.

(* A valid first encoding is insufficient. A dirty return at the root or
   after a supported prefix cannot be packaged as a closed architecture. *)
Definition probe_image p := ebpf_image (E.config demo_layout 0x8000 p)
                                       0 ebpf_regs (fun _ => True).
Definition bare_exit := probe_image (fun _ => Some (E.instruction 0x95 0)).
Definition dirty_after_move := probe_image (fun pc =>
  Some (E.instruction (if pc =? 0 then 0x1000001b7 else 0x95) 0)).
Definition other_linear := rv32_image
  (rv32_config (fun _ => Some (V.instruction 0x33))) 0 rv32_regs (fun _ => True).

Example bare_exit_cannot_close : ~ exists p, artifact p = bare_exit.
Proof.
  intros ([i n [m L] H] & E0). cbn [artifact] in E0. subst i.
  specialize (H m L). destruct n; discriminate.
Qed.

Example dirty_after_move_cannot_close : ~ exists p, artifact p = dirty_after_move.
Proof.
  intros ([i n [m L] H] & E0). cbn [artifact] in E0. subst i.
  specialize (H m L). destruct n as [|[|n]]; discriminate.
Qed.

Example other_linear_cannot_close : ~ exists p, artifact p = other_linear.
Proof.
  intros ([i n [m L] H] & E0). cbn [artifact] in E0. subst i.
  destruct L as (_ & _ & _ & _ & _ & _ & _ & (ins & F & known & _) & _).
  injection F as <-. apply known. reflexivity.
Qed.

Definition move_one pc :=
  if pc =? 0 then Some (E.instruction 0x1000000b7 0)
  else if pc =? 8 then Some (E.instruction 0x95 0) else None.
Definition one_history :=
  S.mkHistory (occurrences (source 0 8 0x95 0) 0 [Notice 0 0 (emit 1 0 0 1)]) (S.OutFinish 1).

Lemma move_one_runs m :
  legal_memory demo_layout m -> S.O_P (fixed_arch (probe_image move_one)) m one_history.
Proof.
  intro L. apply (play_complete_history (fixed_arch (probe_image move_one)) m [tt; tt]).
  - change (inputs (probe_image move_one) m).
    repeat first [exact L | reflexivity | split]. do 2 eexists. split; reflexivity.
  - reflexivity.
Qed.

Theorem same_words_cannot_return_three p m h :
  (forall pc, E.raw_at move_one pc = E.raw_at p pc) ->
  S.O_P (fixed_arch (probe_image p)) m h ->
  h = one_history /\ S.hist_outcome h <> S.OutFinish 3.
Proof.
  intros Words Run.
  assert (L : legal_memory demo_layout m).
  { destruct Run as (n & t & [(_ & _ & _ & _ & _ & _ & L & _) _] & _). exact L. }
  assert (one_history = h).
  { eapply raw_words_determine_outcome; [exact Words|exact (move_one_runs m L)|exact Run]. }
  subst h. split; [reflexivity|discriminate].
Qed.

Example rv32_read_projection :
  option_map (fun h => map (fun e => S.site_pc (S.occ_site e)) (S.hist_events h))
    (play rv32_sail_arch (repeat tt 4) (rv32_init rv32_demo)) = Some [0;4;8;12].
Proof. vm_compute. reflexivity. Qed.

Example packet_key_source_survives :
  let site := call 1 0x8000 0x1000 in
  let h := invoke_helper demo_layout demo_mem site 0x4e00 0x5000 0 in
  markers h =
    [Request site 0x4e00 0x5000;
     KeyRead 1 0x1000 0 2 (emit packet_read 0 4 2);
     Notice 5 0 (observation 7 0 0 0 17 2)].
Proof. vm_compute. reflexivity. Qed.

(* A context flag selects whether to replace the copied context pointer
   with ctx->data. Both arrivals execute the same LDXW at byte PC 32. *)
Definition join_program pc :=
  match pc with
  | 0 => Some (E.instruction 0x12bf 0)
  | 8 => Some (E.instruction 0x81061 0)
  | 16 => Some (E.instruction 0x10015 0)
  | 24 => Some (E.instruction 0x1261 0)
  | 32 => Some (E.instruction 0x2061 0)
  | 40 => Some (E.instruction 0x95 0)
  | _ => None
  end.
Definition join_step s := E.xdp_step (E.config demo_layout 0x8000 join_program) s 0.
Definition join_arrival (use_data : bool) :=
  let m := with_ctx demo_mem (fun i => if use_data && (i =? 8) then 1 else 0) in
  let advance := fun s => next (join_step s) in
  Nat.iter (if use_data then 4%nat else 3%nat) advance (E.initial 0 ebpf_regs m).

Theorem same_pc_path_authority :
  let a := join_arrival false in let b := join_arrival true in
  E.pc a = 32 /\ E.pc b = 32 /\
  E.authority a 2%nat = E.ContextBytes /\ E.authority b 2%nat = E.Packet /\
  trace (join_step a) = [Notice 2 0x3000 (emit context_read 0 4 0x1000)] /\
  trace (join_step b) = [Notice 1 0x1000 (emit packet_read 0 4 2)].
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem miss_clears_return_authority l site lo hi x s slot a n writing :
  let m := table (after x) in
  is_array l = false -> H.hash_ownership m -> keys32 m -> (H.map_entries m <= 256)%nat ->
  H.seq_lookup m (u32 (answer x)) = None -> width_ok n = true ->
  let t := E.helper_return s slot (finish_lookup l site lo hi x) in
  E.authority t 0%nat = E.Unbound /\
  E.reason (E.check_request l t (E.authority t 0%nat) a n writing true false) = 0x21.
Proof.
  intros m Hhash Hown Hkeys Hcap Hnone Hw t.
  pose proof (proj1 (helper_hash_miss l site lo hi x Hhash Hown Hkeys Hcap Hnone)) as Null.
  assert (B : E.authority t 0%nat = E.Unbound).
  { unfold t, E.helper_return. cbn [E.advance E.authority Nat.eqb]. now rewrite Null. }
  rewrite B. split; [reflexivity|now apply E.unbound_refused].
Qed.

(* The LDDW words differ only in the pseudo-source field. An untyped
   scalar cannot stand in for the same numeric handle. *)
Definition handle_program (bound : bool) pc :=
  match pc with
  | 0 => Some (E.instruction 0x1261 0)
  | 8 => Some (E.instruction (if bound then 0x800000001118 else 0x800000000118) 0)
  | 24 => Some (E.instruction 0x100000085 0)
  | _ => None
  end.
Definition handle_probe bound :=
  let step := fun s => E.xdp_step (E.config demo_layout 0x8000 (handle_program bound)) s 0 in
  let s := next (step (next (step (E.initial 0 ebpf_regs demo_mem)))) in
  let h := step s in
  (E.reg s 1, E.reg s 2, code h, trace h).

Example scalar_is_not_a_map_handle :
  let site := call 1 0x8000 0x1000 in
  handle_probe true =
    (0x8000, 0x1000, 0,
      [Request site 0x4e00 0x5000;
       KeyRead 1 0x1000 0 2 (emit packet_read 0 4 2);
       Notice 5 0 (observation 7 0 0 0 17 2)]) /\
  handle_probe false =
    (0x8000, 0x1000, 5,
      [Request site 0x4e00 0x5000; Notice 0 0x1000 (emit 5 0 0 0x100000085)]).
Proof. vm_compute. split; reflexivity. Qed.

Example end_field_cannot_grant_packet_access :
  let b := E.loaded_binding E.ContextBytes 4 4 in
  let s := E.initial 0 ebpf_regs demo_mem in
  b = E.PacketEnd /\ E.offset_binding b = E.Unbound /\
  E.reason (E.check_request demo_layout s b 0x1000 4 false true false) = 0x21.
Proof. repeat split; reflexivity. Qed.
