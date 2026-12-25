(** Nonempty instances of the original EndToEnd.ready predicate. *)
From Stdlib Require Import List NArith.
From SailspanStage1 Require Import SailStep LocalStep ForwardForest.
From SailspanModel Require XdpSail SailArchBridge ClosedForest ModelSoundness.
From SailspanEndToEnd Require Import EndToEnd.
Import ListNotations SailStep LocalStep ForwardForest.
Module SA := SailArchBridge.
Module CF := ClosedForest.

Section Witness.
Context {T C : Type} (p : SA.ClosedImage T C).
Local Abbreviation A := (SA.sail_arch p).

Theorem image_complete (abi : AbiKind) : complete A (CF.closed_forest p).
Proof.
  destruct (CF.closed_forest_shape p) as [W [P _]].
  split; [|now split].
  exists unit, T, (CF.direct_dispatch (SA.artifact p) abi), (CF.no_deferrals (SA.artifact p)).
  apply CF.closed_forward_run.
Qed.

Definition on_inputs {U : Type} (data : U -> XdpSail.Memory) :=
  Program U A data (CF.closed_forest p) (replay A).

Lemma on_inputs_ready {U} (abi : AbiKind) (data : U -> XdpSail.Memory) :
  (forall u, legal_input A (data u)) -> ready (on_inputs data).
Proof.
  intro L. split; [apply (image_complete abi)|].
  intro u. split; [exact (L u)|apply replay_faithful].
Qed.

(* The outer domain includes every legal backing memory. Construction of
   the worklist above never assumes that the outer caller chose a sample. *)
Definition all_inputs := {m : XdpSail.Memory | legal_input A m}.
Definition full_program := on_inputs (@proj1_sig _ (legal_input A)).

Lemma full_ready (abi : AbiKind) : ready full_program.
Proof. apply (on_inputs_ready abi). intros [m H]. exact H. Qed.

Theorem every_input_reaches_leaf (abi : AbiKind) (u : all_inputs) :
  exists h, native full_program u h /\ active full_program u h.
Proof.
  destruct (CF.closed_forest_shape p) as [_ [_ (lf & L & G)]].
  set (h := mkHistory (node_events A lf (proj1_sig u)) (node_outcome A lf (proj1_sig u))).
  assert (N : native full_program u h).
  { apply (leaves_exact _ _ (image_complete abi)). split; [exact (proj2_sig u)|].
    exists lf. rewrite L, G. split; [now left|]. split; [exact (proj2_sig u)|reflexivity]. }
  exists h. split; [exact N|]. apply (active_exact _ (full_ready abi)). exact N.
Qed.
End Witness.

Theorem ebpf_complete : complete SA.ebpf_sail_arch (CF.closed_forest SA.ebpf_closed).
Proof. exact (image_complete SA.ebpf_closed AbiEbpf). Qed.

Theorem rv32_complete : complete SA.rv32_sail_arch (CF.closed_forest SA.rv32_closed).
Proof. exact (image_complete SA.rv32_closed AbiRv32Registers). Qed.

Definition ebpf_native_program := full_program SA.ebpf_closed.
Definition rv32_native_program := full_program SA.rv32_closed.

Theorem ebpf_ready : ready ebpf_native_program.
Proof. exact (full_ready SA.ebpf_closed AbiEbpf). Qed.

Theorem rv32_ready : ready rv32_native_program.
Proof. exact (full_ready SA.rv32_closed AbiRv32Registers). Qed.

Theorem both_ready_with_histories :
  ready ebpf_native_program /\ ready rv32_native_program /\
  (exists u, active ebpf_native_program u SA.ebpf_history) /\
  (exists u, active rv32_native_program u SA.rv32_history).
Proof.
  split; [exact ebpf_ready|]. split; [exact rv32_ready|]. split.
  - exists (exist _ SA.ebpf_demo SA.ebpf_demo_legal).
    apply (active_exact _ ebpf_ready). exact SA.ebpf_lookup_to_exit.
  - exists (exist _ SA.rv32_demo (SA.rv32_packet_legal true)).
    apply (active_exact _ rv32_ready). exact SA.rv32_memory_to_exit.
Qed.

Theorem fault_ready_with_history :
  ready (full_program SA.fault_closed) /\
  exists u, active (full_program SA.fault_closed) u SA.fault_history.
Proof.
  pose proof (full_ready SA.fault_closed AbiEbpf) as R.
  split; [exact R|]. exists (exist _ SA.fault_demo SA.fault_legal).
  apply (active_exact _ R). exact SA.ebpf_packet_fault.
Qed.

Print Assumptions ebpf_complete.
Print Assumptions rv32_complete.
Print Assumptions ebpf_ready.
Print Assumptions rv32_ready.
Print Assumptions both_ready_with_histories.
Print Assumptions fault_ready_with_history.
