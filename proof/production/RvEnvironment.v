From SailStdpp Require Import Base.
Require Import rv32_env_types rv32_env.
Lemma emit_outcome k o n v :
  exists ev : xdp_observation,
    xdp_emit k o n v = Interface.Next (Interface.RegWrite xdp_event None ev) Interface.Ret /\
    xdp_observation_kind ev = k /\ xdp_observation_offset ev = o /\
    xdp_observation_value ev = v.
Proof. eexists. repeat split; reflexivity. Qed.
Print Assumptions emit_outcome.
Print Assumptions xdp_access.
