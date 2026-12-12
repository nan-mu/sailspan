From SailStdpp Require Import Base.
Require Import rv32_xdp_types rv32_prefix.

(* The full model's address predicate reads the platform register before it
   considers the address interval. A legal caller must still establish the
   initialization and preservation of the None response. *)
Theorem disabled_terminal_window addr width :
  exists k : option (mword 34) -> M bool,
    within_htif_writable (Physaddr addr) width =
      Interface.Next (Interface.RegRead htif_tohost_base None) k /\
    k None = Interface.Ret false.
Proof. eexists. split; reflexivity. Qed.

Print Assumptions reset_textra_pure.
Print Assumptions disabled_terminal_window.
