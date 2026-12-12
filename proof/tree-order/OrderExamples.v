From Stdlib Require Import List Arith Lia Strings.Byte.
From Sailspan.commutation Require Import Events Memory Traces Visits Bridge.
Import ListNotations.

Definition buffer := Instance Packet 12 0.
Definition at_byte n := Bytes buffer n x01 [].
Definition first : list nat := [0;1;0;1;0].
Definition second : list nat := [0;1;1;0;0].
Example rank_one_crosses :
  changed first second (0,1) (1,1) /\
  ~ changed first second (0,1) (1,0) /\
  ~ changed first second (0,1) (1,2).
Proof. vm_compute. intuition lia. Qed.

Example counts_do_not_prove_order :
  map (fun n => count_occ Nat.eq_dec first n) [0;1] =
  map (fun n => count_occ Nat.eq_dec second n) [0;1] /\
  accepts vd (fun _ _ => false) (enumerate first) (enumerate second) = false.
Proof. split; reflexivity. Qed.

Example base_change :
  decode 16 8 4 4 24 = decode 24 8 4 4 32.
Proof. apply (layout_change 16 24 8 DataEnd). Qed.

Example incomplete_read : decode 17 8 4 1 25 = None.
Proof. reflexivity. Qed.
Example stale_end : decode 17 8 4 4 24 = None.
Proof. reflexivity. Qed.

Definition put i off := pure_write i (at_byte off).
Definition get i off := pure_read i (at_byte off).
Example adjacent_writes :
  compare_trace [buffer] [put 0 0;put 1 1] [put 1 1;put 0 0] = true.
Proof. reflexivity. Qed.
Example need_exclusivity :
  compare_trace [] [put 0 0;put 1 1] [put 1 1;put 0 0] = false.
Proof. reflexivity. Qed.
Example intervening_read :
  compare_trace [buffer] [put 0 0;get 2 0;put 1 1] [put 1 1;get 2 0;put 0 0] = false.
Proof. reflexivity. Qed.
Example overlapping_writes :
  compare_trace [buffer] [put 0 0;put 1 0] [put 1 0;put 0 0] = false.
Proof. reflexivity. Qed.
Example split_width :
  compare_trace [buffer] [pure_write 0 (Bytes buffer 0 x01 [x01])]
                         [put 1 0;put 2 1] = false.
Proof. reflexivity. Qed.
