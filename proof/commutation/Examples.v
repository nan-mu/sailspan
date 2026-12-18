From Stdlib Require Import List Strings.Byte Lia.
From Sailspan.commutation Require Import Traces Occurrences Memory Events
  Replay Behaviors Verdict Certificates Differences.
Import ListNotations.

Definition packet := Instance Packet 0 0.
Definition frame := Instance Stack 0 0.
Definition reused := Instance Stack 0 1.
Definition cursor := Instance Register 0 0.
Definition slot0 := Instance (MapValue 7) 0 0.
Definition slot1 := Instance (MapValue 7) 1 0.
Definition private := [packet; frame; reused; cursor].
Definition store tag r := Transfer tag (Access Write r [] []).
Definition load tag r := Transfer tag (Access Read r [] []).
Definition one o i b := Bytes o i b [].

Definition prefix := Bytes packet 0 x11 [x22].
Definition left := store 10 prefix.
Definition right := store 11 (one packet 2 x33).
Definition far := store 12 (one packet 3 x44).
Definition overlap := store 13 (Bytes packet 1 x55 [x66]).
Definition zero : memory := fun _ => x00.

Example touching_ranges :
  compare_trace private [left; right] [right; left] = true.
Proof. reflexivity. Qed.

Example overlapping_reads :
  independent private (load 10 prefix) (load 11 (one packet 1 x22)) = true.
Proof. reflexivity. Qed.

Example same_offset_fresh_lifetime :
  independent private (store 1 (one frame 0 x11)) (store 2 (one reused 0 x22)) = true.
Proof. reflexivity. Qed.

Example shared_is_ordered :
  independent private (store 1 (one slot0 0 x11)) (store 2 (one slot1 0 x22)) = false.
Proof. reflexivity. Qed.

Example exclusive_instances :
  independent [slot0;slot1] (store 1 (one slot0 0 x11)) (store 2 (one slot1 0 x22)) = true.
Proof. reflexivity. Qed.

Example overlap_changes_state :
  let a := [prefix] in let b := [Bytes packet 1 x55 [x66]] in
  update b (update a zero) (packet,1) = x55 /\
  update a (update b zero) (packet,1) = x22 /\
  compare_trace private [left; overlap] [overlap; left] = false.
Proof. repeat split. Qed.

(** Independent endpoints cannot reverse a chain through a third event. *)
Example transitive_blocker :
  independent private left right = true /\
  precedes event_dec (independent private) [left; overlap; right] (left,0) (right,0) /\
  compare_trace private [left; overlap; right] [right; overlap; left] = false.
Proof.
  split; [reflexivity|]. split; [|reflexivity].
  apply (via _ _ _ _ (overlap,0)); apply direct; unfold edge, present;
    vm_compute; repeat split; auto.
Qed.

Example conflict_witness :
  diagnose event_dec (independent private)
    [left; overlap; right] [right; overlap; left] = Some (left, overlap).
Proof. reflexivity. Qed.

Example equal_write_values_do_not_erase_labels :
  let a := store 1 prefix in let b := store 2 prefix in
  compare_trace private [a;b] [b;a] = false /\
  compare_trace private [a] [b] = false.
Proof. split; reflexivity. Qed.

Example preserve_payload :
  compare_trace private [left] [store 10 (Bytes packet 0 x11 [x23])] = false.
Proof. reflexivity. Qed.

Example one_occurrence_per_match :
  compare_trace private [left;right;left] [right;left;left] = true /\
  compare_trace private [left;right;left] [right;left] = false /\
  compare_trace private [left;overlap;left] [left;left;overlap] = false.
Proof. repeat split. Qed.

Definition index_byte := one cursor 0 x01.
Definition compute_index :=
  Transfer 20 (Access Read (one frame 0 x00) [] [index_byte]).
Definition indexed_store :=
  Transfer 21 (Access Write (one packet 1 x77) [index_byte] []).

Example private_read_supplies_index :
  separate (one frame 0 x00) (one packet 1 x77) = true /\
  independent private compute_index indexed_store = false /\
  check_reads [index_byte] zero = false /\
  check_reads [index_byte] (update [index_byte] zero) = true.
Proof. repeat split. Qed.

Example private_read_is_not_silent :
  compare_trace private [compute_index;indexed_store] [indexed_store] = false.
Proof. reflexivity. Qed.

Example index_within_block :
  byte_at prefix (packet,1) = Some x22 /\ byte_at prefix (packet,2) = None.
Proof. split; reflexivity. Qed.

Example synthesized_moves :
  synthesize event_dec (independent private)
    [left;right;far] [far;left;right] = Some [1;0].
Proof. reflexivity. Qed.

Example stale_index :
  verify event_dec (independent private) [1;1]
    [left;right;far] [far;left;right] = false.
Proof. reflexivity. Qed.

Example no_successor :
  execute (independent private) [1] [left;right] = None.
Proof. reflexivity. Qed.

Example blocked_after_first_move :
  execute (independent private) [0;1] [left;right;overlap] = None.
Proof. reflexivity. Qed.

Definition helper b := Barrier 31 (Helper 7 [[x01];[x02]] [prefix] [b] [] [x03]).
Definition input b := Barrier 32 (Environment 0 [b]).
Definition fault := Barrier 33 (Fault 2 [x00;x02] [prefix]).
Definition done := Barrier 34 (Return [x00]).

Example barriers :
  independent private (helper x00) right = false /\
  independent private (input x00) right = false /\
  independent private fault right = false /\
  independent private done right = false /\
  compare_trace private [helper x01] [helper x02] = false /\
  compare_trace private [input x01] [input x02] = false /\
  compare_trace private [fault] [Barrier 33 (Fault 2 [x00;x02] [])] = false.
Proof. repeat split. Qed.

Example no_steps_after_fault (ext : @contract unit) m t :
  ~ replay ext (Live m tt) [fault;right] t.
Proof.
  intro H. apply replay_cons in H as [s [F R]]. inversion F; subst.
  apply stopped_final in R; [destruct R as [N _]; discriminate|exact I].
Qed.

Example same_marginals_different_joint_results :
  compare_family private
    [[input x00; helper x00; done]; [input x01; helper x01; done]]
    [[input x00; helper x01; done]; [input x01; helper x00; done]] = false.
Proof. reflexivity. Qed.

Example unordered_paths_preserve_repetitions :
  compare_family private [[left;right;done];[fault]]
                         [[fault];[right;left;done];[fault]] = true.
Proof. reflexivity. Qed.

Example repeated_event_index :
  locate event_dec [left;right;left] (left,1) = 2 /\
  ~ present event_dec [left;right;left] (left,2).
Proof. split; [reflexivity|]. unfold present. change (~ 2 < 2). lia. Qed.

Example unresolved_and_empty :
  decide private (Complete [[done]]) (Pending Budget) = Unknown Second Budget /\
  decide private (Complete []) (Complete []) = Unknown First Empty.
Proof. split; reflexivity. Qed.

Example missing_on_first_side :
  decide private (Complete [[done]]) (Complete [[done];[fault]]) =
    Different Second [fault].
Proof. reflexivity. Qed.

Example equivalent_on_one_input :
  decide private (Complete [[left;right;done]]) (Complete [[right;left;done]]) =
    Equivalent.
Proof. reflexivity. Qed.

(** A private read feeds a register used to resolve another access. Even
    though their primary byte intervals are disjoint, reversing the two
    events makes the very first read of the cursor fail. *)
Example private_index_execution (ext : @contract unit) :
  let start := Live zero tt in
  (exists t, replay ext start [compute_index; indexed_store] t) /\
  (forall t, ~ replay ext start [indexed_store; compute_index] t).
Proof.
  simpl. split.
  - eexists. eapply more.
    + apply local; [apply check_reads_spec; reflexivity|intro q; reflexivity].
    + eapply more; [apply local; [apply check_reads_spec; reflexivity|intro q; reflexivity]|].
      apply idle.
  - intros t H. apply replay_cons in H as [s [X _]].
    inversion X; subst. match goal with R : matches _ _ |- _ =>
      apply check_reads_spec in R; discriminate end.
Qed.

(** A concrete external contract reads the packet. A helper result that is
    valid before the store is impossible after it. *)
Definition peek b := Barrier 40 (Helper 1 [] [] [b] [] []).
Definition peek_contract : @contract unit :=
  fun _ b m _ n _ => n = m /\ b = Helper 1 [] [] [m (packet,0)] [] [].

Example helper_reads_packet :
  let start := Live zero tt in
  (exists t, replay peek_contract start [peek x00; left] t) /\
  (forall t, ~ replay peek_contract start [left; peek x00] t).
Proof.
  simpl. split.
  - eexists. eapply more.
    + eapply boundary_step with (n := zero) (f := tt). split; reflexivity.
    + eapply more; [apply local; [apply check_reads_spec; reflexivity|intro q; reflexivity]|].
      apply idle.
  - intros t H. apply replay_cons in H as [s [X R]].
    apply replay_cons in R as [u [Y _]]. inversion X; subst. inversion Y; subst.
    match goal with
    | W : committed _ _ _, B : peek_contract _ _ _ _ _ _ |- _ =>
        destruct B as [_ B]; rewrite W in B; discriminate
    end.
Qed.
