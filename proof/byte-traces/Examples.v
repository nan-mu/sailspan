From Stdlib Require Import List Strings.Byte.
From ByteTraces Require Import Projections Observations Arrays Replay.
Import ListNotations.

Definition p := Packet 7 0.
Definition fresh := Packet 7 1.
Definition a := Access 1 p 0 Write x11 [x22].
Definition b := Access 2 p 2 Read x33 [].
Definition c := Access 3 p 1 Write x22 [x33].
Definition x := Commit a.
Definition y := Commit b.
Definition z := Commit c.

Example whole_events_in_order :
  view (p, 1) [x; y; z; x] = [x; z; x] /\
  view (p, 2) [x; y; z; x] = [y; z].
Proof. split; reflexivity. Qed.

Example touching_and_repeated :
  check [x; y; x] [y; x; x] = true /\
  check [x; y; x] [y; x] = false /\
  check [x; z; x] [x; x; z] = false.
Proof. repeat split. Qed.

Example partial_overlap :
  difference [x; z] [z; x] = Some (p, 1) /\
  check [x; z; y] [y; z; x] = false.
Proof. split; reflexivity. Qed.

Example same_value_writes :
  let other := Commit (Access 4 p 0 Write x11 [x22]) in
  check [x; other] [other; x] = false /\ check [x] [other] = false.
Proof. repeat split. Qed.

Example same_shared_byte_different_payload :
  let other := Commit (Access 1 p 0 Write x11 [x99]) in
  view (p, 0) [x] <> view (p, 0) [other] /\ check [x] [other] = false.
Proof. split; [discriminate|reflexivity]. Qed.

Example mode_width_and_splitting :
  check [x] [Commit (Access 1 p 0 Read x11 [x22])] = false /\
  check [x] [Commit (Access 1 p 0 Write x11 [])] = false /\
  check [x] [Commit (Access 1 p 0 Write x11 []); Commit (Access 1 p 1 Write x22 [])] = false.
Proof. repeat split. Qed.

Example overlapping_reads_stay_ordered :
  let r := Commit (Access 5 p 1 Read x22 [x33]) in
  check [r; y] [y; r] = false.
Proof. reflexivity. Qed.

Example lifetimes :
  let next := Commit (Access 1 fresh 0 Write x11 [x22]) in
  check [next; x] [x; next] = true /\ check [next] [x] = false /\
  check [] [next] = false.
Proof. repeat split. Qed.

Definition call := Helper 1 [[x01]] [x02] [].
Definition change_map := MapOp 1 2 [x03] [x04] [] [x05].
Definition helper := Barrier 6 call.
Definition update := Barrier 7 change_map.
Definition done := Barrier 8 (Return [x00]).
Definition fault := Barrier 9 (Fault 1 [x01] [x02]).

Example fixed_boundaries :
  check [x; y; helper; update; done] [y; x; helper; update; done] = true /\
  check [x; helper; y; done] [y; helper; x; done] = false /\
  check [x; update; y; done] [x; y; update; done] = false /\
  check [helper; update; done] [update; helper; done] = false /\
  check [helper] [Barrier 6 (Helper 1 [[x01]] [x03] [])] = false /\
  check [update] [Barrier 7 (MapOp 1 2 [x00] [x04] [] [x05])] = false /\
  check [done] [fault] = false /\ check [fault; x] [x; fault] = false /\
  check [fault] [Barrier 9 (Fault 1 [x01] [])] = false.
Proof. repeat split. Qed.

Definition start : heap := [(p, [x00; x00; x33])].
Definition written : heap := [(p, [x11; x22; x33])].

Definition two i j m :=
  match run i m with Some n => run j n | None => None end.

Example read_write_square :
  two a b start = Some written /\ two b a start = Some written.
Proof. split; reflexivity. Qed.

Example write_write_square :
  let d := Access 4 p 2 Write x44 [] in
  let f := [(p, [x11; x22; x44])] in
  two a d start = Some f /\ two d a start = Some f.
Proof. split; reflexivity. Qed.

Example independent_instances :
  let d := Access 4 fresh 0 Write x44 [] in
  let m := (fresh, [x00]) :: start in
  let f := (fresh, [x44]) :: written in
  two a d m = Some f /\ two d a m = Some f.
Proof. repeat split. Qed.

Example rejected_requests :
  run b [] = None /\ run c [(p, [x00; x00])] = None /\
  run b [(p, [x00; x00; x00])] = None.
Proof. repeat split. Qed.

Example same_endpoint_different_order :
  two a c start = Some written /\ two c a start = Some written /\
  check [x; z] [z; x] = false.
Proof. repeat split. Qed.

Example terminal_is_last (ext : @contract unit) s t e :
  ~ replay (step ext) s [fault; e] t /\ ~ replay (step ext) s [done; e] t.
Proof.
  split; intros [r [H R]]; inversion H; subst;
    apply halted_final in R; simpl in *; intuition discriminate.
Qed.

(** A read sets a private readiness flag required by a disjoint store. *)
Inductive guarded : heap * bool -> event -> heap * bool -> Prop :=
| prepare m : run b m = Some m -> guarded (m, false) y (m, true)
| use_flag m n : run a m = Some n -> guarded (m, true) x (n, true).

Example additional_dependency :
  check [y; x] [x; y] = true /\
  replay guarded (start, false) [y; x] (written, true) /\
  (forall t, ~ replay guarded (start, false) [x; y] t) /\
  ~ square_law guarded.
Proof.
  split; [reflexivity|]. split.
  - exists (start, true). split; [constructor; reflexivity|].
    exists (written, true). split; [constructor; reflexivity|reflexivity].
  - split.
    + intros t [r [H _]]. inversion H.
    + intro L. destruct (L _ b _ a _ (or_intror (or_intror (le_n 2)))
         (prepare start eq_refl) (use_flag start written eq_refl)) as [r [H _]].
      inversion H.
Qed.

Definition record_boundary : @contract (list event) :=
  fun tag d m log n log' => n = m /\ log' = log ++ [Barrier tag d].

Example complete_behavior :
  let u := [x; y; helper; update; done] in
  let v := [y; x; helper; update; done] in
  let s := Live start [] in
  let t := Halted written [helper; update; done] 8 (Return [x00]) in
  behavior record_boundary s u u t /\ behavior record_boundary s v u t.
Proof.
  intros u v s t.
  assert (H : behavior record_boundary s u u t).
  { split; [|split; [exact I|intro; reflexivity]].
    exists (Live written []). split; [apply packet_step; reflexivity|].
    exists (Live written []). split; [apply packet_step; reflexivity|].
    exists (Live written [helper]). split.
    - apply (barrier_step record_boundary _ _ 6 call written [helper]). split; reflexivity.
    - exists (Live written [helper; update]). split.
      + apply (barrier_step record_boundary _ _ 7 change_map written [helper; update]).
        split; reflexivity.
      + exists t. split; [|reflexivity].
        apply (barrier_step record_boundary _ _ 8 (Return [x00]) written [helper; update; done]).
        split; reflexivity. }
  split; [exact H|]. now apply (preserves_behavior record_boundary u v eq_refl).
Qed.
