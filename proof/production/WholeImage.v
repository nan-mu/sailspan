From Stdlib Require Import List ZArith.
From SailStdpp Require Import Base State_lifting State_monad.
Require Import ebpf_xdp_types ebpf_xdp.
From Sailspan.production Require Import DropImage.
Import ListNotations.

Definition event := (Z*Z*Z*Z*Z*Z)%type.
Definition event_kind (e : event) := let '(k,_,_,_,_,_) := e in k.
Definition visible (e : event) := negb (Z.eqb (event_kind e) 0).
Definition stops (e : event) := existsb (Z.eqb (event_kind e)) [1;4;5]%Z.
Inductive stop := Terminal | MissingInstruction | OutOfFuel | InitFailure.
Definition trace := (list event * stop)%type.

(* Each fetch uses the byte PC left by the previous generated Sail step.
   Both event slots are captured before inspecting the stopping condition. *)
Fixpoint run (fuel : nat) (image : list (mword 64)) : M trace :=
  match fuel with
  | O => returnM ([], OutOfFuel)
  | S more =>
      fetch_step image >>= fun observed =>
      match observed with
      | None => returnM ([], MissingInstruction)
      | Some (a,b) =>
          let events := filter visible [a;b] in
          if existsb stops events then returnM (events, Terminal)
          else run more image >>= fun later =>
               returnM (List.app events (fst later), snd later)
      end
  end.

Definition execute fuel image :=
  xdp_initialize_ebpf (Ox"00") >>= fun ready =>
  if ready then run fuel image else returnM ([], InitFailure).

Definition outcomes fuel image regs gprs mem tags output cs :=
  let s := {| ss_regstate := entry_state regs gprs; ss_memstate := mem;
              ss_tagstate := tags; ss_output := output |} in
  List.map (fun '(r,st,c) => (r, objects (ss_regstate st),
              ss_memstate st, ss_tagstate st, ss_output st, c))
    (liftState register_accessors (execute fuel image) s cs).

Definition exit_trace action : trace := ([(1,0,0,action,0,0)%Z], Terminal).
Definition finishes_unchanged image steps action :=
  forall extra regs gprs mem tags output cs,
    outcomes (steps + extra)%nat image regs gprs mem tags output cs =
    [(Value (exit_trace action), objects regs, mem, tags, output, cs)].

Definition first_finish image preceding action :=
  (forall regs gprs mem tags output cs,
     outcomes preceding image regs gprs mem tags output cs =
       [(Value ([], OutOfFuel), objects regs, mem, tags, output, cs)]) /\
  finishes_unchanged image (S preceding) action.

(* Sides can have different stack, rodata, register, memory and choice
   states. Each singleton theorem relates the final objects to its own
   entry. For a no-write DROP the complete external observation is the
   terminating action. A delivered packet additionally uses the common
   input packet and length, both preserved by the single-side theorem. *)
Theorem same_complete_trace left right nl nr action :
  finishes_unchanged left nl action -> finishes_unchanged right nr action ->
  forall xl xr l gl ml tl ol cl r gr mr tr or_ cr,
    List.map (fun '(v,_,_,_,_,_) => v)
      (outcomes (nl + xl) left l gl ml tl ol cl) =
    List.map (fun '(v,_,_,_,_,_) => v)
      (outcomes (nr + xr) right r gr mr tr or_ cr).
Proof. intros Hl Hr. intros. rewrite Hl,Hr. reflexivity. Qed.

(* For unchanged objects, equality of the entire backing packet and length
   implies equality of their live slices. Private stack and rodata contents
   need not match across loaders. *)
Definition packets regs := (register_lookup xdp_packet regs, register_lookup xdp_len regs).
Theorem same_delivered_packet left right nl nr action :
  finishes_unchanged left nl action -> finishes_unchanged right nr action ->
  forall xl xr l gl ml tl ol cl r gr mr tr or_ cr, packets l = packets r ->
    List.map (fun '(v,(p,len,_,_,_,_,_,_),_,_,_,_) => (v,p,len))
      (outcomes (nl + xl) left l gl ml tl ol cl) =
    List.map (fun '(v,(p,len,_,_,_,_,_,_),_,_,_,_) => (v,p,len))
      (outcomes (nr + xr) right r gr mr tr or_ cr).
Proof.
  intros Hl Hr. intros * Hpkt. rewrite Hl,Hr. unfold packets in Hpkt.
  injection Hpkt as Hp Hlen. simpl. now rewrite Hp,Hlen.
Qed.
