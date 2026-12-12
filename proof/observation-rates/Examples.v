From Stdlib Require Import List PeanoNat.
From Rates Require Import Domain Compare Observations Report.
Import ListNotations.

Definition unrestricted len : scope :=
  {| width := len; settings := [0]; legal := fun _ => true |}.
Definition once (r : row) : model := fun _ => (r, []).
Definition always (_ : input) := true.
Definition exact (s : scope) keys l r : study :=
  {| space := s; declared := keys; lhs := l; rhs := r;
     item_known := fun _ => always; joint_known := always |}.

(* Key 0 is the action (2 denotes PASS), keys 1 and 2 are delivered bytes. *)
Definition delivery := exact (unrestricted 2) [0;1;2]
  (once [Some 2; Some 7; Some 9]) (once [Some 2; Some 7; Some 8]).

Example delivery_report :
  summarize delivery =
  Rates (2,3) (1,3) (0,3) (ByItem 2 ([0;0],0) LeftOnly (Some 9)).
Proof. vm_compute. reflexivity. Qed.

(* Here key 0 is the return value and key 1 is a write event. *)
Definition conditional (x : input) : row * list row :=
  if Nat.even (hd 0 (fst x)) then ([Some 2; None], [])
  else ([Some 3; Some 7], []).
Definition parity := exact (unrestricted 1) [0;1] conditional (once [Some 2; None]).

Example parity_report :
  summarize parity = Rates (0,2) (2,2) (0,2) (ByItem 0 ([1],0) LeftOnly (Some 3)).
Proof. vm_compute. reflexivity. Qed.

Example one_side_writes :
  item parity 1 = Different ([1],0) LeftOnly (Some 7).
Proof. vm_compute. reflexivity. Qed.

(* This separate statistic assigns one vote to each legal input. *)
Definition equal_inputs e :=
  let obs := view (active e) in
  filter (fun x => match gap (list_eq_dec cell_dec)
      (outcomes obs (lhs e) x) (outcomes obs (rhs e) x) with
    | None => true
    | Some _ => false
    end) (instances e).

Lemma equal_inputs_spec e x :
  In x (equal_inputs e) <->
  In x (instances e) /\ same (outcomes (view (active e)) (lhs e) x)
                            (outcomes (view (active e)) (rhs e) x).
Proof.
  unfold equal_inputs. rewrite filter_In, <- (gap_none (list_eq_dec cell_dec)).
  destruct (gap _ _ _); intuition discriminate.
Qed.

Example uniform_input_fraction :
  (length (equal_inputs parity), length (instances parity)) = (128,256).
Proof. vm_compute. reflexivity. Qed.

(* The empty object is a single assignment at width zero. *)
Definition singleton := unrestricted 0.
Definition diagonal : model :=
  fun _ => ([Some 0; Some 0], [[Some 1; Some 1]]).
Definition crossed : model :=
  fun _ => ([Some 0; Some 1], [[Some 1; Some 0]]).
Definition correlation := exact singleton [0;1] diagonal crossed.

Example same_marginals :
  summarize correlation =
  Rates (2,2) (0,2) (0,2) (Direct (Different ([],0) LeftOnly [Some 0; Some 0])).
Proof. vm_compute. reflexivity. Qed.

Theorem full_score_not_sufficient :
  complete correlation /\ total correlation = 2 /\
  (forall k, In k (active correlation) -> item_agrees correlation k) /\
  ~ equivalent correlation.
Proof.
  assert (C : complete correlation) by (apply covered_iff; reflexivity).
  split; [exact C|]. split; [reflexivity|]. split.
  - intros k K. pose proof (all_confirmed correlation eq_refl k K) as E.
    now apply equal_iff in E as [_ E].
  - exact (proj2 (proj2 (overall_sound _ C))).
Qed.

(* Repeated outcomes and repeated declarations add no votes. Key 2 never occurs. *)
Definition repeated := exact singleton [0;0;1;2]
  (fun _ => ([Some 1; Some 1], [[Some 0; Some 0]; [Some 1; Some 1]]))
  diagonal.
Example repeats_and_order :
  summarize repeated = Rates (2,2) (0,2) (0,2) (Direct Equal).
Proof. vm_compute. reflexivity. Qed.

(* The right side admits an extra result. Absence itself is observable. *)
Definition optional_event := exact singleton [0]
  (once [Some 4]) (fun _ => ([Some 4], [[None]])).
Example replay_absence :
  summarize optional_event =
  Rates (0,1) (1,1) (0,1) (ByItem 0 ([],0) RightOnly None).
Proof. vm_compute. reflexivity. Qed.

Definition partial : study :=
  {| space := unrestricted 1; declared := [0;1;2];
     lhs := once [Some 2; Some 7; Some 9]; rhs := once [Some 2; Some 7; None];
     item_known := fun k x =>
       match k with
       | 0 => true
       | 1 => Nat.even (hd 0 (fst x))
       | _ => Nat.odd (hd 0 (fst x))
       end;
     joint_known := fun _ => false |}.
Example evidence_gaps :
  summarize partial = Rates (1,3) (1,3) (1,3) (ByItem 2 ([1],0) LeftOnly (Some 9)).
Proof. vm_compute. reflexivity. Qed.

Definition missing_joint : study :=
  {| space := singleton; declared := [0;1]; lhs := diagonal; rhs := crossed;
     item_known := fun _ => always; joint_known := fun _ => false |}.
Example no_joint_proof :
  summarize missing_joint = Rates (2,2) (0,2) (0,2) (Direct Pending).
Proof. vm_compute. reflexivity. Qed.

Example no_legal_assignment :
  summarize (exact {| width := 1; settings := [0]; legal := fun _ => false |}
    [0] diagonal crossed) = EmptyDomain.
Proof. vm_compute. reflexivity. Qed.

Example no_occurrence :
  summarize (exact singleton [0] (once []) (once [None])) = NoReachableItems (Direct Equal).
Proof. vm_compute. reflexivity. Qed.

Example unlisted_on_right :
  summarize (exact singleton [0] (once [Some 1]) (once [Some 1; Some 4])) =
  IncompleteCatalogue.
Proof. vm_compute. reflexivity. Qed.

(* Pooling across settings would lose the difference. *)
Definition swap_scope : scope :=
  {| width := 0; settings := [0;1;1;2]; legal := fun x => snd x <? 2 |}.
Definition swapped := exact swap_scope [0]
  (fun x => ([Some (snd x)], [])) (fun x => ([Some (1 - snd x)], [])).
Example setting_is_part_of_input :
  instances swapped = [([],0); ([],1)] /\
  summarize swapped = Rates (0,1) (1,1) (0,1) (ByItem 0 ([],0) LeftOnly (Some 0)).
Proof. vm_compute. split; reflexivity. Qed.

(* Display the checked reports during the standalone build. *)
Check delivery_report.
Check parity_report.
Check uniform_input_fraction.
Check same_marginals.
Check evidence_gaps.
