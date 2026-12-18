From Stdlib Require Import List Arith Lia.
From Sailspan.abstraction Require Import Execution Locals.
Import ListNotations.

(* An executable finite instantiation. The guard checker need only be
   specified for the clauses at its site. The set of inputs can be
   infinite. Each invocation fixes one original input. *)
Section Expansion.
Context {K : signature} {L V W D : Type}
  (fetch : store K -> L -> V) (commit : store K -> D -> store K)
  (default : V) (P : @program K L V W D) (x : input K).
Variable choices : list W.
Variable test : site K -> @clause K L V W D -> list V -> W -> bool.

Definition expand (s : state K) :=
  match position s with
  | Stopped _ => []
  | At pc =>
    flat_map (fun c =>
      let args := arguments fetch default c (data s) in
      map (realizes fetch commit default c x pc (data s))
          (filter (test pc c args) choices))
      (compile P pc)
  end.

Hypothesis finite_choices : forall w, In w choices.
Hypothesis reflects_guard : forall pc c, In c (compile P pc) ->
  forall args w, test pc c args w = true <-> guard (body c) x args w.

Theorem expand_exact s f :
  In f (expand s) <-> s = source f /\ native fetch commit P x f.
Proof.
  rewrite <- (local_exact fetch commit default P x f).
  destruct s as [[pc|out] d]; [|simpl; split; [tauto|intros [He _]; discriminate]].
  unfold expand. simpl. rewrite in_flat_map. split.
  - intros (c & Hin & Hm). apply in_map_iff in Hm as (w & <- & Hw).
    apply filter_In in Hw as [_ Hg]. apply (reflects_guard _ _ Hin) in Hg.
    split; [reflexivity|]. exists c, w. auto.
  - intros [He (c & w & Hin & Hg & Hf)]. inversion He; subst.
    exists c. split; [assumption|]. apply in_map_iff. exists w.
    split; [now symmetry|]. apply filter_In. split; [apply finite_choices|].
    now apply (reflects_guard _ _ Hin).
Qed.
End Expansion.

Definition prefix (K : signature) := (list (frame K) * state K)%type.

Section Finite.
Context {K : signature} (C : contract K) (N : relation K) (x : input K).
Variable roots : list (state K).
Variable edges : state K -> list (frame K).

Fixpoint walk (fuel : nat) (s : state K) : list (prefix K) :=
  ([],s) ::
  match fuel with
  | 0 => []
  | S n => flat_map (fun f =>
      map (fun '(h,t) => (f :: h,t)) (walk n (after f))) (edges s)
  end.

Definition explore fuel := flat_map (walk fuel) roots.
Definition open_at fuel (r : prefix K) :=
  match position (snd r) with
  | At _ => Nat.eqb (length (fst r)) fuel
  | Stopped _ => false
  end.
Definition frontier fuel := filter (open_at fuel) (explore fuel).

Definition outcomes fuel :=
  flat_map (fun '(h,t) =>
    match position t with
    | Stopped a => [(trace C x h, a, data t)]
    | At _ => []
    end) (explore fuel).

Hypothesis entry_exact : forall s, In s roots <-> root C x s.
Hypothesis edges_exact : forall s f, In f (edges s) <-> s = source f /\ N x f.

Theorem walk_exact fuel s h t :
  In (h,t) (walk fuel s) <-> run N x s h t /\ length h <= fuel.
Proof.
  revert s h t. induction fuel as [|n IH]; intros s h t.
  - simpl. split.
    + intros [He|[]]. inversion He; subst. split; [constructor|auto].
    + intros [Hr Hlen]. destruct h; [inversion Hr; auto|simpl in Hlen; lia].
  - simpl. rewrite in_flat_map. split.
    + intros [He | (f & Hf & Hm)].
      * inversion He; subst. split; [constructor|simpl; lia].
      * apply in_map_iff in Hm as ([p u] & He & Hp). inversion He; subst.
        apply edges_exact in Hf as [-> Hf]. apply IH in Hp as [Hp Hlen].
        split; [now constructor|simpl; lia].
    + intros [Hr Hlen]. inversion Hr as [|f p u Hf Hp]; subst; [auto|].
      right. exists f. split; [now apply edges_exact|]. apply in_map_iff.
      exists (p,t). split; [reflexivity|]. apply IH. split; [assumption|simpl in Hlen; lia].
Qed.

Theorem explore_exact fuel h t :
  In (h,t) (explore fuel) <-> exec C N x h t /\ length h <= fuel.
Proof.
  unfold explore. rewrite in_flat_map. split.
  - intros (s & Hs & Hw). apply entry_exact in Hs. apply walk_exact in Hw as [Hr Hlen].
    split; [now exists s|assumption].
  - intros [(s & Hs & Hr) Hlen]. exists s. now rewrite entry_exact, walk_exact.
Qed.

Theorem frontier_exact fuel h pc d :
  In (h,State (At pc) d) (frontier fuel) <->
  exec C N x h (State (At pc) d) /\ length h = fuel.
Proof.
  unfold frontier. rewrite filter_In, explore_exact.
  unfold open_at. simpl. rewrite Nat.eqb_eq. intuition lia.
Qed.

Theorem outcomes_exact fuel os a d :
  In (os,a,d) (outcomes fuel) <->
  exists h, exec C N x h (State (Stopped a) d) /\
            length h <= fuel /\ trace C x h = os.
Proof.
  unfold outcomes. rewrite in_flat_map. split.
  - intros ([h [pos u]] & Hin & Hout). destruct pos as [pc|out]; [contradiction|].
    simpl in Hout. destruct Hout as [He|[]]. inversion He; subst.
    apply explore_exact in Hin. exists h. tauto.
  - intros (h & Hr & Hlen & <-). exists (h,State (Stopped a) d).
    split; [now apply explore_exact|now left].
Qed.

(* A finite witness that every native prefix fits: a longer one would
   need a live state exactly at the bound. *)
Theorem empty_frontier_exact fuel (Hdone : frontier fuel = []) h t :
  In (h,t) (explore fuel) <-> exec C N x h t.
Proof.
  rewrite explore_exact. split; [tauto|]. intros Hr. split; [assumption|].
  destruct (le_dec (length h) fuel); [assumption|].
  destruct Hr as (s & Hs & Hrun). rewrite <- (firstn_skipn fuel h) in Hrun.
  apply run_append in Hrun as (m & Hp & Htail).
  assert (Hlen : length (firstn fuel h) = fuel) by (rewrite length_firstn; lia).
  assert (Hmore : skipn fuel h <> []).
  { intros He. pose proof (length_skipn fuel h) as Hn. rewrite He in Hn. simpl in Hn. lia. }
  inversion Htail as [|f rest u Hf Hr]; [congruence|]. subst.
  assert (Hin : In (firstn fuel h,source f) (frontier fuel)).
  { apply frontier_exact. split; [now exists s|assumption]. }
  rewrite Hdone in Hin. contradiction.
Qed.

Theorem finite_behavior fuel (Hdone : frontier fuel = []) os a d :
  In (os,a,d) (outcomes fuel) <-> behavior C N x os a d.
Proof.
  rewrite outcomes_exact. split.
  - intros (h & Hr & _ & He). now exists h.
  - intros (h & Hr & He). exists h. split; [assumption|]. split; [|assumption].
    apply (empty_frontier_exact fuel Hdone) in Hr. now apply explore_exact in Hr.
Qed.
End Finite.

Print Assumptions expand_exact.
Print Assumptions explore_exact.
Print Assumptions frontier_exact.
Print Assumptions outcomes_exact.
Print Assumptions finite_behavior.
