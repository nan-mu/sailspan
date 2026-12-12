(** * 一次 XDP 调用中的顺序：可执行的定义与 Rocq 证明

    阅读方法：先看两个入口定理 [write_swap_iff]、[swap_in_context]。
    前者回答“两个顺序留下的内存何时相同”；后者回答“把它们放回程序，
    谁还能分辨”。每个 Proof 到 Qed 之间都是可由 Rocq 内核检查的证明。

    语义接口来自提交 be6b773 的 model/upstream/xdp-environment.sail。
    §1 从已通过地址分派、宽度、边界检查的逐字节写循环开始。地址是对象内的
    自然数偏移；上游机器地址的回绕、权限、ISA 寄存器映射和退休须先由真实
    转移处理。§2 的读取树允许这些检查依赖状态。§3 的程序只描述已经从真
    实路径得到的读、写、逻辑事件及结束。它们的构造子不解释机器指令。

    构建与依赖核查入口为 proof/check.sh。 *)

From Stdlib Require Import List Bool Arith.PeanoNat Lia Strings.Byte.
Import ListNotations.

(** ** 1. 把一次成功写拆成递增地址的单字节赋值 *)

(** 键恰好四个字节，按低地址到高地址排列。这是小端 32 位键的一一表示。
    MapItem 保存逻辑 map 身份和键；两个表达式算出同一项时访问同一个对象。
    私有栈、寄存器和控制状态也可出现在读取足迹里。frame 表示实际独立
    的存储区域；共享同一 backing lane 的两个指针须规范化到同一个 cell。
    用 Register/Control 的多个字节可以表示更宽的寄存器或有效性标记。 *)
Inductive key4 := Key (b0 b1 b2 b3 : byte).
Definition key_dec (k l : key4) : {k = l} + {k <> l}.
Proof. decide equality; apply byte_eq_dec. Defined.

Inductive object :=
| Packet | Ctx | Stack (frame : nat) | Rodata
| MapItem (map_id : nat) (key : key4)
| Register (number : nat) | Control (field : nat).

Definition object_dec (a b : object) : {a = b} + {a <> b}.
Proof. decide equality; first [apply Nat.eq_dec | apply key_dec]. Defined.

Definition cell := (object * nat)%type.
Definition memory := cell -> byte.
Definition same_memory (s t : memory) := forall q, s q = t q.

Record write := StoreBytes { target : object; start : nat; data : list byte }.

(** [lane p i bs] 问“从 p 写下 bs 时，会给 i 写入什么？”
    None 表示这一写不会触及 i；Some x 表示写入 x，包含 x 为零的情形。 *)
Fixpoint lane (p i : nat) (bs : list byte) : option byte :=
  match bs with
  | [] => None
  | b :: rest => if Nat.eq_dec i p then Some b else lane (S p) i rest
  end.

Lemma lane_below : forall bs p i, i < p -> lane p i bs = None.
Proof.
  induction bs as [|b bs IH]; intros p i H; simpl; auto.
  destruct (Nat.eq_dec i p); [lia | apply IH; lia].
Qed.

(** 这条引理把递归定义接到符号半开区间 [p,p+length bs) 上。
    证明对字节数归纳，地址 p、i 均任意，不要求别名在编译时已知。 *)
Lemma lane_index : forall bs p j, lane p (p+j) bs = nth_error bs j.
Proof.
  induction bs as [|b bs IH]; intros p [|j]; cbn [lane nth_error].
  - reflexivity.
  - reflexivity.
  - destruct (Nat.eq_dec (p+0) p); [reflexivity | lia].
  - destruct (Nat.eq_dec (p+S j) p); [lia |].
    replace (p+S j) with (S p+j) by lia. apply IH.
Qed.

Lemma lane_range bs p i :
  lane p i bs <> None <-> p <= i < p + length bs.
Proof.
  destruct (Nat.lt_ge_cases i p) as [H|H].
  - rewrite lane_below by exact H. intuition lia.
  - replace i with (p+(i-p)) at 1 by lia.
    rewrite lane_index, nth_error_Some. lia.
Qed.

Definition written (w : write) (q : cell) : option byte :=
  if object_dec (fst q) (target w) then lane (start w) (snd q) (data w) else None.
Definition put (s : memory) (w : write) (q : cell) : byte :=
  match written w q with Some b => b | None => s q end.

(** [loop] 更接近 Sail。每次更新当前 lane，然后在更新后的状态上处理后缀。
    [loop_at] 证明这种真实的更新顺序可以用上面的逐点公式读取。 *)
Definition set_byte (s : memory) (o : object) (p : nat) (b : byte) : memory :=
  fun q => if object_dec (fst q) o then
             if Nat.eq_dec (snd q) p then b else s q
           else s q.

Fixpoint loop (s : memory) (o : object) (p : nat) (bs : list byte) : memory :=
  match bs with
  | [] => s
  | b :: rest => loop (set_byte s o p b) o (S p) rest
  end.

Lemma loop_at : forall bs s o p q,
  loop s o p bs q = put s (StoreBytes o p bs) q.
Proof.
  induction bs as [|b bs IH]; intros s o p [obj i];
    unfold put, written; cbn [target start data fst snd loop].
  - destruct (object_dec obj o); reflexivity.
  - rewrite IH. unfold put, written, set_byte. cbn [target start data fst snd lane].
    destruct (object_dec obj o); [|reflexivity].
    destruct (Nat.eq_dec i p) as [->|N].
    + rewrite lane_below by lia. reflexivity.
    + destruct (lane (S p) i bs); reflexivity.
Qed.

(** 两次写都覆盖 q 时，AB 留下 B 的字节，BA 留下 A 的字节。
    另外三种覆盖组合自动相等。这给出充要条件，也解释了同址不同宽。 *)
Definition compatible_at (a b : write) (q : cell) :=
  forall x y, written a q = Some x -> written b q = Some y -> x = y.

Theorem write_swap_iff s a b :
  same_memory (put (put s a) b) (put (put s b) a) <->
  forall q, compatible_at a b q.
Proof.
  unfold same_memory, compatible_at, put. split.
  (* 正向：任取交集上的 q，把“两份内存对每个 q 相等”用到这一点。 *)
  - intros H q x y Ax By. specialize (H q). rewrite Ax, By in H. symmetry; exact H.
  (* 反向：每次写要么触及 q，要么跳过。四种组合中只有双命中需要 H。 *)
  - intros H q. specialize (H q).
    destruct (written a q) as [x|], (written b q) as [y|]; try reflexivity.
    symmetry. now apply H.
Qed.

Corollary disjoint_writes s a b :
  (forall q, written a q = None \/ written b q = None) ->
  same_memory (put (put s a) b) (put (put s b) a).
Proof.
  intros D. apply write_swap_iff. intros q x y Ax By.
  destruct (D q); congruence.
Qed.

(** 最后覆盖规则。右边从尾部找最后一次覆盖该字节的写；左边从头执行。
    所以合并写时，可逐字节检验合并后的 payload。若中间有外部调用，
    还须另行比较调用观察，见 §3。 *)
Fixpoint last_byte (ws : list write) (q : cell) : option byte :=
  match ws with
  | [] => None
  | w :: tail => match last_byte tail q with Some b => Some b | None => written w q end
  end.

Lemma last_cover : forall ws s q,
  fold_left put ws s q =
  match last_byte ws q with Some b => b | None => s q end.
Proof.
  induction ws as [|w ws IH]; intros s q; simpl; [reflexivity|].
  rewrite IH. destruct (last_byte ws q); reflexivity.
Qed.

(** 更具体的合并：拼接 xs 和 ys，等于先写 xs，再从紧接其后的地址写 ys。
    [loop_append] 的归纳保留了第一段已经改变的内存。结论只针对存储。
    在 ISA 上实际改用一条宽 store，还要证明该宽度、对齐及失败边都合法。 *)
Lemma loop_append xs : forall ys s o p,
  loop s o p (xs ++ ys) = loop (loop s o p xs) o (p + length xs) ys.
Proof.
  induction xs as [|b xs IH]; intros ys s o p; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite IH. replace (S p + length xs) with (p + S (length xs)) by lia.
    reflexivity.
Qed.

Lemma merge_adjacent s o p xs ys :
  same_memory (put s (StoreBytes o p (xs ++ ys)))
    (put (put s (StoreBytes o p xs)) (StoreBytes o (p + length xs) ys)).
Proof.
  intros q. rewrite <- loop_at, loop_append, loop_at. unfold put at 1 2.
  destruct (written (StoreBytes o (p + length xs) ys) q); [reflexivity|apply loop_at].
Qed.

(** 把一条读越过之前的写。若写根本不触及这个字节，或写回旧值，
    读的结果相同；其他情况里，后续根据读值计算的写、键或动作都可能改变。 *)
Lemma read_across_write s w q :
  put s w q = s q <-> forall b, written w q = Some b -> b = s q.
Proof.
  unfold put. destruct (written w q) as [v|]; split.
  - intros H b E. congruence.
  - intro H. exact (H v eq_refl).
  - intros H b E. discriminate.
  - reflexivity.
Qed.

(** 保存原字节再恢复。这里真的从入口 s 读取数据；从临时写后的状态
    读取会得到别的值，不满足这一构造。 *)
Fixpoint snapshot (s : memory) (o : object) (p n : nat) : list byte :=
  match n with 0 => [] | S k => s (o,p) :: snapshot s o (S p) k end.

Lemma saved_lane : forall bs s o p i,
  lane p i (snapshot s o p (length bs)) =
  match lane p i bs with Some _ => Some (s (o,i)) | None => None end.
Proof.
  induction bs as [|b bs IH]; intros; simpl; [reflexivity|].
  destruct (Nat.eq_dec i p) as [->|N]; [reflexivity | apply IH].
Qed.

Lemma restore_original s o p bs :
  same_memory (put (put s (StoreBytes o p bs))
                   (StoreBytes o p (snapshot s o p (length bs)))) s.
Proof.
  intros [obj i]. unfold put, written; cbn.
  destruct (object_dec obj o) as [->|N]; [|reflexivity].
  rewrite saved_lane. destruct (lane p i bs); reflexivity.
Qed.

(** ** 2. 写之前先求值：避免把“两序算出相同操作数”当前提 *)

(** 一个读取树可以先读一个字节，再用它决定下一个要读的地址。
    [Value] 处可放任意纯计算的结果，因此地址、宽度、写值、守卫都可以
    依赖先前的读取。归纳类型仅描述一次能完成的求值。 *)
Inductive reads (A : Type) :=
| Value (v : A)
| Load (q : cell) (next : byte -> reads A).
Arguments Value {A} _.
Arguments Load {A} _ _.

Fixpoint eval {A} (e : reads A) (s : memory) : A :=
  match e with Value v => v | Load q k => eval (k (s q)) s end.

Fixpoint uses {A} (e : reads A) (s : memory) (r : cell) : Prop :=
  match e with Value _ => False | Load q k => r = q \/ uses (k (s q)) s r end.

Lemma eval_from_sources {A} (e : reads A) : forall s t,
  (forall q, uses e s q -> s q = t q) -> eval e s = eval e t.
Proof.
  induction e as [v|q k IH]; intros s t H; simpl; [reflexivity|].
  (* 先使当前读到的字节相同，才能选中同一棵后继树。
     这一步处理“第一个读值决定第二个地址”的情形。 *)
  assert (E : s q = t q) by (apply H; left; reflexivity).
  rewrite <- E. apply IH. intros r Hr. apply H. right; exact Hr.
Qed.

(** 只检查写是否真的改变另一操作所读的字节。写到同一处、却写回
    完全相同的值，也能通过这个条件。 *)
Definition preserves_sources {A} (s : memory) (w : write) (e : reads A) :=
  forall q b, uses e s q -> written w q = Some b -> b = s q.

Lemma eval_after_write {A} (s : memory) w (e : reads A) :
  preserves_sources s w e -> eval e (put s w) = eval e s.
Proof.
  intros H. symmetry. apply eval_from_sources. intros q U.
  unfold put. destruct (written w q) eqn:E; [symmetry; eapply H; eauto | reflexivity].
Qed.

(** [Ready] 表示当前路径上模型已接受这个请求；实际判定的输入包括对象、
    边界、权限和 ABI 状态。[Bounds] 是已知包越界，[Unknown] 保留缺口。
    写描述在两种顺序里都要重新计算。 *)
Inductive decision := Ready (w : write) | Skip | Bounds | Unknown.

(** 对照 Sail 73–86 行：先用 extent 判断是否落入 packet 分支，再用
    数学整数比较请求末端。bs 已是 ISA 给出的 1–8 个小端 lane，len ≤8258
    是合法输入上界。返回 None 表示还要继续尝试其他对象分支。 *)
Definition packet_write (extent len off : nat) (bs : list byte) : option decision :=
  if off <? extent then
    if (off + length bs <=? len) && (off + length bs <=? extent)
    then Some (Ready (StoreBytes Packet off bs)) else Some Bounds
  else None.

Lemma packet_write_success extent len off bs :
  packet_write extent len off bs = Some (Ready (StoreBytes Packet off bs)) <->
  off < extent /\ off + length bs <= len /\ off + length bs <= extent.
Proof.
  unfold packet_write. destruct (off <? extent) eqn:E.
  - apply Nat.ltb_lt in E. destruct (_ && _) eqn:G.
    + apply Bool.andb_true_iff in G as [L R].
      apply Nat.leb_le in L. apply Nat.leb_le in R. intuition.
    + split; [discriminate|]. intros [_ [L R]].
      rewrite (proj2 (Nat.leb_le _ _) L), (proj2 (Nat.leb_le _ _) R) in G. discriminate.
  - apply Nat.ltb_ge in E. split; [discriminate|lia].
Qed.

(** ** 3. 上下文：放回调用、分支、交付、错误前缀以后 *)

Inductive event :=
| HelperLookup (map_id : nat) (k : key4) (hit : bool)
| ContextWrite (offset : nat) (payload : list byte)
| ItemRead (id : nat) (k : key4) (offset : nat) (payload : list byte)
| ItemWrite (id : nat) (k : key4) (offset : nat) (payload : list byte).

(** 构造 [Return] 时由已确认的契约选择交付切片；PASS/TX 取有效包。
    [PacketBounds] 的切片也须有契约依据。若恰恰依赖未规定的故障交付，
    用 [BoundsViewOpen] 保留已知错误类型。[Unresolved] 表示缺少执行语义。
    两个相同的未决标记不能用来签发等价。 *)
Inductive ending :=
| Return (action : nat) (delivered : list byte)
| PacketBounds (exposed : list byte)
| BoundsViewOpen
| Unresolved.

Inductive context :=
| Halt (result : reads ending)
| Inspect (q : cell) (next : byte -> context)
| Commit (w : write) (next : context)
| Emit (h : event) (next : context).

Definition observation := (list event * ending)%type.
Definition prepend (h : event) (out : observation) : observation :=
  (h :: fst out, snd out).

Fixpoint run (c : context) (s : memory) : observation :=
  match c with
  | Halt e => ([], eval e s)
  | Inspect q k => run (k (s q)) s
  | Commit w k => run k (put s w)
  | Emit h k => prepend h (run k s)
  end.

(** 反向问：为了让这段续行产生同一个结果，入口必须保留哪些字节？
    若 Commit 已经覆盖 r，后续读的是新值，旧 r 可以不同。字面量写的
    操作数已由前面的 Inspect 算出，所以它们的来源也包含在需求中。 *)
Fixpoint needed (c : context) (s : memory) (r : cell) : Prop :=
  match c with
  | Halt e => uses e s r
  | Inspect q k => r = q \/ needed (k (s q)) s r
  | Commit w k => written w r = None /\ needed k (put s w) r
  | Emit _ k => needed k s r
  end.

Theorem continuation_from_live c : forall s t,
  (forall q, needed c s q -> s q = t q) -> run c s = run c t.
Proof.
  induction c as [e|q k IH|w k IH|h k IH]; intros s t H; simpl.
  - f_equal. apply eval_from_sources. exact H.
  - assert (E : s q = t q) by (apply H; left; reflexivity).
    rewrite <- E. apply IH. intros r Hr. apply H. right; exact Hr.
  (* 在写后的内存上应用归纳假设。被写到的字节两侧都有同一新值；
     其余字节才需要回头使用入口假设 H。 *)
  - apply IH. intros r Hr. unfold put. destruct (written w r) eqn:E.
    + reflexivity.
    + apply H. split; assumption.
  - now rewrite (IH s t H).
Qed.

(** 把执行树接起来。[fault_view] 只在已知 Bounds 时按契约读取允许暴露的
    状态；后续程序 k 不会执行。用多个不同的 fault_view 可以表述条件结论。 *)
Definition fault_ending (view : option (list byte)) : ending :=
  match view with Some bs => PacketBounds bs | None => BoundsViewOpen end.

Definition execute (d : decision) (s : memory) (fault_view : memory -> option (list byte))
                   (k : memory -> observation) : observation :=
  match d with
  | Ready w => k (put s w)
  | Skip => k s
  | Bounds => ([], fault_ending (fault_view s))
  | Unknown => ([], Unresolved)
  end.

Definition pair_run (a b : reads decision) (s : memory)
                    (f : memory -> option (list byte)) (c : context) :=
  execute (eval a s) s f (fun t => execute (eval b t) t f (run c)).

(** 主定理。前提只给入口时的成功分支、实际读取足迹和交集 lane；
    没有把交换后仍成功、两序得到同一后态或续行等价列为前提。
    两个 [rewrite eval_after_write] 在各自的中间状态重新推导第二步。
    此处两个 Ready 都是隐藏写；有逐次可见逻辑写时要另保留 Emit。 *)
Theorem swap_in_context s a b wa wb f c :
  eval a s = Ready wa -> eval b s = Ready wb ->
  preserves_sources s wa b -> preserves_sources s wb a ->
  (forall q, compatible_at wa wb q) ->
  pair_run a b s f c = pair_run b a s f c.
Proof.
  intros A B AB BA C. unfold pair_run. rewrite A, B. cbn [execute].
  rewrite (eval_after_write s wa b AB), (eval_after_write s wb a BA), A, B.
  cbn [execute]. apply continuation_from_live. intros q _.
  exact (proj2 (write_swap_iff s wa wb) C q).
Qed.

(** 此推论只要求续行真会读的交集 lane 相同。差异字节在下一次读取前
    被覆盖，或者永远不会再读，都由 [needed] 的递归定义具体判断。 *)
Theorem swap_on_live_lanes s a b c :
  (forall q, needed c (put (put s a) b) q -> compatible_at a b q) ->
  run c (put (put s a) b) = run c (put (put s b) a).
Proof.
  intro H. apply continuation_from_live. intros q D.
  specialize (H q D). unfold put.
  destruct (written a q) eqn:A, (written b q) eqn:B; try reflexivity.
  symmetry; eapply H; eauto.
Qed.

(** 一次成功写后故障 vs 先故障。因 execute 先提交再传后态，两端暴露
    的分别是更新后和入口状态的契约切片。相同错误码本身不能消去该差异。 *)
Theorem fault_after_write s w f c :
  pair_run (Value (Ready w)) (Value Bounds) s f c =
  pair_run (Value Bounds) (Value (Ready w)) s f c <->
  f (put s w) = f s.
Proof.
  cbn [pair_run execute eval]. destruct (f (put s w)), (f s); simpl; split; congruence.
Qed.

(** 逐次可见的字不可用写幂等律删除；即使它们的字段相同，次数也不同。 *)
Lemma visible_twice h c s : run (Emit h (Emit h c)) s <> run (Emit h c) s.
Proof.
  simpl. unfold prepend. destruct (run c s) as [hs e]; simpl.
  intro H. apply (f_equal (fun o : observation => length (fst o))) in H.
  simpl in H; lia.
Qed.

Lemma visible_order a b c s :
  run (Emit a (Emit b c)) s = run (Emit b (Emit a c)) s <-> a = b.
Proof.
  simpl. unfold prepend. destruct (run c s) as [hs e]; simpl.
  split; [congruence|intros ->; reflexivity].
Qed.

(** PASS 在交付时读取整个有效包。为使交付也服从同一个上下文定理，
    这里显式构造 n 个 Load。后续对实际调用的值没有任意查询入口。 *)
Fixpoint map_read {A B} (f : A -> B) (e : reads A) : reads B :=
  match e with Value v => Value (f v) | Load q k => Load q (fun b => map_read f (k b)) end.

Lemma eval_map {A B} (f : A -> B) (e : reads A) s :
  eval (map_read f e) s = f (eval e s).
Proof. induction e as [v|q k IH]; simpl; auto. Qed.

Fixpoint read_bytes (o : object) (p n : nat) : reads (list byte) :=
  match n with
  | 0 => Value []
  | S k => Load (o,p) (fun b => map_read (cons b) (read_bytes o (S p) k))
  end.

Lemma eval_bytes o n : forall p s, eval (read_bytes o p n) s = snapshot s o p n.
Proof. induction n; intros; simpl; [reflexivity|]. now rewrite eval_map, IHn. Qed.

Definition pass (len : nat) := Halt (map_read (Return 2) (read_bytes Packet 0 len)).
Lemma pass_result n s : run (pass n) s = ([], Return 2 (snapshot s Packet 0 n)).
Proof. unfold pass; cbn [run]. now rewrite eval_map, eval_bytes. Qed.

Lemma snapshot_nth s o n : forall p i, i < n ->
  nth_error (snapshot s o p n) i = Some (s (o,p+i)).
Proof.
  induction n as [|n IH]; intros p [|i] B; try lia; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite IH by lia. replace (S p+i) with (p+S i) by lia. reflexivity.
Qed.

(** 从“某个活跃 lane 不同”构造“这次 PASS 的实际交付不同”。
    条件 i<len 不可删：交付方不会接收到有效包以外的字节。 *)
Theorem delivered_collision s a b n i x y :
  i < n -> written a (Packet,i) = Some x -> written b (Packet,i) = Some y ->
  x <> y -> run (pass n) (put (put s a) b) <> run (pass n) (put (put s b) a).
Proof.
  intros B A C D E. rewrite !pass_result in E. injection E as Buffers.
  apply (f_equal (fun bs => nth_error bs i)) in Buffers.
  rewrite !snapshot_nth in Buffers by exact B. cbn [Nat.add] in Buffers.
  unfold put in Buffers. rewrite A, C in Buffers. congruence.
Qed.

(** 可以从这个推论开始读证明。两个成功写只改 packet[i]。顺序 1 → 2
    在交付时留下 2；顺序 2 → 1 留下 1。这里证明所有合法 i 和入口包。 *)
Corollary same_address_one_two s n i :
  i < n -> let a := StoreBytes Packet i [x01] in let b := StoreBytes Packet i [x02] in
  run (pass n) (put (put s a) b) <> run (pass n) (put (put s b) a).
Proof.
  intros B a b. eapply delivered_collision with (i:=i) (x:=x01) (y:=x02).
  - exact B.
  - unfold a, written; simpl. destruct (Nat.eq_dec i i); congruence.
  - unfold b, written; simpl. destruct (Nat.eq_dec i i); congruence.
  - discriminate.
Qed.

(** ** 4. helper 1：键的四个字节、查询、返回别名 *)

(** 调用点已经通过 handle、合法帧和参数检查。在共享 Sail 的 157–179 行，
    从当前帧的不可变快照、rodata 或包取四字节。这里的 o,p 正是成功
    分派后的对象和偏移。若用了快照，s 是调用当时的版本。 *)
Definition read_key o p : reads key4 :=
  Load (o,p) (fun a => Load (o,S p) (fun b =>
  Load (o,S (S p)) (fun c => Load (o,S (S (S p))) (fun d =>
  Value (Key a b c d))))).

Theorem key_preserved_iff s w o p :
  eval (read_key o p) (put s w) = eval (read_key o p) s <->
  forall j, j < 4 -> forall b, written w (o,p+j) = Some b -> b = s (o,p+j).
Proof.
  split.
  - intro H. cbn [read_key eval] in H. injection H as H0 H1 H2 H3.
    intros [|[|[|[|j]]]] J b W; try lia;
      repeat rewrite Nat.add_succ_r in W |- *; rewrite Nat.add_0_r in W |- *;
      unfold put in H0,H1,H2,H3; rewrite W in *; assumption.
  - intro H. apply eval_after_write. intros [obj i] b U W.
    cbn [read_key uses] in U.
    assert (J : exists j, j < 4 /\ (obj,i) = (o,p+j)).
    { destruct U as [E|[E|[E|[E|F]]]]; try contradiction;
        [exists 0 | exists 1 | exists 2 | exists 3];
        split; try lia; rewrite E; f_equal; lia. }
    destruct J as [j [Bound Eq]]. rewrite Eq in W |- *. exact (H j Bound b W).
Qed.

(** 为了只讨论活跃且 present 的项，给每个保留下来的键附上它在原
    256 项数组中的槽号。丢弃 inactive/missing 槽等价于跳过它们的零掩码。
    [scan] 保留 Sail 的按位 OR 累积；[find_slot] 则是规范里的唯一项查询。
    如果两项都能持有同一键，OR 未必指向任何一个命中项，因此证明使用了
    原输入契约里的键唯一性。表项的 value 不参与下面的任何判定。 *)
Definition table := list (nat * key4).
Fixpoint scan (k : key4) (t : table) : bool * nat :=
  match t with
  | [] => (false,0)
  | (slot,key) :: rest =>
      let '(found,acc) := scan k rest in
      if key_dec k key then (true,Nat.lor slot acc) else (found,acc)
  end.

Fixpoint find_slot (k : key4) (t : table) : option nat :=
  match t with
  | [] => None
  | (slot,key) :: rest => if key_dec k key then Some slot else find_slot k rest
  end.

Lemma absent_slot k t : ~ In k (map snd t) -> find_slot k t = None.
Proof.
  induction t as [|[i a] t IH]; simpl; intros N; [reflexivity|].
  destruct (key_dec k a) as [->|D]; [exfalso; apply N; auto|].
  apply IH. intro H; apply N; auto.
Qed.

Theorem scan_returns_unique_slot k t :
  NoDup (map snd t) ->
  scan k t = match find_slot k t with None => (false,0) | Some i => (true,i) end.
Proof.
  induction t as [|[i a] t IH]; intros H; [reflexivity|].
  inversion H as [|? ? absent unique]; subst.
  cbn [find_slot scan]. rewrite (IH unique).
  destruct (key_dec k a) as [->|D].
  - rewrite (absent_slot a t absent), Nat.lor_0_r. reflexivity.
  - destruct (find_slot k t); reflexivity.
Qed.

(** 数组查找对应 E181–184。hash 的 find_slot 由上条定理实现。
    两者均得到原表的槽号，miss 单独表示，可与命中第零槽区分。 *)
Definition array_slot (entries key_as_unsigned : nat) : option nat :=
  if key_as_unsigned <? entries then Some key_as_unsigned else None.

Lemma array_hit_iff n k i :
  array_slot n k = Some i <-> k < n /\ i = k.
Proof.
  unfold array_slot. destruct (k <? n) eqn:E.
  - apply Nat.ltb_lt in E. intuition congruence.
  - apply Nat.ltb_ge in E. split; [discriminate|lia].
Qed.

(** 在入口已验证非回绕的绑定上，命中指针是 base+8*slot；偏移 <8
    不会进入相邻的槽，实际允许访问的宽度还必须受 value_width 限制。 *)
Lemma returned_alias base slot off :
  off < 8 ->
  ((base + 8*slot + off - base) / 8,
   (base + 8*slot + off - base) mod 8) = (slot,off).
Proof.
  intros B. replace (base + 8*slot + off - base) with (off + slot*8) by lia.
  rewrite Nat.div_add, Nat.Div0.mod_add by lia.
  rewrite Nat.div_small, Nat.mod_small by lia. reflexivity.
Qed.

(** recent 快路的有效性。初始缓存为空；成功 lookup 后的缓存由该次
    查找的结果生成。只要键/存在位在调用内不变，归纳得到下式的不变量。
    这里用键到槽的查询关系本身构造缓存，并证明它有效。 *)
Definition cache := option (key4 * nat).
Definition refreshed (k : key4) (t : table) : cache :=
  match find_slot k t with Some i => Some (k,i) | None => None end.
Definition cache_ok (t : table) (c : cache) :=
  forall k i, c = Some (k,i) -> find_slot k t = Some i.

Lemma refresh_ok t k : cache_ok t (refreshed k t).
Proof.
  unfold cache_ok, refreshed. destruct (find_slot k t) eqn:E;
    intros a i H; inversion H; subst; assumption.
Qed.

(** [cache_ok] 还不能单独说明快路和普通槽读取一致。要把“键找到槽”
    反过来解释为“这个槽含有此键”，还用到物理数组的每个槽号只出现一次。
    下面从这一事实推导标签相同。回落到普通槽读取时旧别名仍然有效。 *)
Fixpoint slot_key (i : nat) (t : table) : option key4 :=
  match t with
  | [] => None
  | (slot,k) :: rest => if Nat.eq_dec i slot then Some k else slot_key i rest
  end.

Lemma found_pair k t : forall i, find_slot k t = Some i -> In (i,k) t.
Proof.
  induction t as [|[j a] t IH]; intros i E; simpl in *; [discriminate|].
  destruct (key_dec k a); [left; congruence | right; auto].
Qed.

Lemma slot_key_of_pair t : forall i k,
  NoDup (map fst t) -> In (i,k) t -> slot_key i t = Some k.
Proof.
  induction t as [|[j a] t IH]; intros i k H Member; simpl in *; [contradiction|].
  inversion H as [|? ? Fresh Unique]; subst. destruct Member as [Eq|Tail].
  - inversion Eq; subst. destruct (Nat.eq_dec i i); congruence.
  - destruct (Nat.eq_dec i j) as [->|D].
    + exfalso. apply Fresh. exact (in_map fst t (j,k) Tail).
    + eapply IH; eauto.
Qed.

Theorem recent_key_is_slot_key t c k i :
  NoDup (map fst t) -> cache_ok t c -> c = Some (k,i) -> slot_key i t = Some k.
Proof.
  intros Unique Valid Eq. apply slot_key_of_pair; [exact Unique|].
  apply found_pair. exact (Valid k i Eq).
Qed.

Definition lookup_event (id : nat) (t : table) (k : key4) : event :=
  HelperLookup id k (match find_slot k t with Some _ => true | None => false end).

(** 中间观察可以区分两个最终缓冲相同的顺序：即使两个键都 miss，
    HelperLookup 的参数里仍含这四个字节。只要首个调用的键不同，
    产生的两条历史就已经不同，任意后缀也无法抹去这项差异。 *)
Lemma lookup_key_distinguishes id t k l tail1 tail2 :
  k <> l -> lookup_event id t k :: tail1 <> lookup_event id t l :: tail2.
Proof. unfold lookup_event. intros N E. inversion E. congruence. Qed.

(** 把共享环境的一次 lookup 接回续行：它发布一个逻辑调用字，返回
    命中槽或空，更新最近查询的缓存；其余对象的值保持。k 是已经读出的键。
    真实 adapter 的寄存器 clobber、帧检查、非法控制边仍要各自实例化。 *)
Definition after_lookup id t k (s : memory)
    (next : option nat -> cache -> memory -> observation) :=
  prepend (lookup_event id t k) (next (find_slot k t) (refreshed k t) s).

Theorem hidden_write_across_lookup id t o p s w next :
  let before := eval (read_key o p) s in
  let after := eval (read_key o p) (put s w) in
  after_lookup id t after (put s w) next =
  after_lookup id t before s (fun slot c m => next slot c (put m w))
  <->
  forall j, j < 4 -> forall b, written w (o,p+j) = Some b -> b = s (o,p+j).
Proof.
  intros before after. rewrite <- key_preserved_iff. fold before after.
  split.
  - intro E. unfold after_lookup, prepend, lookup_event in E.
    apply (f_equal (fun out : observation => hd_error (fst out))) in E.
    cbn [fst hd_error] in E. congruence.
  - intros ->. reflexivity.
Qed.

(** ** 5. RV32：暂存的片段与真正提交的字节 *)

(** RM37–49、113–125 的片段用相对请求起点的字节表示。Some 0 与 None
    有区别，前者已收到一个零字节，后者的 mask 位还未置位。 *)
Definition buffer := nat -> option byte.
Definition stage (buf : buffer) (off : nat) (bs : list byte) : buffer :=
  fun i => match lane off i bs with Some b => Some b | None => buf i end.

Lemma disjoint_fragments buf a b xs ys :
  a + length xs <= b \/ b + length ys <= a ->
  forall i, stage (stage buf a xs) b ys i = stage (stage buf b ys) a xs i.
Proof.
  intros D i. unfold stage.
  destruct (lane a i xs) eqn:A, (lane b i ys) eqn:B; try reflexivity.
  assert (RA : a <= i < a + length xs) by (apply lane_range; congruence).
  assert (RB : b <= i < b + length ys) by (apply lane_range; congruence). lia.
Qed.

(** [complete] 逐索引检查：所有请求 lane 都到达，而且拼出的值等于上游
    expected。范围、重复片段、请求种类和上游 committed 还须由 hook 检查；
    [accepted] 代表那些检查。这里的目标是已经合法的共享写分支。本函数只
    投影目标存储，返回 s 表示本请求没有修改它；错误/未决状态另行传递。 *)
Definition opt_byte_dec (x y : option byte) : {x = y} + {x <> y}.
Proof. decide equality; apply byte_eq_dec. Defined.

Definition complete (buf : buffer) (expected : list byte) :=
  list_eq_dec opt_byte_dec
    (map buf (seq 0 (length expected))) (map (@Some byte) expected).

Definition finish_request (accepted : bool) (buf : buffer) o p expected (s : memory) :=
  if accepted then
    if complete buf expected then put s (StoreBytes o p expected) else s
  else s.

Lemma no_incomplete_commit buf o p expected s :
  (exists i, i < length expected /\ buf i = None) ->
  finish_request true buf o p expected s = s.
Proof.
  intros [i [B M]]. unfold finish_request. destruct (complete buf expected) as [E|N];
    [|reflexivity].
  exfalso. apply (f_equal (fun l => nth_error l i)) in E.
  rewrite !nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) B) in E.
  destruct (nth_error expected i) as [v|] eqn:V; simpl in E.
  - rewrite M in E. discriminate.
  - apply nth_error_None in V. lia.
Qed.

(** ** 6. 从已验证的路径覆盖到整程序裁决 *)

(** 一个具体输入上的执行可得到完整观察，或尚未解析。两个 Some 中若
    含 Unresolved 也仍然是缺口。[agrees] 要求双方确实取得已定义结果。
    若采用非确定结果集，应另证双向包含；本节针对确定或已耦合的模型。 *)
Definition known (o : observation) :=
  match snd o with Return _ _ | PacketBounds _ => True | _ => False end.

(** 当故障类型已知而缓冲交付未规定时，每一种可能的完整观察都仍是
    PacketBounds。因而它一定可以和正常返回区分。 *)
Definition completes_bounds (e : ending) := exists bs, e = PacketBounds bs.
Lemma open_bounds_distinct_from_return action frame e :
  completes_bounds e -> Return action frame <> e.
Proof. intros [bs ->]. discriminate. Qed.

(** 即使尚无完整出口，只要同一逻辑序号已出现两个不同事件，任何后缀也
    无法修复差异。若一侧仅少一个事件，它仍可能在后续补上，此定理便不适用。 *)
Lemma unequal_prefixes_persist (hs ts : list event) i h t :
  nth_error hs i = Some h -> nth_error ts i = Some t -> h <> t ->
  forall suffix1 suffix2, hs ++ suffix1 <> ts ++ suffix2.
Proof.
  intros H T D s1 s2 Eq. apply (f_equal (fun xs => nth_error xs i)) in Eq.
  assert (L : i < length hs) by (apply nth_error_Some; congruence).
  assert (R : i < length ts) by (apply nth_error_Some; congruence).
  rewrite !nth_error_app1 in Eq by assumption. congruence.
Qed.

Definition agrees (l r : option observation) : Prop :=
  exists o, known o /\ l = Some o /\ r = Some o.

Definition event_eq_dec (x y : event) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply Nat.eq_dec | apply key_dec | apply Bool.bool_dec |
                          apply list_eq_dec; apply byte_eq_dec].
Defined.

Definition ending_eq_dec (x y : ending) : {x = y} + {x <> y}.
Proof. decide equality; first [apply Nat.eq_dec | apply list_eq_dec; apply byte_eq_dec]. Defined.

Definition observation_eq_dec (x y : observation) : {x = y} + {x <> y}.
Proof. decide equality; first [apply ending_eq_dec | apply list_eq_dec; apply event_eq_dec]. Defined.

Section WholeProgram.
  Context {X L R : Type}.
  Variable legal : X -> Prop.
  Variables left_run right_run : X -> option observation.
  Variable left_path : L -> X -> observation -> Prop.
  Variable right_path : R -> X -> observation -> Prop.

  (** 这两项是实例证明的接口：从真实 Sail 转移得到的每条可达路径，
      在该输入上确实执行到所报告的已定义结果。它们分别约束单侧；没有
      假设两份程序等价。left_run/right_run 解释完整执行，发散或未决
      不能提供成功路径。同一输入上的确定性由它们为函数表达。 *)
  Hypothesis left_sound : forall p x o, legal x -> left_path p x o ->
    known o /\ left_run x = Some o.
  Hypothesis right_sound : forall p x o, legal x -> right_path p x o ->
    known o /\ right_run x = Some o.

  Theorem equivalent_by_paths :
    (exists x, legal x) ->
    (forall x, legal x -> exists p o, left_path p x o) ->
    (forall x, legal x -> exists p o, right_path p x o) ->
    (~ exists x p q a b, legal x /\ left_path p x a /\ right_path q x b /\ a <> b) ->
    (exists x, legal x) /\ forall x, legal x -> agrees (left_run x) (right_run x).
  Proof.
    intros nonempty coverL coverR no_diff. split; [exact nonempty|].
    intros x Xok. destruct (coverL x Xok) as [p [a A]].
    destruct (coverR x Xok) as [q [b B]].
    destruct (left_sound p x a Xok A) as [K LA].
    destruct (right_sound q x b Xok B) as [_ RB].
    (* 这里用观察可判等把“找不到差异”转成相等，不引入排中律公理。 *)
    assert (E : a = b).
    { destruct (observation_eq_dec a b) as [E|N]; [exact E|].
      exfalso. apply no_diff. exists x,p,q,a,b. auto. }
    subst b. exists a. auto.
  Qed.

  Theorem different_by_witness x p q a b :
    legal x -> left_path p x a -> right_path q x b -> a <> b ->
    ~ (forall y, legal y -> agrees (left_run y) (right_run y)).
  Proof.
    intros Xok A B N All. destruct (All x Xok) as [o [_ [LO RO]]].
    destruct (left_sound p x a Xok A), (right_sound q x b Xok B). congruence.
  Qed.
End WholeProgram.

Print Assumptions write_swap_iff.
Print Assumptions continuation_from_live.
Print Assumptions swap_in_context.
Print Assumptions fault_after_write.
Print Assumptions delivered_collision.
Print Assumptions scan_returns_unique_slot.
Print Assumptions hidden_write_across_lookup.
Print Assumptions equivalent_by_paths.
Print Assumptions different_by_witness.
