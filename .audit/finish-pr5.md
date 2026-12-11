# PR5 · eBPF 源段与观察历史复验

以 [4815754 任务书](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/481575469b824e99cd4c24ff0b658b38d2d5df77/taskbook.md) 和 [固定项目决策](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/6c23265a7feca55c8600b9d011b81d974cbead2e/decisions.md) 为准。审阅基线是 `9df9046b9f6f04771140719ea16832f626c67481`。PR7、PR10、PR6 已进入 PR5。

## 决策及实际入口

- 唯一入口可先到跳转。每次跳转消费上一迁移或源段留下的现场，追加独立的方向、条件、更新与目标。即使两个方向同目标，也保留各自边和本次迁移关系。纯跳转环可无源段。
- helper 调用的标记是 `xdp_helper_site`。Sail 在同一记录内捕获栈字节和初始化位，外部 key 指针与栈 key 指针都保留该依赖。第一次实际解引用和查找结果分别使用 native trace 中的后续标记。外部 key 读取单列，私有栈读取挂在成功查找的调用语义上。读取失败前已经发生的 helper 调用保留。未初始化栈读取和包越界作为确定的终止故障保存，失败写入没有已提交效果。
- 上游 Sail 地址模式从物理地址选择 backing，类型化模式从到达时的寄存器来源选择同一对象。两个模式通过独立入口运行同一重建 IR。初始化规则覆盖原始地址模式，历史 PR4 对照模型仍在其各自测试中加载。
- 阶段 0 的观测故障、成功返回及可见后态由 `verify_with_replay` 双向核对。阶段 1 的固定因子在到达之前由 Isla 生成，案例按对象标签分层。原生 `Select`/`Store` 保存全宽索引。绑定后，复用 Sail 的存储传递函数来应用路径上已证实的具体索引或保留符号选择。
- `source_graph` 只建立结构。`analyze_xdp` 先消费 `SourceGraph` 和基础任务，再以 `SourceRelation::apply` 使用固定的 `NativeExit` 及其声明、定义、条件和写出。`SourceRelation::project(&self, path: &[FactorChoice]) -> Option<SourceProjection<'_>>` 导出已走因子的输入、写出及相邻定义绑定。map 派生输入使用同一个 `LookupOperand` 从实际到达的指针绑定取出结果或业务键，投影保留该角色及指针的写入点。未命中给 R0 绑定标量零。`NativeExit::output_expression(&self, output: Slot) -> Option<Exp<Sym>>` 与 `NativeExit::free_inputs(&self, expression: &Exp<Sym>) -> Option<BTreeSet<Slot>>` 保持 Isla 表达式和依赖。存储作用的逻辑范围见 `NativeMemory.key` 和 `SourceProjection::memory_writes`。`GlobalRelation` 保留联合条件、原输入和现场，`InputRelation` 的符号表携带全局作用域。
- `Forest::query_where` 只引用森林已有的发生。`history` 截止于该引用，`migration_history` 保留控制流方向。直接外部观察使用已编译的 Sail 写标记截取前缀，helper 借 native trace 前缀身份共享同一实际调用。任意回调查询对未决采用保守列举。

## 阶段 0 对照前提

在两侧固定同一 ELF、入口、对象基址、包长与包容量、只读重定位和 map 形状。包长度映射到 `xdp_len`，包及 context 内容映射到同名 Sail 对象的字节，data/data_end 由同一个基址与长度导出。栈初值由 backing 与独立初始化位组成，新写覆盖的字节置位。查找时读取当次 key 的实际 4 字节，map 值以业务键及相对区间解释。hash keys 和 present 来自同一唯一键约束，map backing 的 slot 只用于在 Sail 中实现该关联。地址不重叠，32 位 context 地址不回绕，访问处于唯一 live 帧或实际命中的 map 值内。未绑定的指针来源及未建模语义由推演返回义务。

K2 §4.2 的读写表用地址相等与时间顺序描述别名。这里同样需要条件和版本，当前值由 Sail 的字节选择和覆盖给出。§4.3 和附录 B 分别关联 key 缓冲区与业务键等价类，Sailspan 在 helper 解引用时捕获该键。K2 支持删除和更新键绑定，本轮 map 在执行期间键集合固定，值可写。附录 C.1 的具体化要有程序分析支持。这里静态因子保持变量偏移，路径上用 Isla/Z3 证明具体索引唯一时才定位单元，否则保留条件下的可能别名。 [K2](https://people.cs.rutgers.edu/~sn624/papers/k2-sigcomm21.pdf)

## 可复现实例

`tests/fixtures/upstream_xdp/inference_stages.c` 使用 Homebrew LLVM 23.1.1 执行 `clang --target=bpfel -mcpu=v3 -O2 -fno-unroll-loops -c`。ELF SHA-256 为 `b18b9f53aec21c5fcf31476c521edf73f42ed691d3d87cafd9298f236b89a12b`。`llvm-objdump -dr` 将 linked byte PC 除以 8 显示。重定位 `R_BPF_64_64` 在 `0x38` 指向 `.rodata`，在 `0x48` 读取该对象的第 1 个字节 `0x83`。长度 9 走 PC `0x28` 的短包边。长度 10 允许包首字节低两位控制循环零到三次，第一次进入循环前取 `packet[8+(rounds&1)]`，每轮于 PC `0x98` 写一次，第 `0xa8` 处分流，PC `0xb0` 返回。

| 阶段 | 独立输入与断言 |
| --- | --- |
| 0 | `uninitialized_stack_fault_matches_raw_sail_in_both_directions` 覆盖 `61 a0 fc ff 00 00 00 00 95 00 00 00 00 00 00 00`、单字节覆盖、完整覆盖和同一 ELF 的符号成功/失败分叉。`linked_read_only_operand_matches_the_raw_sail_execution`、`same_store_uses_the_arriving_packet_or_stack_pointer`、`variable_packet_offset_keeps_the_index_and_both_possible_bytes`、`fixed_packet_slice_supplies_a_symbolic_hash_key` 分别核对额外对象和依赖。 |
| 1 | `source_projection_keeps_actual_outputs_and_native_expression_dependencies` 在无到达推演的情况下装入 ADD/COPY/自赋值/常量四行真实 IR。逐行检查 I、O、绑定、自由依赖，并用 Isla/Z3 否证表达式差异。`timed_mapping_distinguishes_equal_register_values_at_a_migration` 用最终值相同的 R7 与 R8 反例检查迁移来源及前驱后态。 |
| 2 | `base_tasks_recover_ancestors_and_direction_from_supplied_topology` 提供人工拓扑，检查同目标两方向、回边与不可达纯跳转环。 |
| 3 | `entry_migrations_are_consumed_before_the_first_source` 直接提供图和任务。`same_store_composes_two_arrivals_from_the_typed_sail_model`、`loop_instances_preserve_event_order_exit_history_and_budgets` 检查可行方向、循环和未决。`partial_stack_overwrite_and_later_reuse_keep_the_captured_business_key` 用 `packet[0]+1` 的低字节、部分覆盖、调用后重用栈来回查捕获的 map key。 |
| 4 | `independent_forest_queries_keep_bypasses_and_cut_before_later_observations` 独立构造森林，检查交叉查询、绕过、同指令序号、真实前缀及空匹配下的未决。 |
| 贯通 | `compiled_fixture_reports_the_first_divergent_inference_stage` 按源段、基础任务、确定写入和观察历史顺序校验同一份 ELF，失败输出阶段、用例、位置、预期和实际。 |

```sh
sh model/rebuild-ebpf-xdp.sh
LIBRARY_PATH=/opt/homebrew/lib cargo test --locked --offline
```

Sail / isla-sail `0.20.3-r1`，上游 `767a79b954aeec91464303220a65f92008cbdb8f`，Rust `1.100.0`，Z3 `5.1.0`。实际加载的 `model/ebpf-typed-xdp.ir` SHA-256 为 `33103f3f0001ff546929bd572f3253b9519dbdc3722bda145862bb4ca819c8af`。

## 独立审核发现及回归

独立 Astra 6.3 在 `cf14ee294712f3651972bdf8d082da03265563e4` 报告阶段 0、1、3 未通过，阶段 2 及独立森林输入的阶段 4 通过。其 21 项复跑全部通过，仍识别出以下接口偏差。

- 捕获的 map 指针及业务键需要绑定到实际查找。复验 PC 112 的 lookup、PC 128 重用栈及 PC 136 的 map load。分段和同段两行分别核对指针版本，查找未命中专项核对 R0 的标量绑定。
- `r10-16+(packet[0]&1)` 的单字节写与 `[-8,0)` 保存的包指针不重叠。使用当前 Isla 条件排除重叠后继承指针，继续读取原包字节。另核对包 `[1,3)` 内的符号单字节写及随后两字节读取，在两个可行偏移上检查覆盖和保留字节。
- PC 8 的单字节包写在长度零时终止于包越界。保留 PC 0 的 context 读取前缀并核对包后态，没有写入发生或读写端口。
- 外部 key 的 helper 调用同样读取快照所需的栈初始化位。现由固定 native 候选直接捕获。#93 算术表同时核对写出的 R6、R0、两条指令各自的有效性位掩码及其自由依赖。
