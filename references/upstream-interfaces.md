# 固定上游接口与本轮实现基线

本文件是 2026-12-04 对真实源码和 PR 信息的静态核对，供本轮证明与适配选择入口。这里没有执行构建、测试或 Rocq 检查。接口事实、PR 自述的运行结果及本轮要求分别标识，不能把前两者当成本轮验收。

## 当前开发对象

继续 [Sailspan PR5](https://github.com/nan-mu/sailspan/pull/5)，分支 agent/pr5-upstream-isa，当前核对 head 为 355dc8248874e0aad8ac7db488124da9b9e8e7e2；base/main 为 15a4e48c79036ce735b117b3bf00d155e1538a3f。执行时先检查现有 worktree/未推送工作及远端增量，不把本文件的快照当作覆盖后来工作的理由。

当前已有项目级 Rocq 证明；旧版“未见 .v 文件”的判断已失效。下表是源码静态观察与本轮方法核对入口，实际通过情况须读取对应构建证据。

| 固定文件 | 已有结构与本轮需要核对的连接 |
| --- | --- |
| [BlockSummary.v](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/proof/BlockSummary.v) | 已有表达式列表/DAG、位宽截断、block_correct、source_frame、boundary_preimage。与 CPP 2022 的宏步、出口/失败、重写及活跃性规则逐项对应；不能把抽象语言定理直接当成机器指令摘要证明。 |
| [CheckBlock.v](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/proof/CheckBlock.v) | check_outputs 重算 compile_block 并作结构比较；checked_outputs_sound 保证所列输出。须核查完整投影/frame、合法重写和正式接受连接，不能以空输出列表代表全状态。 |
| [FirstWrite.v](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/proof/FirstWrite.v) | 已有有限回边与首次写请求、提交/失败后态的关系及有前提的秩定理。nth_head 的逐轮递归仍是参考执行，不能仅凭参数 k 宣称已实现 CSE 紧凑模板。 |
| [production/Ebpf.v](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/proof/production/Ebpf.v)、[Packet.v](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/proof/production/Packet.v) | 已有生成 Sail 上的寄存器、向量槽、ALU 和 packet 局部定理。可复用其真实适用范围；仍需固定/符号存储、实际指令和组合证明。 |
| [jit.rs](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/src/whole_model/jit.rs) | 已有局部 native fragment 验证和 JitValidation::compose，属于 verify 的补充证据。核查与 Jitterbug 模拟规则及 Rocq 的连接，不写成从未存在关系式推理。 |
| [XdpOrder.v](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/proof/XdpOrder.v) | 已有字节存储、写交换、读取足迹、故障前缀与观察投影理论。按 D012 保留适用定理，补生产路径连接；不因论文采用另一观察关系就删除。 |

[当前逐项验收记录](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/.audit/taskbook/mcp/sailspan/47293f787d800a4ed211e5739d78669fd7984039.md)及[生产桥接说明](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/docs/sail-rocq-bridge.md)自报：Rocq 9.2 检查了现有理论和部分生成模型；完整 RV32 主库仍缺 plat_term_write 的语义或全可达域不可达性证明，Jib/Isla 对应与完整生产接受链未闭合。新语义正式 0/39、短包 0/24；旧语义 17/39 等价、22 未决，24 个短包对照单列；代表长度旧入口 5/13，新证书 0/13。本轮没有复跑这些报告。旧零查询缺口不再独立构成失败，但不能据此把其余生产证明缺口标成完成。

复用局部定理和未变的来源事实，核对实际命题、依赖、检查输出与本次方法适配。文档内关于等待维护者批准的执行端自述不新增本轮审批门槛；授权按当前任务书和真实用户委托，合并仍由维护者决定。

[当前 Cargo.toml](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/Cargo.toml)和[上游构建说明](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/model/upstream/README.md)记录的 pin：

| 依赖 | 固定版本/提交 |
| --- | --- |
| OpenSourceVerif/sail-ebpf | 767a79b954aeec91464303220a65f92008cbdb8f |
| riscv/sail-riscv | 61a273bd1b25a4ffd70fa6ada5918ded0b101127 |
| rems-project/isla / isla-lib | e9b5d945394277656593a0d429466d7fa0a2b4b3 |
| Sail / isla-sail 构建包 | 现有说明为 0.20.3-r1；重建时核对实际脚本、锁定和执行版本 |

如新证明路径确需调整 pin，保留依据、适配 diff 和受影响证明重建，不能静默改变 ISA。上一版已经完成且身份/前提不变的上游接入可以复用，新增语义需按本轮门槛处理。

## 两套上游 ISA 的真实接入位置

以下上游源文件由固定 pin 定位；Sailspan 适配与入口的 be6b773 链接保留此前实际核对的接口快照，后续生产证明增量以上节 355dc824 为准。实施前比较当前 head 的相关改动，不把旧快照默认为最新实现。

### eBPF

以下链接均为上述 sail-ebpf pin：

- [项目模块](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/ebpf.sail_project)与[step_program](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/program/program.sail)：复用真实取指/译码/执行；LDDW 双槽和 slot PC 关系由现有适配承接。
- [mem_insts.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_insts.sail)及[mem_interface.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_interface.sail)：上游决定地址、宽度、扩展和控制；平台提供存储环境。原接口使用 v1 concurrency interface，不能把错误分支默认解释成零。
- [jmp_insts.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/jmp/jmp_insts.sail)、[core/state.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/core/state.sail)、[core/regs.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/core/regs.sail)：helper 请求、内部调用 continuation、退出与寄存器语义不能在主机侧猜测替换。

已核对的 [eBPF adapter](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/ebpf-memory.sail)和项目 patch 已将共享环境接入上游模型；本轮从真实路径核对存储方法及证明，不再重复“尚未接入”的旧结论。

### RV32IMC

以下链接均为上述 sail-riscv pin：

- [项目模块](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/riscv.sail_project)、[postlude/step.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/postlude/step.sail)：真实 try_step 链含取指、16/32 位译码、执行、异常及 PC retirement。
- [base_insts.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/extensions/I/base_insts.sail)、[phys_mem_interface.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/core/phys_mem_interface.sail)、[sys/mem.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/sys/mem.sail)：v2 concurrency interface、翻译/PMP/PMA、非对齐拆分、RAM/MMIO 及异常。底层片段不能未经证明当作整条架构访存。
- [core/regs.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/core/regs.sail)：使用实际 RV32 配置，不是 RV64 执行后截断。

现有 [RV32 adapter](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/rv32-memory.sail)及 platform patch 已连接共享环境，包含片段覆盖、提交和宿主边界适配。现有[镜像入口](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/src/whole_model/image.rs)把 RV32 指令逐条组织为 Boundary，需与新块摘要链一起检查，不能只迁移 eBPF 导出。

## 存储表示与方法符合性

[已核对的 xdp-environment.sail](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/xdp-environment.sail)用 Sail register/vector 保存 xdp_regs、8258 字节 packet、1024 字节 stack、context 附加字段，以及 256 项 map 的键/值/存在性。xdp_access 接收物理地址、宽度和读写种类，并执行区域判定、地址差、边界检查和索引访问。

“底层用了 register/vector”不能证明已完成 K2 的区域/偏移优化或 R1 的语义对应。当前 [relation.rs](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/src/relation.rs)仍使用 Select/Store 与 ITE；这些构造本身不再被禁止。应核对其是否正确处理未知偏移、别名及失败，已知位置优化与一般访问是否共享一致语义，且结果实际进入认证链。

## 查询、前提与路径覆盖的核查入口

| 固定源码 | 静态观察与本轮含义 |
| --- | --- |
| [src/model.rs](https://github.com/nan-mu/sailspan/blob/355dc8248874e0aad8ac7db488124da9b9e8e7e2/src/model.rs) | 逐指令执行、apply_memory 后调用 check_sat 并处理路径；核对查询用途、返回分类、剪枝覆盖与所选算法，不因存在查询直接判错。 |
| [src/whole_model/local.rs 接口快照](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/src/whole_model/local.rs#L200-L300) | 入口/后继的 check_sat、reachable 与 extends_sat 是前提及复用关系的核查点；快路须有可靠性证据。 |
| [固定 Isla executor.rs](https://github.com/rems-project/isla/blob/e9b5d945394277656593a0d429466d7fa0a2b4b3/isla-lib/src/executor.rs) | symbolic Jump 分别 check_sat_with 真/假分支；reset constraints、函数假设匹配及 monomorphize 也存在求解/取模型路径。仅移走 Sailspan 显式 check_sat 不足。 |

这里只定位调用链，不要求为旧零查询目标重写整个 Isla。按 CSE、Islaris 等所采纳方法核对分支处理、模板假设及查询证据，证明必要覆盖和源语义对应；禁止以隐藏查询或伪造求解答案代替证明。纯代数阶段可保持零查询，实际 ISA 内部查询按其语义职责处理。

## 观察定义与正常命令

[当前 packet-delivery 说明](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/docs/xdp-packet-delivery.md)描述已有 observation: packet_delivery 的适用条件：PASS/TX 终态包交付及受限的其它路径，raw ordered observations 另留作诊断和重放；helper/map/context 写、失败等尚需逐类规则。它不是所有 XDP 情况都已证明的证据。本轮继续 D012 的逐类关系，并在 Rocq 中承接相应证明，不以 PW 分块方式重定义最终观察。

[实际 CLI dispatch](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/src/main.rs)已有 verify、replay、check-certificate、coverage 和旧单对象入口；未把新的独立两阶段子命令当作现有接口。下列是仓库已有用法/构建入口，供实施时复用；本轮任务书编写未执行：

~~~
cargo run --locked -- verify tests/fixtures/upstream_xdp/configs/packet-range.json
cargo run --locked -- replay tests/fixtures/upstream_xdp/configs/packet-range.json difference.json
cargo run --locked -- check-certificate tests/fixtures/upstream_xdp/configs/packet-range.json difference.json
cargo run --locked -- coverage <coverage-manifest>
sailspan <object> <model-ir> <output-json>
cargo test --locked --test upstream_xdp
./model/rebuild-ebpf-xdp.sh
./model/rebuild-rv32-xdp.sh
./model/rebuild-rv32-xdp-probe.sh
~~~

replay/check-certificate 的报告应先由相应真实运行生成；尖括号是需替换的参数，不是可直接运行的 shell 重定向。新增阶段入口和 Rocq 命令须由实施者按固定版本与实际 dispatch 交付，不能引用本文件并不存在的命令。
