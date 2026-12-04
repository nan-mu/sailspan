# 固定上游接口与本轮实现基线

本文件是 2026-12-04 对真实源码和 PR 信息的静态核对，供本轮证明与适配选择入口。这里没有执行构建、测试或 Rocq 检查。接口事实、PR 自述的运行结果及本轮要求分别标识，不能把前两者当成本轮验收。

## 当前开发对象

继续 [Sailspan PR5](https://github.com/nan-mu/sailspan/pull/5)，分支 agent/pr5-upstream-isa，核对 head 为 be6b773ea648df80261091ff51d13f8140af2f1c；base 为 main。GitHub main 的核对提交为 15a4e48c79036ce735b117b3bf00d155e1538a3f，已包含 PR4。执行时先检查现有 worktree/未推送工作及远端增量，不把本文件的快照当作覆盖后来工作的理由。

PR5 当时自述 39 行中 17 equivalent、22 open，代表长度工作仍有缺口；本轮未独立复现这些数字。当前完整文件树未见项目级 Rocq .v 或 Lean .lean 证明文件，这个判断不覆盖子模块内部；已有 SMT/证书不得自动称为 Rocq 证明。

[当前 Cargo.toml](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/Cargo.toml)和[上游构建说明](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/README.md)记录的 pin：

| 依赖 | 固定版本/提交 |
| --- | --- |
| OpenSourceVerif/sail-ebpf | 767a79b954aeec91464303220a65f92008cbdb8f |
| riscv/sail-riscv | 61a273bd1b25a4ffd70fa6ada5918ded0b101127 |
| rems-project/isla / isla-lib | e9b5d945394277656593a0d429466d7fa0a2b4b3 |
| Sail / isla-sail 构建包 | 现有说明为 0.20.3-r1；重建时核对实际脚本、锁定和执行版本 |

如新证明路径确需调整 pin，保留依据、适配 diff 和受影响证明重建，不能静默改变 ISA。上一版已经完成且身份/前提不变的上游接入可以复用，新增语义需按本轮门槛处理。

## 两套上游 ISA 的真实接入位置

### eBPF

以下链接均为上述 sail-ebpf pin：

- [项目模块](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/ebpf.sail_project)与[step_program](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/program/program.sail)：复用真实取指/译码/执行；LDDW 双槽和 slot PC 关系由现有适配承接。
- [mem_insts.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_insts.sail)及[mem_interface.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_interface.sail)：上游决定地址、宽度、扩展和控制；平台提供存储环境。原接口使用 v1 concurrency interface，不能把错误分支默认解释成零。
- [jmp_insts.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/jmp/jmp_insts.sail)、[core/state.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/core/state.sail)、[core/regs.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/core/regs.sail)：helper 请求、内部调用 continuation、退出与寄存器语义不能在主机侧猜测替换。

现有 [eBPF adapter](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/ebpf-memory.sail)和项目 patch 已将共享环境接入上游模型；本轮从真实路径做寄存器化与证明，不再重复旧任务中“尚未接入”的调查结论。

### RV32IMC

以下链接均为上述 sail-riscv pin：

- [项目模块](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/riscv.sail_project)、[postlude/step.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/postlude/step.sail)：真实 try_step 链含取指、16/32 位译码、执行、异常及 PC retirement。
- [base_insts.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/extensions/I/base_insts.sail)、[phys_mem_interface.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/core/phys_mem_interface.sail)、[sys/mem.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/sys/mem.sail)：v2 concurrency interface、翻译/PMP/PMA、非对齐拆分、RAM/MMIO 及异常。底层片段不能未经证明当作整条架构访存。
- [core/regs.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/core/regs.sail)：使用实际 RV32 配置，不是 RV64 执行后截断。

现有 [RV32 adapter](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/rv32-memory.sail)及 platform patch 已连接共享环境，包含片段覆盖、提交和宿主边界适配。现有[镜像入口](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/src/whole_model/image.rs)把 RV32 指令逐条组织为 Boundary，需与新块摘要链一起检查，不能只迁移 eBPF 导出。

## 共享环境尚不等于本轮抽象

[当前 xdp-environment.sail](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/xdp-environment.sail)已经用 Sail register/vector 保存 xdp_regs、8258 字节 packet、1024 字节 stack、context 附加字段，以及 256 项 map 的键/值/存在性。但 xdp_access 仍接收物理地址、宽度和读写种类，并执行区域判定、地址差、边界检查和索引访问。

因此，“底层用了 register/vector”不能证明已经完成用户要求的逻辑槽摘要，也不能证明现有推导不查询。需要本轮 R1 的实际表示对应、位置规则和失败语义。现有[relation.rs](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/src/relation.rs)还包含内存 Select/Store 和 ITE 表达式；换名或仅修改报告不能消除正式路径的原始访存。

## 零查询的真实改动范围

| 固定源码 | 静态观察与本轮含义 |
| --- | --- |
| [src/model.rs](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/src/model.rs#L535-L600) | 逐指令执行、apply_memory 后调用 check_sat，按结果保留/丢弃路径。不是现成的第一阶段无查询接口。 |
| [src/whole_model/local.rs](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/src/whole_model/local.rs#L200-L300) | 入口/后继有 check_sat；reachable 与 extends_sat 快路不是全路径无查询证明。 |
| [固定 Isla executor.rs](https://github.com/rems-project/isla/blob/e9b5d945394277656593a0d429466d7fa0a2b4b3/isla-lib/src/executor.rs) | symbolic Jump 分别 check_sat_with 真/假分支；reset constraints、函数假设匹配及 monomorphize 也存在求解/取模型路径。仅移走 Sailspan 显式 check_sat 不足。 |

这里只说明需要核查的入口，不限定只能修改这些文件。实施者需建立实际完整调用链上的无查询构造路径，并用查询即失败的底层拦截验证正例。节点的语义无控制分支并不保证当前 Isla 实现无查询。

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
