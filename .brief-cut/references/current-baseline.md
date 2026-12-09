# 当前基线、验收对象与接手入口

2026-12-10 通过官方 GitHub 插件与 Gitea MCP 只读核对。以下为接手所需的最小基线；本轮任务书作者未重新运行构建、测试、矩阵或证明。仓库记载的既往成绩均按其实际版本使用，不代表本轮独立验收。

## 当前代码与任务分支

| 对象 | 已读取的 GitHub head | base |
| --- | --- | --- |
| main | `15a4e48c79036ce735b117b3bf00d155e1538a3f` | — |
| [PR5](https://github.com/nan-mu/sailspan/pull/5) | `bc24cd389aac2ed38cab319c5e81e8507690396a`，`agent/pr5-upstream-isa` | main |
| [PR6](https://github.com/nan-mu/sailspan/pull/6) | `b1cf6e0c848f9d93c1826a827b68ad9db3480cc5`，`agent/pr6-standalone-inference` | PR5 |
| [PR7](https://github.com/nan-mu/sailspan/pull/7) | `09ead18a0d4bd27364f697532780165f5877bd21`，`agent/pr7-virtual-register-memory` | PR5 |

三条 PR 在本次读取时均开放、未合并。启动时刷新远端和本地工作树，本表不要求回退到这些版本。

需要继承具体例子、接口或既有证据时读取相应固定任务书及其附件：[PR5 单程序推理](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/45a302dd02327c9c8d610e0f1d30ebf4c40cd1ae/taskbook.md)、[PR6 路径推演](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/003e076d588287927f4dec7ce05e28e35e5ffef9/taskbook.md)、[PR7 存储转换](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/fbc6c7df8b983607324d7fad746263b7f51fc3a1/taskbook.md)。本轮已经替代的范围、等待和合并条款以总任务书第 1 节为准；不能借旧阶段边界漏掉总目标。

## 验收对象与正常入口

“39”在现有清单中是 13 个工作负载 × 3 个发布镜像的比较组，不是只有 39 个独立 ELF。每组将原始 eBPF ELF 与 LLVM AOT、JIT 或解释器使用的 map-indexed eBPF 镜像比较。

| 类别 | 工作负载 | 原域及补充检查 |
| --- | --- | --- |
| 网络 | `case_mark, case_swap, firewall, just_drop, just_tx` | 包长 0…1518；firewall 保留 256 项 hash map，just_tx 保留 256 项 array map。 |
| EXB2 | `bsort, copy, fletcher32, log2, matmul, noop, prime, strcmp` | 包长 0…8258，保留原合法请求内 N/R 及符号内容；另有 8×3=24 个空包/短包对照。 |

固定来源：[发布清单说明](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/tests/fixtures/xdp/v0.1.3/README.md)、[assets.tsv](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/tests/fixtures/xdp/v0.1.3/assets.tsv)、[矩阵生成器](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/scripts/release_matrix.py)、[接受器](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/scripts/check_release_matrix.py)。

现有 runner 固定发行包哈希，并从 ELF、入口和重定位重建发布字节。接手先复用这条身份链。现有整批入口为 `scripts/release_matrix.py` 和 `scripts/check_release_matrix.py`，普通 `verify`、`replay`、`check-certificate` 与源级 `verify --check-summary` 的证据强度不同。可按新架构调整入口，但最终文档必须给出实际可执行的正式命令。

## 必须消除的集成缺口

**PR5：正式接受链仍未闭合。** [当前记录](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/.audit/taskbook/mcp/sailspan/deb9aaece48fbc10b18a5eb0c852b9f8f1ed1a39.md)和 PR 正文报告整程序源级正式接受 0/39、短包 0/24、代表长度 0/13。普通 Isla/SMT 在该轮 60 秒逐行预算下为原域 13 等价、4 未决、22 超时；这两套数字不能混用。它们是历史运行报告，本轮未复跑。局部 `just_drop` 定理和单类循环证明不等于整程序认证；总任务书第 5 节规定如何承接实质证明义务。

**最终观察需要覆盖实际行为。** [当前 packet_delivery 规则](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/docs/xdp-packet-delivery.md)已允许成功 PASS/TX 的内部写序差异，比较实际最终包及 action；helper、map、ctx 写和异常等仍留义务。旧 EXB2 AOT 的 byte39/byte40 首写差异不能直接作为本轮真实不等价结果。判断依据是共享决定 D012 和本轮补齐的行为规则。

**PR6：有共享基础，仍需多根优化和接线。** [当前 README](https://github.com/nan-mu/sailspan/blob/b1cf6e0c848f9d93c1826a827b68ad9db3480cc5/README.md)、[需求传播](https://github.com/nan-mu/sailspan/blob/b1cf6e0c848f9d93c1826a827b68ad9db3480cc5/src/lib.rs)、[路径组合](https://github.com/nan-mu/sailspan/blob/b1cf6e0c848f9d93c1826a827b68ad9db3480cc5/src/compose.rs)与[代入缓存](https://github.com/nan-mu/sailspan/blob/b1cf6e0c848f9d93c1826a827b68ad9db3480cc5/src/compose/binding.rs)已有共享前驱图、`(block,slot)` 需求固定点、Arc 表达式和带前驱值/见证绑定的纯代入缓存。当前每个 arrival 仍独立维护联合条件，不能把它描述成已经完成全部条件合并。机器入口未接通由指定静态观察位置及字段驱动的完整单点分析，底层来源查询可作为基础。

PR6 的 `analyze-ebpf` 正常入口能读取 raw eBPF，并经 Sail/Isla 构造局部关系；RV32、实际加载重定位和通用环境接入尚非此入口已完成能力。该分支是独立核心重构，树中已不含 PR5 的 `src/main.rs`、`scripts/release_matrix.py` 等原全链入口。合并前必须处理真实集成，不能机械覆盖后失去最终矩阵流程。

**PR7：存储转换尚需真实生产者和消费者。** [当前 README](https://github.com/nan-mu/sailspan/blob/09ead18a0d4bd27364f697532780165f5877bd21/README.md)及[virtual_memory.rs](https://github.com/nan-mu/sailspan/blob/09ead18a0d4bd27364f697532780165f5877bd21/src/virtual_memory.rs)实现给定对象与操作上的虚拟寄存器/精确数组表示；实际 verifier、Sail 和 Isla 的集成仍交给 PR5。复用核心和反例，不用 standalone example 代替完整机器链。

**Sail 重构的来源边界。** [上游模型来源](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/model/upstream/README.md)记录两架构及生成工具的固定版本。大改可以涉及中间层与实际适配，真实 ISA 来源、环境前提和机器字节对应仍需闭合。共享决定 D011/D023 及总任务书第 3、5 节给出本轮要求。

本附件仅交接查实的现状和仍需完成的工作，不将作者的只读核对写成新测试成绩。

