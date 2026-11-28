# PR2 · Node Evaluation

仓库：`nan-mu/sailspan`，[PR2](https://github.com/nan-mu/sailspan/pull/2)，审核基线 `035c5c5bd4118a77827d38faf2909249c0bd73df`。在现有独立 worktree 继续，先核对远端 head/main，确保基于已合入 PR1 的 main。不兼容旧接口，不新开 PR。共享约定采用 Gitea main `e45b240f795b6127279db75d5dd649a76dafe312` 的[术语](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/e45b240f795b6127279db75d5dd649a76dafe312/GLOSSARY.md)与[决策 D002、D004–D007](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/e45b240f795b6127279db75d5dd649a76dafe312/decisions.md)。

## Goal

输入原始 eBPF Object，输出每个 Node 的完整机器可读局部语义。一个 Node 在同一 Isla 环境中连续执行，继承寄存器、PC、内存和路径条件；不同 Node 独立。以 isla-lang 原生 AST 作为语义表示，以手写 Ninja 串联独立工具。实际跑通全部 firewall Node。本轮不执行 Boundary、不做跨 Node 符号绑定或全局路径分析，不开发通用编译系统。

## 主流程

```text
                    原始 eBPF Object (.o)
                          │
                    node-generate
                          │
                Instruction Table + Node Artifact
                          │
原始 .o ────────→ node-prepare
                          │
                 每个 Node 的机器码输入
                          │
Sail IR + 配置 ─→ Isla 连续推演
                          │
                 每个 Node 的完整 ITL
                          │
                  isla-lang 原生 AST
                          │
                 机器可读 Node 语义产物
```

工具名和文件格式是示意。每条边是实际数据依赖，Ninja 中声明输入、输出、执行程序及配置。反汇编文本、面向人的语义公式、汇总表、日志等属于查看/验收支线，而不是机器推演的数据协议。可由同一权威产物派生，不要求多保存一份等价数据或为展示新增工具。机器流程不读取这些展示文件；必要的对象身份、指令位置、结构化 Boundary/候选目标、重定位、语义约束与执行结果仍属于机器数据。

## G1 · 生成结构并准备机器码

用 `implement` + `tdd` 实现两个独立入口。

- Node Generation：输入 .o，显式输出 Instruction Table 与 Node Artifact。保留一份稳定 Instruction ID 的机器可读索引，包含原对象身份/摘要、ELF section、槽位置和宽度、结构化控制流及重定位；Node/Boundary 只引用 ID。汇编字符串可随表提供给人查看，但不是后续推演所需字段，不得通过文本还原机器码。复用已有 Rust ELF 与节点划分。
- Node Preparation：输入 .o、两个结构产物、Node 选择；显式输出该 Node 的完整有序机器码及必要机器元数据，供 Isla 真实入口直接读取。按 section.file_offset + 8 * slot、slot_count 提取原始 8/16 字节，不重新反汇编、不重新划分、不执行 Boundary。使用实际执行入口合适的格式，保留来源、指令 ID、端序和未解析重定位的对应；不再创建通用语义语言或重复指令表。预处理器不启动推演工具。

从 [artifact.rs](https://github.com/nan-mu/sailspan/blob/035c5c5bd4118a77827d38faf2909249c0bd73df/src/artifact.rs) 与 [elf.rs](https://github.com/nan-mu/sailspan/blob/035c5c5bd4118a77827d38faf2909249c0bd73df/src/elf.rs) 移除消费者重新调用 generate_nodes 和完整反汇编扫描的冗余。保留真实对象与表摘要、ELF section 坐标及范围、槽宽、节点归属/连续性、Boundary 类型、引用和必要局部编码/重定位检查。验收：真实字节与固定结构一致；错误对象、伪造 section 坐标（即使重算摘要）、无效引用及双槽错误被拒绝。去掉或改动展示用汇编文本不改变机器推演语义。两个入口均可独立运行，预处理不依赖 Isla 安装。

## G2 · 连续 Node 推演

用 `research` + `implement` + `tdd`，先验证 [实验 A、B](references/acceptance.md)，再接入真实节点。复用 Sail eBPF 原有解码/执行函数及 Isla 的 executor、LocalFrame 与状态/内存接口；具体适配入口和已知限制见 [Isla 集成依据](references/isla.md)。

独立推演入口读取 G1 机器码文件、模型 IR 和配置，输出完整 Node ITL。每个 Node 单独建立符号入口，正常退休后使用同一环境执行下一条，异常/终止路径停止；末条正常退休即完成，不额外取指或误报 fuel exhaustion。保留全部路径、寄存器/PC 继承、顺序内存关系、重定位及原始事件与指令 ID 的对应。入口符号不可为方便测试而常量化；说明地址/内存合法域及模型假设。

优先复用上游顺序内存能力；默认 Isla 的 memory event 不保证内存值继承，必要时接入最小顺序内存 adapter/callback。不要逐条新建独立执行环境再拼接，也不要自行重写 ISA/表达式解释器或以 ITL→SMT-LIB composer 作为主路径。

Islaris/Rocq 暂停接入。仅当实际实验说明 Isla 主路线无法满足状态继承，经定位并记录最小反例、命令和输出后，才按 [备选条件](references/isla.md#islaris-备选) 尝试必要的 Islaris 语义复用。两种路线的最终机器语义验收一致，不得因技术困难缩小 firewall 范围。独立 Z3 仅作可选诊断/测试交叉检查；Isla 内部求解器与执行期间必要内存约束不受限制。

## G3 · 机器可读语义产物

用 `implement` + `tdd` 接入 isla-lang 的原生 AST、parser 与 pretty-printer，从 G2 的完整 ITL 读回多指令 Trace tree。直接采用标准 ITL 作为 AST 的持久化形式即可，无需额外发明 AST JSON、强制生成第二份等价 ITL 或复制表达式。如果原始 ITL 已满足机器消费契约，验证其结构后直接使用该文件；否则保留原始结果，并输出最小必要的规范化/关联材料。必要语义约束、状态效果及指令来源必须可读回；如果无法从 ITL 自身恢复，应以类型化的最小机器索引/关联信息补足，不能把语义仅存在人类报告中。参见 [isla-lang 的多指令数据结构](references/isla.md#isla-lang)。

Node Summary 指机器可消费的节点结果（ITL/AST 及必要机器元数据），不要求另生成一份 JSON 状态摘要。消费者能独立获取符号输入、出口状态、约束、内存效果、终止/分叉及指令对应，不依赖 .smt2 文件中的全局符号名；不需要原始 ELF 或重跑 Isla 才能读取语义。用上游 parser/pretty-printer 验证 parse→print→parse 的结构等价及符号依赖；不能只证明文件能解析。可复用上游入口或薄 CLI，不为无真实数据转换的环节另造程序。

## G4 · 实际工作流与验收

用 `implement` + `tdd` 改写 `workflows/firewall/build.ninja`，优先直接调用实际工具。rule 使用 $in/$out 或 edge 显式变量；不硬编码路径，不将全部流程藏在单体 node-evaluate 或 Bash wrapper。声明机器输入/输出、工具、模型与配置的真实文件依赖；允许固定 firewall 脚本列出全部 Node，通用 CLI 不硬编码。可以提前用 Cargo/Dune/Sail 构建工具，不设计构建系统。生成器、预处理器、推演与 AST 消费均可独立调用；不为每个内部函数机械增加 CLI。

从 [固定 release 对象](references/acceptance.md) 实际跑通 Ninja 全流程，执行 A（寄存器）、B（内存）、C（全部 6 个 firewall Node）。正常入口、状态效果及独立期望见 [验收数据](references/acceptance.md)。实际验证：
- 从干净输出完成，重复运行无变化不重跑；改动 edge 路径或合法输入/工具、删除必要中间语义文件时正确重建；能独立从中间文件继续。机器产物不得由目录时间戳或空 stamp 冒充。
- 不生成或删除全部纯展示产物后，机器推演和语义消费仍正常；必要语义信息缺失则拒绝，不能假装成功。
- 损坏机器输入、错误引用/ITL、工具失败或超时时非零退出，不发布陈旧/部分成功产物；修复后恢复。

主代理直接执行，不等待人工启动。使用 `code-review` 委托未参与实施的独立 Reviewer/Tester 核对真实字节、G1 的职责分离、G2 的状态继承、G3 的机器数据可读回性、G4 的 Ninja 依赖及 [A/B/C 的独立预期](references/acceptance.md)。特别拒绝只拼接独立 Trace、只核对事件存在、错误内存别名或跳过失败路径、只生成展示文件、以及依赖旧 SMT composer 的假完成。按实际模型/角色、最终 head、命令、源码与产物逐项报告通过/失败/阻塞。无真实运行或独立验证不能标记全部通过。

## 交付

用 `pr` 更新当前 PR2 英文标题与正文，说明实际工具/文件接口、Ninja 入口、机器主产物、A/B/C 结果与独立验证、实际局限。清理不再使用的逐指令/自定义 SMT 主路径和未采用的依赖；测试遵循 D007，.audit 只保留记录和必要非可执行证据。按 task-brief-to-pr 清理临时任务书、术语、决策及 Reference 副本。PR2 保持开放供人工审核，不自动合并。
