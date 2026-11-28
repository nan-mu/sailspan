# PR2 · Firewall Node Evaluation

代码仓库：`nan-mu/sailspan`。继续 [已开放的 PR2](https://github.com/nan-mu/sailspan/pull/2)，本轮起点为 head `4ab8ef0b9448dcc1a7b602899bf390856ee2f672`。在其独立 worktree 内先 fetch 并 rebase 到最新 `origin/main`，确认包含 PR1 合并提交 `ae0df8439dd30d38105beaa7164795e433dda412`；PR base 保持 main。不另开 PR，不保留旧接口、旧 schema 或独立双指令 example 的兼容层。共享记录以 Gitea main 固定提交 `e45b240f795b6127279db75d5dd649a76dafe312` 的 [术语](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/e45b240f795b6127279db75d5dd649a76dafe312/GLOSSARY.md) 和 [决策 D002、D004–D007](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/e45b240f795b6127279db75d5dd649a76dafe312/decisions.md) 为准。

## 目标

用 `implement` 接通两个独立的 CLI：Node Generation 从真实 firewall eBPF Object 生成 Instruction Table 和 Node Artifact；Node Evaluation 消费同一对象和前一 CLI 的文件产物，利用 Sail、Isla 及本分支已有的 ITL 符号关联方法，推演每个 Node 的内部机器指令并输出 Node Summary。使用一份手写 Ninja 脚本贯通两者。本轮必须实际跑完全程；不设计新的编译系统或通用构建框架。

## G1 · Node Generation CLI

从 PR1 已合入的 Rust 实现（[当前入口](https://github.com/nan-mu/sailspan/blob/ae0df8439dd30d38105beaa7164795e433dda412/src/main.rs)、[产物类型](https://github.com/nan-mu/sailspan/blob/ae0df8439dd30d38105beaa7164795e433dda412/src/artifact.rs)）继续，提供直接接受原始 `.o` 路径及输出位置的独立 CLI，不要求用户为节点生成传入 7z 文件，也不将归档下载写进通用对象解析接口。复用已有 ELF 解析、指令编号、节点划分和验证逻辑，允许调整 CLI、类型与文件格式，不另造第二份指令表。产物保存原始对象身份/摘要、section、slot、slot_count、重定位、Node 与 Boundary 的指令 ID 引用，保留节点间潜在静态目标，不进行条件求值。

真实输入：从 [libbpf-mcu v0.1.2-rc.1 firewall.7z](https://github.com/nan-mu/libbpf-mcu/releases/download/v0.1.2-rc.1/firewall.7z) 提取 `objects/firewall_bpf.o`。使用 [已合入的 release 校验信息](https://github.com/nan-mu/sailspan/blob/ae0df8439dd30d38105beaa7164795e433dda412/src/release.rs) 核对归档及对象；对象 SHA-256 为 `d37ae51e9cf13b9d2ae7f893877dc3b7ada17e03d824a241cc90dba892dedce4`。不得重新编译 C 源码生成替代输入。提取与校验可独立准备，不新增第三个分析 CLI。

用 `tdd` 从新 CLI 入口核对真实对象产生 22 条逻辑指令、23 槽、6 个 Node、6 个 Boundary，且所有指令恰好归属一个 Node 或 Boundary。以 [已审核的指令表](https://github.com/nan-mu/sailspan/blob/dd7b2fa189b3daf258655d9bc47dcc6adf8d5f0d/.audit/taskbook/mcp/sailspan/firewall/disassembly.json) 和 [节点产物](https://github.com/nan-mu/sailspan/blob/dd7b2fa189b3daf258655d9bc47dcc6adf8d5f0d/.audit/taskbook/mcp/sailspan/firewall/nodes.json) 的语义内容为参照；不要求新版文件与旧 JSON 字节相同。

## G2 · Node Evaluation CLI

提供另一个独立、可直接运行的 CLI。它只通过文件接口消费原始 eBPF Object 和 G1 输出的指令表、节点产物，不隐式调用或重跑 G1，不依赖 G1 进程内状态。检查对象与指令表、节点与指令表的对应关系，拒绝不匹配、截断或无效引用。当前指令表的原始字节位置为 `section.file_offset + 8 * instruction.slot`，长度为 `8 * instruction.slot_count`；不得从反汇编字符串重新编码，或把 Instruction ID 当作槽编号。

复用本分支已有 [Sail 适配层](https://github.com/nan-mu/sailspan/blob/4ab8ef0b9448dcc1a7b602899bf390856ee2f672/examples/islaris-symbol-binding/footprint.sail)、[ITL AST 与状态关联原型](https://github.com/nan-mu/sailspan/blob/4ab8ef0b9448dcc1a7b602899bf390856ee2f672/examples/islaris-symbol-binding/bind.ml) 及 [固定上游依赖](https://github.com/nan-mu/sailspan/blob/4ab8ef0b9448dcc1a7b602899bf390856ee2f672/examples/islaris-symbol-binding/UPSTREAM.md)。允许重构或替换样例专用接口和代码组织，优先复用 isla-lang、Islaris 的已有语义、转换及符号操作，而非重新编写 ISA 解释器。需要解决真实对象中出现的指令、内存、双槽编码或上游适配问题，不能以工具不支持为由自行缩小范围。

每个 Node 独立建立符号入口状态；同一 Node 内按 Instruction Table 的顺序，对实际机器码独立获取 Isla Trace，并按状态位置、访问器、位宽及读写版本关联前一指令出口和后一指令入口。将原型中的固定两条指令、固定寄存器及固定连接推广到当前对象实际需要的指令序列和状态。局部符号作用域隔离，保留未修改状态、内存效果、局部条件及 ISA 异常/分叉；不能按临时符号名直接合并。连续执行同一节点可作为对照，不替代独立 Trace 后的状态关联。不同 Node 不共享入口符号或前序节点状态。Boundary 仍保留为结构记录，不执行跳转、Helper 或 EXIT，不推导可达性或进行跨 Node 组合。

输出每个 Node 的可读回 Node Summary，包含 Node ID、原始指令引用、符号输入/输出、局部条件、内存读写效果、完成状态，并链接实际原始 ITL、工具版本/配置及关联证据。采用可复用的结构化数据与既有 AST；不规定额外的通用 IR、JSON schema 或宿主语言重写。错误、超时、不支持或未解析条件须如实报告；任何必要普通节点无法得到完整的局部语义都标明本轮未完成，不能把只输出 Trace 或错误状态当成成功。

### 当前 firewall 必须覆盖的语义

用 `tdd` 以 [eBPF ISA 规范](https://docs.kernel.org/bpf/standardization/instruction-set.html) 和 [ELF 重定位规范](https://docs.kernel.org/bpf/llvm_reloc.html) 作为独立参照：

- ALU32 写入高位清零，ALU64 保持对应位宽的模运算。至少核对 n0 中的 MOV/ADD 依赖，最终 r2 是读取 ctx data 后的 r1 加 14，而不是独立的新 r2 输入；n4 的 r1 来源于入口 r0。
- n0、n1、n5 的 load/store 保留符号地址、访问宽度、值、顺序、局部前提及内存状态传递。n5 的 32 位读取、加一、写回必须体现同一地址的状态关联和模 2^32 运算；不把每次读无条件变成不相干的 fresh value，不擅自假定符号地址不别名。用同地址 store/load 或独立参考执行核对读写语义。
- n3 的 Instruction ID 12 是带 blacklist ELF 重定位的双槽 LDDW，必须消费完整 16 字节，只计一条逻辑指令。保留真实符号、重定位及未解析信息；区分对象中的编码占位值与运行时的符号地址。保留其局部符号效果及四处 CO-RE 重定位的相关身份与前提，不伪造 map fd、地址、目标 BTF 或重定位完成状态。本轮研究未加载的原始对象，不要求构造运行时布局。
- 六个普通节点都实际推演。以 ISA 及具体字节的独立预期检查局部关系，可用 Z3 双向关系、反例和 Islaris 已有规则进行验证；保留必要的局部路径/约束，不能通过矛盾前提得到空关系后宣称通过。无需在本轮证明通用归一化算法或为整个 firewall 建立 Rocq 定理，也不将旧双指令证明作为真实节点验收。

## G3 · 手写 Ninja 流程

用 `implement` + `tdd` 提供一份可直接运行的手写 `build.ninja`（可放在 firewall 工作流目录并明确入口），仅编排数据处理流程。以下是文件依赖关系，不强制具体可执行文件名称或参数：

```text
firewall_bpf.o
  └─ Node Generation CLI
       ├─ Instruction Table
       └─ Node Artifact
            └─ Node Evaluation CLI（同时读取原始 .o 和 Instruction Table）
                 └─ Node Summaries + 原始 ITL / 关联证据
```

将原始对象、前阶段两个产物和实际使用的可执行文件作为相应 Ninja 任务的依赖。Ninja 必须真实启动两个独立 CLI，等待 G1 完成后才运行 G2；不能用预置 JSON、固定机器码或单个 CLI 的内部流水线冒充。输出位置可由脚本指定；处理重复运行及失败后的重新执行，不允许陈旧或部分输出被误认为成功。可以沿用 Cargo、Dune 等现有工具独立构建 CLI 及依赖、准备真实对象和 Isla IR；Ninja 本轮仅串联两个分析阶段，不编写通用编译/依赖管理系统、不生成 Ninja 脚本的生成器。

从干净输出目录实际运行 Ninja，保留实际命令、退出码、原始对象摘要、G1 生成的文件及六个 Node 的完整推演结果。另从普通命令行分别执行两个 CLI，确认 G2 在只获得对象与 G1 文件后即可独立运行。用不匹配对象或被篡改的指令/节点引用核对消费者不会静默成功。保留与当前入口有关的 Rust 原生单元/集成测试，遵循 D007，不在 .audit 中提交可执行测试代码，不为旧 example 建兼容层。

## 独立模型验证要求

主代理实际执行上述真实 firewall 实验，无需等待人工启动。用 `code-review` 委托未参与实现的 Reviewer/Tester 读取本任务书、固定最终 head、真实对象和 Ninja 产物，独立核对以下问题：

1. G1：确认 rebase 包含已合并 PR1，按原始对象字节和已审核节点参照核对实际生成的分区、编号、双槽及重定位；仅复制旧产物或输出固定数量不通过。
2. G2：追踪实际输入字节 → Sail/Isla 原始 Trace → 状态关联 → Node Summary；独立复算 n0、n3、n4、n5 的关键状态效果，确认所有 6 个 Node（共 16 条普通逻辑指令）均完成，Boundary 未进入局部推演，节点之间不串联。无效内存关系、丢失重定位、硬编码结果、只分析部分节点或把失败当成功均不通过。
3. G3：独立复现从真实对象经手写 Ninja 的完整流程与两个 CLI 的独立调用；核对 Ninja 使用的是本次 G1 输出，G2 确实消费这些输出及对应对象，失败输入不能得到成功摘要。不把原双指令测试通过当作新流程通过。

逐项报告通过、失败或阻塞，注明实际模型/角色、最终代码版本、命令、代码位置和原始证据；缺证据不得标记通过。复用旧证据时注明适用版本及边界，不把它当成本轮实测。

## 交付

用 `pr` 更新现有 PR2 的英文标题与正文，使其反映真实 Node Evaluation 目标。给出两个 CLI 的真实用法、手写 Ninja 的运行入口、固定对象与模型/工具版本、真实节点结果及独立验证结论。旧独立样例、脚本和无用产物可清理，不引入兼容性工作；保留仍有价值的测试与验证证据。按 task-brief-to-pr 清理临时任务书、术语、决策及 Reference 副本。交付开放 PR2 供用户审核，不自动合并。若真实节点无法完成，报告具体阻塞和未验收项，不声称整条流程完成。
