# sailspan PR5 · 复用上游 ISA Sail 模型的 XDP 整程序验证

开发仓库：nan-mu/sailspan。基线为 [PR4 head dbeeb4e](https://github.com/nan-mu/sailspan/tree/dbeeb4e1c6f0750b817a47f85747e603e21a5464)。PR4 尚未合并：使用独立 worktree/branch 从该 head 开展 PR5，若 PR4 仍开放则 PR5 以其分支 agent/pr4-xdp-equivalence 为 base；若已合入，核对 main 是否包含该基线，再以 main 为 base。保留 PR4 及其历史；PR5 留开放供维护者审核，不自动合并或代替维护者合并 PR4。

## 目标与固定边界

实施 [ADR 0002](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/96290ca6fcf00fcffd5139569252d45c6d196eef/docs/adr/0002-upstream-isa-xdp-adapters.md)。共享决策版本为 [96290ca](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/96290ca6fcf00fcffd5139569252d45c6d196eef/decisions.md)，沿用 D004、D006、D007、D010、D011。原始机器码为证明对象，Sail 定义语义，isla-sail 生成 Jib，Rust/isla-lib 驱动推理；不得手写或替换 IR 中的 ISA 语义。上游两套 ISA 模型分别与同一份 XDP Sail 环境组合，不要求生成同一份 IR。将旧 xdp.sail 中自行实现的 bpf_step、rv_step、rv_compact 及其等效重写移出正式证明路径；旧模型仅可作为明确标识的历史回归对照，不能在不支持或难求解时偷偷回退。

保留 [PR4 的固定命题与通用 helper 现场契约](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/dff1098d175d791c6fe7d46135987783966bdbcb/taskbook.md)。尤其保持合法输入域、逻辑对象身份、事件字段及有序观察，不因采用上游语义而改变研究命题。原始发布结果 [39 行及验收](https://github.com/nan-mu/sailspan/blob/dbeeb4e1c6f0750b817a47f85747e603e21a5464/.audit/taskbook/mcp/sailspan/pr4/hardening/README.md) 为基线，非必须复现的 verdict oracle。新结果允许有证据地改变；不得把 26/13 当成目标数字。

## 1. 建立真实上游编译和执行链

用 research、implement、tdd 先完成两侧各一条端到端路径。查 [上游接口参考](references/upstream-interfaces.md)，固定可复现的上游提交、Sail/isla-sail/isla-lib 版本与 RV32IMC 平台配置。优先复用原 eBPF 上游 pin；RISC-V 调研版本仅是接口调查依据，不强制使用最新版本。考虑 v1/v2 concurrency interface、XLEN、编译器和 Isla 配置兼容性。必要时选兼容的上游固定版本或修复工具链；不得以兼容困难为由自行重写 ISA。所有外部源码依赖可审计地固定，优先 submodule。保留可独立核对的上游原文与实际适配 diff、理由及适用条件，禁止静默改动上游指令 decode/execute 规则、寄存器语义、PC 更新、异常处理。

两侧从干净 checkout 通过正常构建入口生成各自 Jib（建议 ebpf-xdp.ir 与 rv32-xdp.ir；具体命名可调整）。生成路径输入必须包含真正的上游模型与共同 XDP Sail 源码；检查产物身份、构建脚本、工具版本和实际调用链。非语义性的生成物规范化允许，记录其变换及保持语义的依据；不可把手写 Jib 当模型来源。展示真实机器码经上游 decode/execute、Isla 到符号状态的最小程序，含算术、条件跳转、load/store 和 return，分别检验 RV32 16/32 位取指及 eBPF 双槽 LDDW、slot PC 到字节地址对应。测试期望来自固定 ISA 规范/上游执行及独立具体执行，不从现有 verifier 结果倒推。正常 CLI 中命中重写的旧指令解释器即验收失败。

## 2. 在 Sail 中接入共享 XDP 环境

用 implement、tdd 完成两侧真实访存及外部调用路径。复用 PR4 仍正确的对象、事件与 helper 领域模型，按需要重构成一份公共 Sail 源码。各自初始化独立状态，从共同契约绑定相同逻辑 packet、长度、ctx、map、参数；物理地址、寄存器和栈布局可以不同。保留 packet/context/stack/map/rodata 的独立身份与地址绑定，字节序、别名、有效范围、初始化和访问失败规则；代码取指/只读数据、内部栈等不可错误归类为可观察 packet/map 访问。上游决定指令如何算出地址、宽度、符号扩展和控制结果，适配层只提供外部环境及观察接口。

eBPF 可从 ebpf_read_mem_bytes / ebpf_write_mem_bytes 的内存接口接入；RV32 应保留实际配置下的地址转换、PMP/PMA、对齐/拆分与异常语义，利用上游读写接口和必要的最小 hook 连接环境。不得把底层拆分事件直接冒充原定义的一条架构访存，也不得把异常或部分失败静默当成成功；明确请求、实际提交和观察的关系，证明观察宽度、值、顺序及失败前缀符合原命题。对无法忠实表示的可达行为留下义务，而不是取消架构检查或过滤事件。只在真实设备/ABI 契约有依据时固定特权、地址空间、扩展和平台状态；不得通过添加输入限制逃避原域。

从正常 verify 入口测试不同物理地址但相同逻辑对象的写入、相同地址但不同对象、边界内外、字节/半字/字/双字的适用访问、非对齐及跨界、读后写、写后恢复、同址别名、ctx 与 packet 区分、指令取指和内部栈不产生伪事件。用独立预期检查实际状态及完整有序观察，不能只看返回码。包含真正等价及真实差异的自编短程序；RV32 拆分、对齐和异常对照必须核查上游行为和既有契约，若出现不兼容则记录具体原因，不擅自修改观察定义。

## 3. Helper 和调用边界

按 ADR 0002 引用的 PR4 通用 helper 现场契约实现。上游 eBPF 的 Call_Request、Internal_Call_Request、Program_Exit 等结果驱动环境调用；内部 call/return 使用上游提供的 continuation。RV32 按真实发布镜像重定位、dispatcher 入口、ABI 和实际控制转移识别外部调用，先执行上游跳转语义，不能凭 opcode 或函数名猜测并跳过机器指令。仅对有契约依据的宿主边界提供 Sail 环境语义；真实内部调用继续运行上游指令。返回值和 clobber、返回地址、栈现场及 continuation 按真实 ABI 和上游接口绑定。具体 helper 的解释由共享 Sail 完成；不在通用参数结构内为 map lookup 专设 Map ID。未知 helper、无法绑定的 ABI 或深度必须明确未决。

沿用 PR4 对完整五参数、当前一层栈及不可变历史快照的正反控制，尤其测试不同物理指针却相同解引用逻辑键、相同指针但不同内容、第五参数及历史栈字节篡改、嵌套当前帧、map miss/hit、返回指针别名和后续读写。完整物理现场用于执行和证据，不新增跨 ISA 物理栈相等约束。测试用实际上游指令进入 helper，不仅直接调用公共函数。保留原有 checker.sail / checker.ir 独立加载时抽象检查路径及子集边界；不得以 checker accept 代替运行时证明，也不在本轮无依据宣称完整 Linux verifier。

## 4. 迁移整程序推理与证书

用 implement、diagnosing-bugs 将现有 Node/Boundary Evaluation、全局符号输入、实际后继、循环证明及等价检查接入新模型。保留原单对象分析入口以及 verify/replay/check-certificate 正常入口，允许迁移 manifest 的模型路径但须记录模型身份并拒绝错误模型/ISA 绑定。两侧符号状态的独立性、同一逻辑输入、实际模型返回的控制流、观察字段及次序均须进入证明。不得通过外部 trace 分类来替代 Sail 的 XDP 语义。Rust 可以编排绑定、符号关系和证明，不得成为未经证明的第二套指令或 XDP 语义。

旧的 eBPF 指令同一性、JIT refinement、内存摘要、rank/cut 及数组优化证明只能在重新建立其对新上游 Jib 和共享环境的适用性后使用。对采用的摘要证明实际原始 Jib 转移、完整相关状态更新与有序观察等价，并解除入口和所有可达前提；包含私有槽、栈重定位、读写别名、对齐、拆分和异常。不得只更新 reviewed digest 或沿用旧局部证明。允许使用不需要大循环展开的可靠归纳、关系摘要或其他可检查证明方法；失败时研究替代方法，不能以固定输出、隐藏未决、缩减域或绕过指令/访存为代偿。

## 5. 重新裁决全部发布程序

从 libbpf-mcu v0.1.3 固定发布资产独立重建原始 13 × 3 程序对、布局、ABI、哈希和全部合法输入域；原 39 行各出现一次，24 行短包控制单列。使用新模型重新验证所有行，包括旧 equivalent 和 different。EXB2 保留 0…8258 字节及有效计算请求，网络程序保留各自原域（包括 firewall 0…1518 和真实 256 项 hash map）；定长或固定头字段子域可用于见证或分域证明，不得冒充全域。保留共同符号包字节、初始 map/ctx/逻辑参数约束。完整 Φ 的非空性、覆盖、确定性（或原约定的非确定结果关系）、终止与观察差异不可满足，或等价强度的可检查证明，才支持 equivalent；different 需合法共享输入和实际双侧可达的完整同前缀首差证明及重放。真实缺口输出 undecided，不可伪造判定。

逐行复核所有旧 13 个差异见证，包含八个 EXB2 AOT 首写偏移/值、just_tx 与 firewall JIT map 访问宽度以及其它旧差异。旧见证失效时提供具体原因、反证和新判定依据。对所有实际差异使用独立执行或独立机器码/ABI 推导检查完整首差前缀；不能以同一个 Sail 观察器自证正确。通过原严格发布验收入口或等效入口，从真实发布清单重建义务，验证模型、工具链、产物、输入和证书身份以及求解器极性；不相信报告自报的 verdict、query count 或空 missing。缺行、重复行、缺义务、错误身份、unknown/timeout、伪造摘要、未决必须使正式验收失败。

## 6. 独立验收与交付

主执行者用 code-review 和 pr 汇总实际代码与证据。独立 Reviewer（优先 Astra；Sol 用于编程/大量 token 工作，不使用 DeepSeek/Qwen4）与实现者分离，读取本任务书、固定 ADR、上游源码和最终 head，不依赖主执行者结论。独立核查：

- 两侧真实执行路径是否调用固定上游 decode/execute；共享 Sail 是否实际编译进两个 IR；是否通过自行实现的指令、手写 Jib、默认返回或旧模型回退掩盖不支持；审查全部语义相关适配 diff 与可信边界。
- 从干净 checkout 重建两个运行模型及 checker，核对确定的源码、配置、工具与生成物身份，执行原有公共入口及新增自编正反程序。故障注入应能检测错误 opcode/PC/扩展、地址与宽度、未观察写、helper 现场篡改、异常忽略及模型语义变化；同时保留真实等价正例，避免一律拒绝。
- 对采用摘要的正常证明路径，修改真正相关的源 Sail 语义并重新生成 IR（即使更新其受信摘要），核实错误摘要不能继续给出 equivalent；缺 JIT 规则、错误栈布局、cut/rank、证据身份和输入域须被拒绝或保留真实义务。
- 从归档复核全部 39 行及 24 行短包控制、所有实际差异的独立首差、证书重放、完整域与严格验收。报告每项通过/失败/阻塞，实际 reviewer 身份与最终 commit、命令输出、证据路径。没有独立证据不得标记已完成。

在一个 PR 交付源文件组织、上游锁定及适配 diff、可重建 IR、模型和正常入口的说明、各行新旧 verdict 对照与可复核证书、必要 .audit 记录、cargo test --locked/格式/Clippy 实际结果。保留原观察命题、原域且全部正式 39 行得到可靠判定、未决为零、短包对照与新旧回归通过、独立验收闭合才算完成。若原先短包对照结论被真实证据推翻，须正式裁决并记录，不能用预期相等覆盖模型结果。阶段样例成功不触发退出；持续查明可达缺口、实现并复验，确实耗尽可行路线时报告实际阻塞、未决义务及复现方法，不把部分完成标成通过。不要新增无关 CI、CLAUDE.md 或 Requirements 文档。保留 PR 开放，等维护者审核。
