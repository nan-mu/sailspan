# Sailspan 设计沿革与出处

适用要求见 [项目决策](../decisions.md)。下表按会话保存设计、后来的修订和固定出处。历史任务书说明当时怎样交接。能够由用户原话或已记录确认支持的内容才作为当前决定。

| 讨论 | 当时的设计 | 后续承接 |
| --- | --- | --- |
| 11 月 26–28 日 OpenSpec 与 PR1 | Sailspan 独立于 Classifier。首轮接收真实 eBPF ELF object。稳定指令表保存机器码位置和重定位，节点及边界引用编号。LDDW 两槽对应一条指令。跳转目标在块内则拆分。用发布包里的 firewall 作为一个真实集成例。 | 保留 object、稳定编号、分块和 Rust 测试组织。单个 firewall 是当时的验收范围。[PR1](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/7ec0a5c64026182fe698c7662fc88727091b260a/taskbook.md) |
| 11 月 28–30 日 PR2、PR3 | PR2 用独立 Isla/Islaris 实例验证符号绑定，曾采用 ITL AST 和 Ninja。随后采用单一 Cargo Rust 入口，以 isla-sail 编译 Jib IR、isla-lib 推理，分别构造直线节点和边界的状态关系。 | 原生 Sail/Isla 和局部关系保留。Ninja 和 ITL 路线留在历史。旧版 helper 必切边界的规则由 D025 修订。[PR2](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/1eeccdb1ef4f3b87c763893878c92a5699ee9125/taskbook.md) · [PR3](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/8fc143ecdb2985f9e7c11dc99274409b878157d8/taskbook.md) |
| 12 月 1–3 日 PR4 和 PR5 | 长期目标是共同输入下真实机器程序的可观察语义一致。由 Sail 建模 XDP 状态和事件，Isla 推理，比较器检验。保留上游 ISA，独立建模 XDP 环境。helper 保存完整通用参数及栈现场。39 组沿原命题判断；报告不一致时，人工读机器码的理由须与程序输出互证。反例归因保留源码、机器码、Sail 语义和证据。 | 存储语义、完整 helper 输入和原命题对照原则保留。跨架构比较留到对应任务。[PR4](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/dff1098d175d791c6fe7d46135987783966bdbcb/taskbook.md) · [XDP 适配 ADR](adr/0002-upstream-isa-xdp-adapters.md) |
| 12 月 4–5 日 PR5 和循环讨论 | 最初提出 everything-on-register、两阶段求解和 Rocq 先行。随后按适用论文及其前提设计算法，参考 K2。固定偏移与依赖输入的偏移都保留精确语义。copy 关注每轮索引与从结束地址和长度恢复起点。 | 取消第一阶段绝对零查询、全部访问固定槽、Rocq 先行。后来的 D024 明确 PR7 静态转写不自造 ite，保留 Sail/Isla 已有表达。copy 的完整输入域留给 PR5。[PR5](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/45a302dd02327c9c8d610e0f1d30ebf4c40cd1ae/taskbook.md) |
| 12 月 7 日 PR6、PR7 与《形式化验证原则》 | PR6 先解决两项数学核心：保守完整提取影响观察的指令块，以及保语义的状态简化实际参与后续推理。PR7 单独处理 stack、map、ctx、packet。证明从数学问题、假设和性质独立建模。 | D019 保留两项数学义务。当前工作还需接通真实 object。证明时序和方法分别见 D018、D028。[PR6](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/003e076d588287927f4dec7ce05e28e35e5ffef9/taskbook.md) · [PR7](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/fbc6c7df8b983607324d7fad746263b7f51fc3a1/taskbook.md) |
| 12 月 8 日组会后 PR6 | 实际指令切成直线程序。条件跳转是显式迁移。依据程序和环境语义自动产生观察需求，沿真实到达路径求观察字段，继承适用状态与计算。循环多个退出及其真实组合都保留。 | D026 明确后续分工。第二阶段纯结构，第三阶段按真实路径推演，第四阶段查询。[组会后对照](https://chatgpt.com/library?file_id=libfile_043886f545a88191875100eb708d178c&account_id=personal) |
| 12 月 9–11 日完整推理委托与《整理审核结果》 | 从 39 组的总目标收敛到本轮 eBPF，撤回偏离方法的实现。PR7 以 Sail 静态转写，信息只可保守多列，按到达状态才能确定的观察交 PR6。源节点有固定 IR 和一份输入集合，迁移有独立映射。正向推演所有可行节点，森林共享前缀并保留完整历史，观察树引用现有节点。 | D024–D029 为当前方法。helper 可与顺序指令同节点。EXIT 作节点，跳转为迁移。Rust/GDB 按需。Sol 主做，Astra 低频复核。PR7 后续入 PR5，PR6 rebase 后入 PR5。子函数、RV32、完成 PR5 及跨架构验收后置，PR7 独立完成标志暂缓。[逐轮记录](https://chatgpt.com/library?file_id=libfile_75b3a7efa4688191a884a45905fecc18&account_id=personal) · [同一 store 的组会案例](https://chatgpt.com/library?file_id=libfile_1eb20993bb7c8191a2afdd0a20e95b0e&account_id=personal) |

## 需要保留的问题

- D019 与 D026 的交接需要实测。前者要求完整提取相关块并让精化参与后续推理，后者要求第二阶段只做结构分析，第三阶段推演所有可行节点实例。可用最小机器码检验静态依赖是否足以提供完整候选，以及精化能否发生在已有现场的信息范围内。若查出必须改变阶段职责或把相关性当可达性剪枝，请向维护者提交具体例子。
- PR7 的独立完成标志仍由维护者暂缓。原始 Sail 对照、类型和来源检查是已有语义核查。若合并必须依赖未决定的门槛，请带最小 object 说明影响。
- 历史材料由可检索的用户消息、已记下的逐轮答复以及 Gitea 固定版本交叉核对。早期任务书可追溯当时如何交接。尚未取得此前所有会话的完整逐字记录。
