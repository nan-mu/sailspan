# PR5 观察等价复核

本轮固定任务书为 [Gitea pr5 8095357](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/809535797650a95aabadf1a62946198061c1071c/taskbook.md)，导入提交为 `656e020`。执行基线为仍开放的 [PR4 dbeeb4e](https://github.com/nan-mu/sailspan/pull/4)。继续使用已锁定的上游 ISA、共享环境、RV32IMC 零基址槽位与 dispatcher 绑定，以及原来的输入契约。正式比较使用 `observation: packet_delivery`，历史报告沿用其原始事件观察方式。

## 整程序验证

本轮在 39 个正式对中建立 **17 个原域等价**。八个 EXB2 的 ELF／解释器对使用固定上游 eBPF 的转移同一性和双侧秩证明。just_drop、case_mark 和 case_swap 的三个发布模式均通过实际 Sail 后态比较。24 个 EXB2 短包对照单独通过。逐行记录原契约、程序及模型摘要、绑定、证据和未决状态。[发布矩阵](matrix.json)

按固定发布索引重新解包 13 个归档和 143 个文件，校验大小和 SHA-256，重建解释器和 AOT 字节，并核对全部 63 份原输入清单的契约、程序、模型、布局和绑定。用 `scripts/release_matrix.py` 的 `prepare_matrix` 重建，再在对应清单加入 `"observation": "packet_delivery"`，通过 `sailspan verify` 生成各行报告。复跑可直接向发布 runner 和严格 checker 传入 `--packet-delivery`，固定发布输入会生成 39 个原域和 24 个短包清单。确认整域结论的行均保留原输入范围。[比较规则和复现入口](../../../../../../docs/xdp-packet-delivery.md)

原 13 个有序事件反例中的八个 EXB2 AOT 和两个 case AOT，已用 `scripts/release_checks/check_raw.py` 的 `verify_row` 从原始输入执行两侧完整机器码。十个旧见证均复现原始事件差异，同时具有相同动作与相同最终包。两个 case AOT 的新原域结论有独立于这些单输入的 SMT 证明。八个 EXB2 AOT 的完整域仍开放。其余三份有 map 或 helper 的旧见证需要相应的观察定义。[十个旧见证的完整独立轨迹](historical-witnesses.json.gz)

压缩报告保留各行原始 SMT-LIB。使用同一优化构建重跑对应 `verify`，并用 `scripts/check_release_matrix.py` 的 `check_row` 逐项核对正式判定、原域和 Z3 极性。原先从干净源码重新生成的三个 IR 与本轮模型逐字节吻合。

| 固定模型 | SHA-256 |
| --- | --- |
| upstream eBPF | `db9736dfb473c87d55dc38d9d8ee3b5736fac4b1c725df194c592b781a20ebfe` |
| upstream RV32IMC | `4e6adde56e7ee90594cba3009841b7e9928861fd7e13f02e62de035ed15840b7` |
| load-time checker | `244ef6f53380592cbf21ea261f1f0e7f93c8d6a2fe9ab2a1854e7138d6f9dede` |

自编正反测试覆盖独立写入换序、恢复原字节、符号地址可别名、实际读值决定后续写、故障前缀和 helper 现场的边界。语义差异见证通过 `replay` 和 `check-certificate`，改动原始事件会被两者拒绝。另以早前重建的 RV32 Jib 修改版做负控。该版实际 Sail 将包访问事件标签从 `0x02` 改为 `0x03`。正常入口返回 `undecided` 并保留 context 写入义务。原上游模型对同一对程序得到 `equivalent`。[原模型正控](original-source-control.json.gz) · [实际重建模型负控](real-source-mutation.json.gz)

独立评审由 GPT-6.2 Astra 在 `470d0ce` 发现包长入口可以接受历史模型。修正后在 `9e8d7e0` 实测历史 Jib 返回 `undecided`，上游 Jib 得到 `covered`。实际 ranked 正控得出 `equivalent`，常数 rank 对照得到 `undecided`。评审检查了完整历史同一性的证明和作用域。后续 `93b2fcc` 整理了内部参数，重跑实际秩回归和 Clippy。独立评审未签署全部 39 行。

标准审查和规格审查在 `3b49b75` 复核了原 Rust 公开类型、仅在覆盖分析记录区域历史、context 字节按偏移绑定、符号动作的可行分支，以及两个发布入口的 `--packet-delivery`。120 项 Rust 测试、33 项 Python 发布测试、格式检查和 Clippy 通过。41 个通过行共复算 886 条查询，覆盖扩展报告另复算 974 条。

仍有 **22 个原域行开放**。16 个 EXB2 原生行需要双 ISA 循环精化及目标端完整终止。just_tx 和 firewall 的 6 行需要 helper、map、异常前缀与外部可见效果的分类。现有严格入口的逐行检查已用于完成子集。全量严格验收仍未闭合。[noop 首轮的真实回边与退出](noop-first-turn.md)

## 代表包长

为 11 个已核对固定发布源码的工作负载提供可编辑配置。实际 Sail/Isla 在 just_drop、case_mark、case_swap 的原域闭合覆盖。case_mark 仅选 0、81 时在 25 类中遗漏 24 类。加入 82 后，同包长的报文内容分支保留且全部类别获得代表。[源码与机器码证据](../packet-lengths/source-study.md) · [覆盖结果](../packet-lengths/matrix.json)

八个 EXB2 配置已运行。完整长度 8258 可以到达多条内容相关路径，当前执行预算下仍有可达的未完成路径。需要加入循环族覆盖后才能关闭。其余两个工作负载仍需补齐源码选长和覆盖。整程序主任务和代表包长扩展均为部分完成。
