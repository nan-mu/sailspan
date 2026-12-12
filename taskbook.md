# Sailspan · 收尾 T01 的语义断言与预算中断检查

[PR5](https://github.com/nan-mu/sailspan/pull/5) 已合入 `nan-mu/sailspan` 的 `main`，合并提交为 [8ea36cd](https://github.com/nan-mu/sailspan/commit/8ea36cdde3345ecb90ece15ad6e3a95f0b621763)。T3 Code 用 `task-brief-to-pr` 从最新的 `origin/main` 创建独立工作树和新分支，推送并开一条以 `main` 为目标的新 PR，保持开放待审。不向 PR5 推送，不代为合并。以 GitHub 实际分配的编号为准。

审核基线 [c049867](https://github.com/nan-mu/sailspan/commit/c049867839d460a73d8d99cf1fee8b36739f18fd) 的[七项已通过](tests/t01.md)。本轮只修以下两处测试判据，沿用同一份 T01 ELF、六个库内测试和一个公共入口集成测试。在原函数内增加断言或表行即可。保留[前轮任务书](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/c12714444b173fbc160f5e6679d7009933399c02/taskbook.md)的行为预期和测试范围，不重新执行其交付步骤，不恢复历史套件。旧 issue 的暂停说明已经由维护者重启 T01 的决定取代。

## 1　按历史、来源和版本判断同一性

用 `tdd` 核对 [#69](https://gitea.nas.nan-mu.cc/mcp/sailspan/issues/69) 和 [#94](https://gitea.nas.nan-mu.cc/mcp/sailspan/issues/94)。先读 [histories.rs](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/inference/t01/histories.rs#L401) 的迁移与输入检查、[versions.rs](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/inference/t01/native/versions.rs#L418) 的作用域检查，再查 [query.rs](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/inference/t01/query.rs#L173)、[native.rs](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/inference/t01/native.rs#L349) 和 [tests/t01.rs](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/tests/t01.rs#L310) 中同类判断。

- **允许等价复制。** 在相同原始输入、迁移历史和时点下，保留同一逻辑绑定、路径条件、状态值及来源的独立副本应通过。对依赖分配地址的断言，改用可区分的逻辑引用、定义来源、版本和关系。现有断言已独立覆盖的，指出覆盖位置即可。检查 `Arc::ptr_eq`、`as_ptr`、`std::ptr::eq` 和以事件地址建表的用途。不得把同一内存地址作为语义成立的必要条件，也不要靠删掉检查、改比调试字符串或只比最终值取得通过。
- **仍要排除同值错源。** 查询必须引用既有森林中的正确发生，保留到达、位置、指令内次序及种类。例取 n=2，查键末字节须追到第二轮 W。换成另一条 b 分支同轮同值的写入也应失败。核对前驱输出、迁移输入输出和后继输入在同一组原输入下对应，保留条件双向等价、作用域和字节来源检查。不能用返回值相同证明历史相同。
- **编号复用只是一种可能。** [作用域查询](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/inference/relations.rs#L74) 应接受当前定义，拒绝同号异域的非法引用。不能要求底层分配器一定制造编号冲突，也不能在未发生冲突时跳过负例。可在原映射表里取一个合法的当前符号，保留 native 编号，换成确定不属于该定义的 scope，以同一良类型表达式调用 `check_scoped`。在可达现场，正确引用可满足，错误引用须因作用域不匹配被拒绝。若实际历史出现同号的不同定义，继续检查隔离。共同前缀的真实共享定义须仍可用。

本项针对测试。保留生产端现有共享和缓存策略，不要求改变 Isla 的编号方式、引入新公共接口或实现通用等价检查器。

## 2　验证预算究竟在哪里、因何耗尽

用 `tdd` 补强 [stage3_symbolic_histories](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/inference/t01/histories.rs#L615) 已有的 `max_steps = 9` 分支。沿 [instruction_step](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/local.rs#L438) 和 [Pending 构造点](https://github.com/nan-mu/sailspan/blob/c049867839d460a73d8d99cf1fee8b36739f18fd/src/whole_model/inference.rs#L1222) 核对字段含义。仍然只运行同一程序的完整预算与原有短预算两种情况。

| 检查 | 期望 |
| --- | --- |
| 截止位置 | 长包已经完成槽 0–8，下一条是槽 9 的条件跳转。独立从实际 ELF 取得 xdp 节的文件起点，按起点加 9×8 字节核对 `Pending.location`。不能混用槽号 9、节内 PC 72 和文件偏移。 |
| 中断原因 | 唯一未决明确指向执行步数用尽，不能接受路径探索额度耗尽、求解未知或泛化的未决。当前 `detail` 是字符串，检查足以区分原因的稳定信息即可，避免绑定整句措辞。 |
| 已完成前缀 | 长包保留 E→A、L≥16 的合法域、A 在槽 8 对 packet[4] 写入 0x33 的效果和发生记录。尚未选择 B0 或 B1，不能提前给出方向或返回。短包 E→S→X 仍完整返回 2。完整预算下无故障、无未决。 |

在现有检查中能够分辨“状态正确但报成槽 8”和“位置正确但误报为路径预算”两种错误。诊断应能看到期望与实际原因和位置。若现行生产输出确有错误，先用同一 T01 定位，修正仅限直接原因并复核受影响行为。

## 独立模型验证要求

由未参与实现的独立 Astra 6.3 用 `code-review` 读取基线、上述议题、最终 diff 与实测结果。从实际的 `analyze_linked`、`check_scoped` 和 `analyze_xdp` 调用追到断言，说明为何等价副本和不复用编号的实现能通过，错轮、同值串支、同号异域、错误中断位置或原因会失败。可用静态反例核对，避免新增测例。确认公开查询仍引用正确的森林发生，入口域和原有七项检查没有弱化。按两项分别给出通过、失败或证据不足，附角色、提交、代码位置和依据。修正后只复审受影响部分，缺少独立证据时注明待审。

## 验收与交付

在新分支最终版本执行，保留这次运行的输出摘要。

```sh
cargo fmt --all -- --check
cargo check --locked --all-targets
cargo test --locked -- --nocapture
```

默认发现且通过原七项，零忽略、零过滤。保留 8 个 lookup 叶各自的命中和未命中结果、17 条退出历史及原有逐项核对。用 `pr` 在新 PR 正文记录两处改动、独立审查结论、实际命令和结果。回读确认目标为 `main`，远端 head 与所验版本一致，返回新 PR 链接和 SHA。公开正文不附私有任务书、私有链接或原始讨论。

共享依据固定在 Gitea main `02e190be50f686aaffb4a720c1611e1a1347c84c` 的[术语](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/02e190be50f686aaffb4a720c1611e1a1347c84c/GLOSSARY.md)、[决策 D007、D026、D029–D032](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/02e190be50f686aaffb4a720c1611e1a1347c84c/decisions.md)及[环境边界](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/02e190be50f686aaffb4a720c1611e1a1347c84c/docs/adr/0002-upstream-isa-xdp-adapters.md)。
