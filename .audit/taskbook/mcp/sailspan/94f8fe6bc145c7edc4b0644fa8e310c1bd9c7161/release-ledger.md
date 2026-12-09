# 发布账本与独立验收

任务书为 Gitea `mcp/sailspan@94f8fe6bc145c7edc4b0644fa8e310c1bd9c7161` §4–§7；接手基线为 PR5 `bc24cd389aac2ed38cab319c5e81e8507690396a`，任务书导入提交为 `f42f4f11bdec670bc0e22193c12486f89d28e80a`。共享约定为 `ae0cf476e1ca4eef3e191a7b6f0a85774a3a6066`。原始要求保留 39 个原域与 24 个短包对照。EXB2 的成功与错误返回均由宿主原地读取缓冲区；该条在发行版 `917cceb7` 的 `docs/benchmarks.md` 和实际发布源码中核对。网络观察沿用 ingress 交付。

## 机器结果和复验

正式逐组状态、每行 SHA-256 及其报告仅在 [发布账本](../../../../../results/v0.1.3/ledger.json) 维护。[运行入口与旧义务承接](../../../../../docs/release-ledger.md) 给出初始构建、恢复和最终检查命令。两轮数据分别针对对应的二进制和宿主契约。

- 初次基线在 60 秒逐行预算下实跑 63 行。原域 10 个普通等价、2 个普通未决、27 个超时；短包 24 个普通等价。重建 bc24cd3 的 `verify --check-summary` 仍返回局部投影与 undecided。独立从 `42975da04d1a9a222d70f94f2a1be6f300f2e962` 导出并构建证明程序后，`just_drop-ebpf` 给出两个单侧与两个跨侧闭合声明。两侧字节、布局、契约、完整报告、八个结果查询和回执重验，正式成绩为 1/39、0/24。该轮数据与运行程序身份可在 `d72411bc2f49fadd9ab2e40827153b7761628d45` 回看。
- 当前使用 PR5 提交 `8c866df7413f84f28b8043276a5cd92904bc5572` 的 first-finish.v1 与显式 EXB2 原地读取，并包含 PR7 的合入。独立导出 `7f3c32c6fa3d631189135231162b35a2d2c83f46`，从原始源码运行 `cargo build --release --locked --offline`。同一普通和源级验证器 SHA-256 为 `c4df687227b54cb85ac2a4ca67eb79b4d269941b1a9c10c527fd6e6cd0aa1bac`。固定支持集和生成源在全新内核工作目录中重建。工具为 Darwin arm64、Rust/Cargo 1.100.0、LLVM 23.1.1、Z3 5.1.0、Rocq 9.2 / OCaml 5.2.1、Python 3.14.7。
- 新运行预算分别为 verifier/replay/certificate 每次 60 秒、Z3 每次 30 秒、每行子进程合计 300 秒，4 个工作线程。普通原域报告 11 个 equivalent、28 个超时，短包 24 个 equivalent。35 份压缩报告按内容寻址，所有超时保留独立行。fresh 源证明仅关闭 `just_drop-ebpf`。其 eBPF ELF 中两个词的文件偏移为 64、72，解释器 image 中为 0、8。两侧第 1 步静默，第 2 步首次返回 action 1（DROP）；此前无可见事件，入口对象保持。实际内核重建四个闭合声明，同时独立核对 49 项支持库源、适配器、两侧字节、源定理与 ABI。正式原域 1/39、短包 0/24。未来 PR6 的 RHS/solver 统计要从对应实际消费路径采集，本次证明没有对这些优化作实测主张。
- 两个 map 工作负载共 6 行绑定 `nan-mu/xpost@9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56` 租约。已直接检查该提交的 `src/map/mod.rs`、`src/xdp/{ingress/mod.rs,mod.rs}` 和 `xpost-test/common/src/exam/{just_tx,firewall}.rs`。控制面只在 lease 释放后读 map。单次 word 写与拆分 byte 写不足以构成可见差异，6 行均未据此关闭。

## 审查与交付范围

实现 `008cbcf66f00bad49fe6531863547c4951de252f` 的独立审查由总控组织，指出重证失败后旧终态残留、普通运行子进程缺时限、损坏缓存阻断恢复、空终态可被 inspect 接受、源证明依赖或文本匹配不充分。修复与真实控制在 `d72411bc2f49fadd9ab2e40827153b7761628d45`；`06aee4c` 进一步接上结构化源命题、独立 ELF 段偏移、完整依赖和对等二进制身份。两路独立复核针对 `84bc5e0f14dd51a89740399d0aa1b05f82fa51b3` 启动，最终意见由总控收集。主验与独立结论分开记录。

实际检查使用 `PYTHONPATH=scripts python3 -B -m unittest discover -s scripts/release_checks -p 'test_*.py'`，49 项通过。负例覆盖漏行、错二进制、缩域、EXB2 ABORTED、伪造终态、改生成模型和 DropImage、错误首次终止步、缺失支持源码、损坏缓存、超时及撤下失效证明。真实输入可用 `python3 -B scripts/release_ledger.py inspect ARCHIVES results/v0.1.3 --binary TRUSTED_CLI` 核验。正式命令为 `python3 -B scripts/release_ledger.py check ARCHIVES results/v0.1.3 --binary TRUSTED_CLI --support SUPPORT --generated GENERATED`，任何未决原域行或短包使整批退出 1。

本次里程碑交付固定输入、可恢复账本、可独立运行的正式接受器、首行源证据与负例。总任务原域仍有 38 行、短包仍有 24 行缺少适用的完整证明或合法独立重放。全域 ranked 组合、新的显式符号证明、map/helper/fault 路径由相应生产者与独立检查器继续接线，最终集成的矩阵仍须针对 main 再运行。
