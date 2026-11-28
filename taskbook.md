# PR1 · 整理 Rust 测试与审计交付

目标 PR：[nan-mu/sailspan#1](https://github.com/nan-mu/sailspan/pull/1)，审核基线 `fd6f8fb7fb0e169668710070a8070b4a0970ee7b`。在现有 PR 的 head 上修订，不另开 PR。只改变测试组织和审计交付，不改变 Node Generation 的功能与产物契约。

项目约定：[main @ e45b240 的 D007](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/e45b240f795b6127279db75d5dd649a76dafe312/decisions.md#d007--rust-测试组织)。原始 G1–G3 及其验收仍有效，见[上一版任务书](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/3498ccc80a7de62e7807f651967d6be5d720da59/taskbook.md)、[发布对象](references/ebpf-object.md)和[产物契约](references/node-artifact.md)。

## 目标

### G1 · 单元测试归位

用 `implement` 和 `tdd` 整理 [tests/artifacts.rs](https://github.com/nan-mu/sailspan/blob/fd6f8fb7fb0e169668710070a8070b4a0970ee7b/tests/artifacts.rs) 中现有的六项人工构造 ELF 测试。根据各断言实际覆盖的职责，将其移入对应 `src/` 模块的 `#[cfg(test)]` 测试中；需要时拆分断言或共享最小的测试构造辅助代码。不为保持原来的测试数量而制造重复测试。保留双槽指令、非法目标、节点拆分、文件篡改与所有权、跨 section 的 JMP32、调用与重定位、截断 CO-RE 数据等原有回归覆盖。非平凡输入和断言须有面向人类的注释。

### G2 · 唯一的真实 firewall 集成测试

用 `tdd` 将本轮唯一的端到端集成测试放在 `tests/firewall.rs`，由 `cargo test` 管理。输入来自 [libbpf-mcu v0.1.2-rc.1 的 firewall.7z](https://github.com/nan-mu/libbpf-mcu/releases/download/v0.1.2-rc.1/firewall.7z) 中的 `objects/firewall_bpf.o`。允许测试下载固定版本的压缩包后在系统临时目录中校验、解压并运行；也允许直接把同一发布对象作为 `tests/fixtures/` 下的固定 .o 文件，以便离线运行。两种方式均须核对原始对象身份和摘要（见[发布对象](references/ebpf-object.md)），不得以重新编译的对象或合成 ELF 代替。选择随仓库保存 .o 时，不声称该集成测试覆盖压缩包下载和提取；保留原 G2 关于真实发布输入和提取链路的验收证据。

通过 Sailspan 的正式公共入口运行对象解析、反汇编、Node Generation、双文件写出与读回。所有运行中产生的文件使用系统临时目录并清理。基于 LLVM 的独立参照核查执行段、指令位置、操作数、重定位和每条指令的 Node/Boundary 归属、静态跳转目标以及产物关联与稳定性。将现有 [verify-firewall.py](https://github.com/nan-mu/sailspan/blob/fd6f8fb7fb0e169668710070a8070b4a0970ee7b/.audit/taskbook/mcp/sailspan/firewall/verify-firewall.py) 中仍必要的独立验证断言纳入 Rust 测试；可使用 LLVM 实际输出或可追溯至独立 LLVM 结果的固定预期，不得以 Sailspan 自己生成的结果作为唯一正确性依据。单看 22 条指令、6 个节点、6 个边界的数量不算通过。不得在 `cargo test` 通过的情况下静默跳过此测试；依赖不可用应如实报告未验收项。

### G3 · 审计与最终交付树

删除 `.audit/taskbook/mcp/sailspan/firewall/verify-firewall.py`，不在其他位置保留等价的 Python 测试程序。遵守 D007，将测试实现与审计证据分开。保留仍有用的既有审计 Markdown、原始产物证据及摘要；更新记录中的当前验证入口、实测结果与引用，将旧 Python 命令明确标为历史记录，不改写已经发生的实验。

交付前以最终 head 的文件树及 PR diff 对照本轮导入路径清单，确认导入的 `taskbook.md`、`GLOSSARY.md`、`decisions.md`、`references/` 及其他临时任务书附件均未留在开发仓库最终树中，且未误删原有项目文件或 Rust 测试。任务书的历史提交允许保留；不重写历史。

## 独立模型验证要求

用 `code-review` 审查完成整改的固定代码快照；主代理提供本任务书、上一版仍有效的验收契约、D007、实际测试代码、PR diff、运行输出和相关发布证据。

- G1：逐项追踪原六项测试的断言到新位置，核查是否丢失回归覆盖。仅移动文件但保留多个人工 ELF 集成测试，或删除原断言导致错误实现不再被检出，不通过。
- G2：从 `cargo test` 的真实 firewall 集成测试追踪固定输入、公开入口和实际产物；检查预期独立性和临时目录清理。若替换为合成输入、只校验数量、跳过真实测试，或错误声称 .o fixture 覆盖压缩包提取，不通过。
- G3：检查最终交付树和导入路径清单；如果 `.audit/` 仍有验证程序、存在 Python 测试替代品、导入文件仍在最终树中或误删原有文件，不通过。

区分原始 G1–G3 与本轮 G1–G3 的验收状态。核查历史证据仍适用于未改变的功能；主代理实际运行本轮整改后的完整 Rust 测试套件及仓库已有检查，独立模型审查相关代码和真实输出。记录实际模型、审查快照、逐项结论和证据；未验收不得判通过，修复发现后仅重审受影响项。

## 交付

用 `pr` 更新现有 PR1 的英文说明，记录测试布局、固定输入来源、实际运行命令及结果、原覆盖保留情况、清理结果和独立模型结论。保持 PR 开放待用户审核，不自动合并。
