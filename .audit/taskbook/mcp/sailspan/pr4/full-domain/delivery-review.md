# Sailspan PR4 独立差异验收
受审提交为 75927b67a66cdb1ed05115d8f57c35ab7f1b20c3。2026-12-02，独立 GPT-6.2 Astra，干净检出的跟踪文件。只读查询 GitHub 确认 PR4 开放、base 为 main、当时 head 与检出一致。报告和原始记录置于忽略目录。未修改、推送或评审发布 PR。

**验收通过。** 39 个原发布程序对中 26 个全域等价，13 个具有合法存在性反例。基线为 8 个等价、4 个差异、27 个未决。13 个差异均在当前 CLI 运行 verify 并分别另起进程 replay、check-certificate。26 个等价均重跑 verify 与关联查询。39 行归档共 6,830 条导出的 SMT-LIB 查询逐条在新 Z3 5.1.0 进程得到预期状态。另行运行 hash-slots.smt2 两次 unsat。此结论限于固定的发布字节、模型及输入契约。

## 身份和合同

读取 b7d0b54:taskbook.md 与 Gitea b6f85ea82953cb0fb73abaf7efb21c26d26aeefe 的原任务书。后者和本地 e4b7adc:taskbook.md 的 Git blob 相同，为 8f05693c1573c17b93b66562b2072e9e3da40acf。GitHub release 463202430 的 13 个资产 ID、名称、大小及 SHA-256 与 assets.tsv 相同。实际重新解压，143 个文件均与 c97b066 清单匹配。对每个程序从 ELF 区段和重定位重构解释器、AOT 字节，逐行核对左右程序/布局、模型摘要、入口和完整展开的绑定。新生成的 39 个 manifest 与 verified.json 中的实例一致，归档报告的 contract 和双方 binding 与 c97b066 的同名报告完全相同。5 个网络程序各 0…1518，8 个 EXB2 各 0…8258；无固定包字节、无额外参数。firewall 的 256 槽 hash 契约通过不同标签约束已占槽键的唯一性，空槽的标签包含独立槽号，按实际查找键读相应值。原任务的自编程序和字段变更对照沿用已审基线，重跑 74 项 Cargo 测试及原三参数单 ELF 入口。加载 checker 单列，未使用 Linux 内核加载作为判据。

在独立临时目录，分别用 model/rebuild-xdp.sh 和 model/rebuild-checker.sh 从最终提交的 Sail 源构建。两个容器实际执行固定的 isla-sail 编译，编译阶段 network none，安装固定工具链的 Docker 层命中缓存。输出逐字节等于仓库 IR。XDP 的 SHA-256 为 e2fb331710d98f2289306ff78b1e7fc4ec96c504f7582c964e30b5e11fe800db；加载 checker 为 244ef6f53380592cbf21ea261f1f0e7f93c8d6a2fe9ab2a1854e7138d6f9dede。审查以已审核的解释器/网络基线为基础，重点对 9011602..75927b6 进行源码差异核查。3cac93b 与本次检出的 src、model 及 Cargo 输入无差异。

## 反例和独立观察

四个旧报告直接交给当前 replay 会因模型身份变更而拒绝。使用旧报告中未经更改的输入作为 witness_inputs 再次 verify，四份新报告的整份 counterexample 与旧报告相同。每份均有 Φ(X) sat、两侧可达 sat、两侧各自轨迹分歧 unsat 和反转首差 unsat。基于当前报告删除右侧首差事件后，check-certificate 四次均返回状态 1，诊断为 right replay observations differ from the witness。较早针对旧报告的身份拒绝单列，不算事件反控。

| 程序 | 首差序号（自 1 起） | 左右原文件偏移 | 从字节复查的访问 |
|---|---:|---|---|
| case_mark AOT | 1 | 608 / 288 | 向包偏移 81 / 40 写 1 字节 |
| case_swap AOT | 1 | 608 / 288 | 向包偏移 81 / 40 写 1 字节 |
| just_tx AOT | 5 | 648 / 344 | 向包偏移 6 / 4 写 1 字节 |
| just_tx JIT | 3 | 608 / 1428 | 同一 map 键，偏移 0，读宽 4 / 1 |

firewall JIT 在两侧同一 lookup 命中后，PC 208 / 500 分别为 6112000000000000 / 03c30200，访问同键 fd5df184，读宽 4 / 1。对 8 个 EXB2 AOT，重新编译并运行上游 ce6693a5 的 eBPF 标量解释器和独立 RV32 整数执行器。每一条包写的次序、偏移、宽度、值和最终动作都与证书相符，RV32 同时核对写指令 PC。每组首次差异均为左侧偏移 39 写 255，右侧偏移 40 写 0。两侧最终返回 2，最终包内容一致。

## 七个 ranked JIT

逐个核对 ELF 访存指令编码、源 PC 与目标偏移数组、可达边及每个带条件规则的 Sail 访问。入口和切点均使用自由包数组，切点使用新数组和任意寄存器/栈，再断言已由入口及归纳证明的不变式。入口和每个切点遍历实际后继，遇到未切断的循环、无后继、未知语义或预算耗尽会留下义务。Isla 对分支可满足性的 unknown 返回错误。按每行秩界的笛卡尔积和实际段长独立复算源界，原生步数界为 (源界 + 1) × 128。

实际访问记录来自 Jib zaccess 函数开头，覆盖地址、宽度和读写方向。每次仅恢复到访问前的路径约束，证明有效地址方程、实际长度内的对象范围与原生对齐。局部规则按相关寄存器/私有 spill 槽展开发布的 RV32 指令，以 Sail 调用实参核对实际读取/写入。直接 r10 源栈 [0x3e00,0x4000) 映射到原生 [0x3db0,0x3fb0)，保存区始于 0x3fbc。包和 ctx 共址，只有内部栈写可拆分；可观察写保留宽度、顺序及各字节，退出检查动作及 ABI 寄存器。按访问前提将局部规则接回所有可达源 PC。下表中的可达 PC 含切点抽象允许的状态，逐项检查源边为发布指令的合法后继。

| 程序 | 局部规则 | 建模 PC / 边 | 切点 | ctx / 包 / 栈访问实例 | 源步数界 | 原生步数界 |
|---|---:|---|---:|---|---:|---:|
| bsort-jit | 505 | 462 / 482 | 4 | 2 / 208 / 65 | 353354794479 | 45229413693440 |
| copy-jit | 343 | 308 / 324 | 2 | 2 / 178 / 29 | 17989841130 | 2302699664768 |
| fletcher32-jit | 380 | 379 / 399 | 2 | 2 / 261 / 79 | 16651378977 | 2131376509184 |
| log2-jit | 519 | 519 / 567 | 5 | 2 / 240 / 122 | 20710216468 | 2650907708032 |
| matmul-jit | 559 | 516 / 535 | 4 | 2 / 199 / 83 | 24822362100266 | 3177262348834176 |
| prime-jit | 326 | 326 / 344 | 5 | 2 / 156 / 20 | 255184014524701 | 32663553859161856 |
| strcmp-jit | 448 | 410 / 430 | 2 | 2 / 336 / 114 | 29267054903 | 3746183027712 |

**证书破坏对照。** 从 copy 的第一个切点删除 r10 等于固定栈顶的前提，验证在 PC 0x5f8 遇到 runtime_packet_bounds，结果 undecided。将 copy 的第二个原生边界向后移 4 字节，源终止仍成立，但源 PC 8 的对应局部规则未通过，结果 undecided。将 noop 原生栈顶移至 0x22000 造成布局重叠，源终止及前序局部检查不能解除布局义务，也返回 undecided。

**noop 的旧归档。** 归档没有 sail_accesses。当前重跑在相同的 120 个访存 PC 上给出 162 个实际 Sail 实例，含 ctx 2、包 152、栈 8。旧/新报告的入口与切点段、251 个 PC、264 条边、源归纳公式、栈迁移和原生入口公式一致。112 个原生规则的查询或条件文本有变化；用新版本重新证明。两次报告给出同一源界 1,245,365，同一原生界 159,406,848。当前报告的 438 条查询独立复算均匹配。七个 ranked 历史报告在 source 路径字段使用生成机绝对路径，正式矩阵使用可重建的相对 manifest；核验时以发布字节和模型摘要识别。该路径差异与 noop 归档版本为交付说明项，未发现妨碍本次 39 行判定的开放问题。

## 逐行记录

查询数按归档实际包含的全部 SMT-LIB 对象统计，含不等价证书和不可达 PC 的附加局部规则。短包控制和 copy-weak 没有列入发布行。

| 程序对 | 基线 | 最终 | 归档复算数 | 当前 CLI |
|---|---|---|---:|---|
| bsort-ebpf | undecided | equivalent | 23 | verify |
| bsort-jit | undecided | equivalent | 855 | verify |
| bsort-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |
| case_mark-ebpf | equivalent | equivalent | 6 | verify |
| case_mark-jit | equivalent | equivalent | 6 | verify |
| case_mark-llvm-aot | different | different | 22 | verify、replay、check-certificate |
| case_swap-ebpf | equivalent | equivalent | 6 | verify |
| case_swap-jit | equivalent | equivalent | 6 | verify |
| case_swap-llvm-aot | different | different | 22 | verify、replay、check-certificate |
| copy-ebpf | undecided | equivalent | 11 | verify |
| copy-jit | undecided | equivalent | 597 | verify |
| copy-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |
| firewall-ebpf | undecided | equivalent | 6 | verify |
| firewall-jit | undecided | different | 22 | verify、replay、check-certificate |
| firewall-llvm-aot | undecided | equivalent | 6 | verify |
| fletcher32-ebpf | undecided | equivalent | 21 | verify |
| fletcher32-jit | undecided | equivalent | 774 | verify |
| fletcher32-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |
| just_drop-ebpf | equivalent | equivalent | 6 | verify |
| just_drop-jit | equivalent | equivalent | 6 | verify |
| just_drop-llvm-aot | equivalent | equivalent | 6 | verify |
| just_tx-ebpf | equivalent | equivalent | 6 | verify |
| just_tx-jit | different | different | 22 | verify、replay、check-certificate |
| just_tx-llvm-aot | different | different | 22 | verify、replay、check-certificate |
| log2-ebpf | undecided | equivalent | 211 | verify |
| log2-jit | undecided | equivalent | 1055 | verify |
| log2-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |
| matmul-ebpf | undecided | equivalent | 19 | verify |
| matmul-jit | undecided | equivalent | 915 | verify |
| matmul-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |
| noop-ebpf | undecided | equivalent | 5 | verify |
| noop-jit | undecided | equivalent | 438 | verify |
| noop-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |
| prime-ebpf | undecided | equivalent | 27 | verify |
| prime-jit | undecided | equivalent | 548 | verify |
| prime-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |
| strcmp-ebpf | undecided | equivalent | 15 | verify |
| strcmp-jit | undecided | equivalent | 962 | verify |
| strcmp-llvm-aot | undecided | different | 23 | verify、replay、check-certificate |

## 实际命令与证据

运行位置为该审查 worktree 的根，输出根为 /tmp/sailspan-astra-75927b6。随附的 evidence.tar.gz 保留本次脚本、原始日志、重建模型、解包后的输入与当前 noop 证书；原始归档报告使用固定 Git 提交内的路径。audit.py 的首次尝试在旧模型身份检查处退出，originals.py 单独按原见证重生证明，最终覆盖按行合并。controls.py 还保留了旧身份拒绝日志，事件破坏结果见 originals.log。

```sh
T=/tmp/sailspan-astra-75927b6
git rev-parse HEAD
git status --porcelain
git cat-file -p b7d0b54:taskbook.md
bash "$T/model/rebuild-xdp.sh"
bash "$T/model/rebuild-checker.sh"
LIBRARY_PATH=/opt/homebrew/opt/z3/lib cargo test --locked --offline
export PYTHONDONTWRITEBYTECODE=1
python3.11 "$T/audit.py"
python3.11 "$T/archive.py"
python3.11 "$T/live.py"
python3.11 "$T/originals.py"
python3.11 "$T/diffs.py"
python3.11 "$T/controls.py"
python3.11 "$T/smt.py"
python3.11 scripts/release_checks/check_raw.py "$T/matrix" /Volumes/SSD/bs/libbpf-mcu
target/debug/sailspan verify "$T/matrix/noop-jit.pair.json" | gzip -c > "$T/noop-current.json.gz"
target/debug/sailspan tests/fixtures/firewall_bpf.o model/ebpf.ir "$T/legacy.json"
z3 .audit/taskbook/mcp/sailspan/pr4/full-domain/hash-slots.smt2
```
