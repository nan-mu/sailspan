# EXB2 原合同 ELF 与解释器验收

从干净的 83eb75352510dd588525228064b78eb5db055367 构建。八份真实发布 manifest 的 CLI 结果均为 equivalent，开放义务为空。七行使用 ranked 证书，noop 使用原单循环证书。八个合同均允许 0 至 8258 字节，未固定报文字节或上下文输入。Cargo 离线锁定构建，Z3 5.1.0，Python 3.14.7。模型、二进制和完整原始证明的摘要在 SHA256SUMS。

## 证据和覆盖

下表每行的 PC 和形式化边数取单侧，两侧结果一致。induction 列合计两侧。每行另有一条合同查询 sat。每条查询使用单独的 z3 进程复算，完整输出与查询摘要保存在 run/*.z3.tsv，原始 SMT-LIB 在 run/<name>.json.gz。

| 发布程序 | 链接指令 | 建模 PC | 形式化边 | 解释器实测边¹ | 切点 | induction unsat | 步数上界 |
|---|---:|---:|---:|---:|---:|---:|---:|
| bsort | 505 | 462 | 482 | 415 | 4 | 22 | 353354794479 |
| copy | 343 | 308 | 324 | 263 | 2 | 10 | 17989841130 |
| fletcher32 | 380 | 379 | 399 | 315 | 2 | 20 | 16651378977 |
| log2 | 519 | 519 | 567 | 434 | 5 | 210 | 20710216468 |
| matmul | 559 | 516 | 535 | 447 | 4 | 18 | 24822362100266 |
| noop | 251 | 251 | 264 | 208 | 1 | 4 | 1245365 |
| prime | 326 | 326 | 344 | 279 | 5 | 26 | 255184014524701 |
| strcmp | 448 | 410 | 430 | 340 | 2 | 14 | 29267054903 |

¹ 主机原生运行固定版本 ce6693a5aa8c8dea259e28e5aa4521a162f7f671 的 libbpf-mcu 标量解释器，在取指处记录 PC。每行去重。对每行比较两个完整形式化边集与独立解码的发布指令（跳转、顺序、退出）；3,345 条建模边的两端与字节编码均相容。30 次具体执行覆盖全部 25 个切点和 2,701 条不同边，全部包含在两侧证明中。输入含各行的 8257 字节短包、错误头、成功两轮，以及 log2 的宽字高位零/非零、prime 的 n=97、bsort 的升序/降序和 strcmp 的相等/首字节不同。成功路径检查 action=2、status=0、completed=2。原始逐步 PC 和写观测在 *.traces.json.gz。切点从任意满足不变式的状态开始，形式化边集可能包含入口实际到不了的边。

release_matrix.prepare 实际检查压缩包大小及固定 SHA-256、index.toml 列出成员的摘要与大小、布局和对象重构。各行 ELF 的 xdp 段重建出相同的发布解释器字节。prepare.log 逐行记录归档和解释器 SHA-256、linked byte PC 和切点处的八字节指令。run/*.inventory.json、run/*-ebpf.pair.json 和 run/artifacts 保留原输入。coverage.py 还比对报告中的模型、程序和布局摘要。

## 证明审阅与反控

- ranked 入口使用自由的 (Array (_ BitVec 128) (_ BitVec 8))，切点使用新的同类型自由数组。每个合法有限字节向量都能扩展为这种全数组；切点允许此前写入产生的任意内容。相同数组同址重复读取保持一致，store 只覆盖指定索引。正常入口仍约束长度并初始化寄存器、栈与上下文。noop 的老路径使用显式字节向量。
- Sail 保留逻辑长度、分配范围和逐字节物理上界。额外的 packet_index 对具体 128 位索引直接检查 [0,8258)，对符号索引在现有路径求解 unsigned index >= 8258；只有 unsat 允许 select/store。锁定的 Isla 通过 Z3_solver_check_assumptions 临时传入这个条件，不留下新的路径约束。负值和具有非零高 64 位的过大索引同样被拒绝。28 个库测试通过，包括相等重复读取、最后一次写覆盖、异址内容保持和索引边界。
- 源码中的乘法、加减和比较按无符号 BV64 解释，词典序要求首个不同分量严格递减，之前分量相等。所有目的切点都检查不变式和分量上界。按每行证书重新计算 rank 空间大小与步数上界，和报告一致。独立 products.py 将实际证书的逐项乘法提升为 128 位，检查整个切点不变式可满足，并询问任一乘积是否超过 2^32−1。bsort、matmul 共八个有乘法的切点，结果均为 sat / unsat。不同宽度的栈别名在这个辅助检查中允许独立取值，属保守放宽。
- 三项发布输入 CLI 反控均在两侧返回 undecided。matmul 在 0x610 将输入跨度系数 8 改为 2^63+8，入口 0x5e8 的否定义务为 Sat。copy 将所有 rank 分量清零，0x670 返回 0x5e0 时无法严格递减。bsort 删除 0x6a8 切点，执行报告到达未截断的循环。具体错误和两侧原始报告在 control.log、run/stride-wrap.json.gz、run/lex-flat.json.gz、run/cut-hole.json.gz。
- 低优先级文档问题：.audit/taskbook/mcp/sailspan/pr4/ranked/README.md 第 28 行把 ranked 入口描述为普通向量。当前 src/whole_model/ranked.rs 调用 with_initial 时开启 array_packet，src/whole_model.rs 第 461 行执行对应自由数组初始化。该目录的 copy、bsort、matmul、prime、log2 历史正例报告的第一条入口查询也仍是旧的逐字节声明。此目录 run/ 的新报告保留了本次提交实际导出的证据。
- 单独重放的是报告导出的合同和归纳查询，内部的索引守卫和路径可行性检查在完整 CLI 重跑中执行。动态轨迹是选定输入的交叉检查。等价结论以固定 Sail 模型、相同链接步骤和共同初态为前提。JIT 局部规则的组合及 JIT 全域终止性不属于这八行结论。

## 复现

在该提交的仓库根目录运行，需已安装 7z、LLVM 工具、Z3、Rust、Python 3.11+。将下列脚本复制到新的输出目录以保留原始结果。traces.py 使用 /Volumes/SSD/bs/libbpf-mcu 下的本地上游对象库。

```sh
cargo build --locked --offline
cargo test --locked --offline --lib
review=.work/exb2-review-83eb753
out=$(mktemp -d)
cp "$review/"*.py "$out/"
archive=/Volumes/SSD/.t3/worktrees/sailspan/agent-pr4-xdp-equivalen-670f7377e73d6f02/.work/all-v013
/opt/homebrew/bin/python3 "$out/run.py" prepare "$archive"
/opt/homebrew/bin/python3 "$out/run.py" verify
/opt/homebrew/bin/python3 "$out/control.py"
/opt/homebrew/bin/python3 "$out/products.py"
/opt/homebrew/bin/python3 "$out/traces.py"
/opt/homebrew/bin/python3 "$out/coverage.py"
```
