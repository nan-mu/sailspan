# Stage 1 观测树核对：从 C 源码到三种机器码

**39 个镜像共有 679 个产生观测的指令位置，包含 688 个观测站点。** 按镜像和字节 PC 分组，673 个位置各有一个站点，3 个位置各有两个，3 个位置各有三个。后两组都是 helper 调用。在给定包长下，预期清单与推理索引的站点键完全一致。

| 模式 | 有观测的指令 PC | 观测站点 |
| --- | ---: | ---: |
| eBPF | 198 | 201 |
| RV32 JIT | 283 | 286 |
| RV32 LLVM AOT | 198 | 201 |

**两种查看方式**　`infer` 和 `Forest::instruction_trees()` 按 PC 提供一棵指令树。下表沿用实验时的站点口径，`Forest::input_trees()` 用 `ObservationKey { pc, ordinal, kind }` 为每个站点建立一个索引。两个视图都引用同一个执行森林。叶由站点和控制历史共同确定。同一叶下的不同条件和载荷取值是不同的 case。多种角色可以在同一次调用中依次出现，不能把不同角色的叶解释成互斥分支。

**覆盖范围**　8 个 EXB2 程序的输入长度固定为 0，只覆盖短包退出路径。其余程序也按表中包长核对。这里没有验证任意包长、观测值、执行顺序或跨程序等价性。

## 每个程序的站点数（预期 / 实测）

本清单对应 [libbpf-mcu 固定版本 917cceb](https://github.com/nan-mu/libbpf-mcu/tree/917cceb77ec0016820a0b0092916873111004022/experiments)。每格左侧根据 C 和机器码推得，右侧来自推理。包长单位为字节。该版本的 `just_tx` 使用 `rxcnt` 计数器，后续提交 `2363761` 移除了该表。复查时请使用与清单哈希一致的产物，详见[版本与输入说明](../stage2/provenance.md)。

| C 入口的相关行 | 包长 | eBPF | JIT | LLVM AOT |
| --- | --- | --- | --- | --- |
| [just_drop](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/just_drop/just_drop.c#L6-L9) | 1 | 1 / 1 | 1 / 1 | 1 / 1 |
| [firewall](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/firewall/firewall.c#L20-L48) | 82 | 9 / 9 | 22 / 22 | 9 / 9 |
| [just_tx](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/just_tx/just_tx.c#L51-L63) | 82 | 51 / 51 | 63 / 63 | 51 / 51 |
| [case_mark](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/case/case_mark.c#L43-L65) | 82 | 58 / 58 | 64 / 64 | 58 / 58 |
| [case_swap](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/case/case_swap.c#L43-L65) | 82 | 58 / 58 | 64 / 64 | 58 / 58 |
| [bsort](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/bsort.c#L216-L219) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |
| [copy](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/copy.c#L191-L194) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |
| [fletcher32](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/fletcher32.c#L204-L207) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |
| [log2](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/log2.c#L210-L213) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |
| [matmul](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/matmul.c#L272-L279) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |
| [noop](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/noop.c#L179-L182) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |
| [prime](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/prime.c#L190-L193) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |
| [strcmp](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/strcmp.c#L203-L206) | 0 | 3 / 3 | 9 / 9 | 3 / 3 |

## 先从 C 列出观测

统计给定包长下各条可达路径的站点并集。一次执行可以因短路而只访问其中一部分。源码中的同一表达式经内联、宏展开、消除或拆分后，对应的机器指令数会变化。多条返回路径共享一条退出指令时只计一个 `finish`。

| 程序 | C 中的读写、调用和退出 | 生成机器码时的变化 |
| --- | --- | --- |
| just_drop | 第 8 行忽略 ctx，第 9 行返回 DROP | 仅退出，保存和恢复寄存器不产生外部观测 |
| firewall | 第 23–24 行读 data_end、data，第 33 行读以太类型，第 43 行调用 helper，以源 IPv4 地址为键查询黑名单，命中后第 45 行读写计数器，最后 PASS 或 DROP | 读键发生在调用指令上，与 helper 调用、成员查询共用 PC。计数器访问只在命中路径可达 |
| just_tx | 第 53–54 行读上下文，17–31 行检查报文，57–58 行用栈上的键 17 查 256 项数组，61 行读写计数器，62 行交换 MAC，返回 PASS 或 TX | 数组键在界内。栈上键没有独立包读树。协议检查读 20 字节，MAC 交换再读 12、写 12 |
| case_mark、case_swap | 第 46–47 行读上下文，49–51 行检查协议、长度和标记，54–63 行写标记与校验和，64 行交换 MAC，返回 PASS 或 TX | 展开后各有 38 个包字节读和 22 个写。两次 UDP 长度检查复用偏移 38–39 的读，偏移 74–76 已由检查确定为零，三次写零被消除，最终各有 36 读、19 写。两个程序在第 57 行分别写入 1 和 2 |
| 8 个 EXB2 程序 | 入口读取 data、data_end，空包使二者相等，8258 字节的长度条件失败，返回 0 | 没有请求头读取、算法主体、结果写回或 helper 访问。下表逐个列出提前返回位置 |

三个使用 JTX1 检查的程序（just_tx、case_mark、case_swap）都读取包偏移 12–14、23、20–21、16–17、38–39、36–37 和 42–49。MAC 交换使用偏移 0–11。后两个程序还读取 74–77，写入 77–81 和 40–41。偏移均从 0 起。

## 每个程序的观测站点

每格按 eBPF / JIT / LLVM AOT 排列。单个数字表示三种模式相同。每组数字按单个程序计算。

| 程序 | 上下文读 | 包读 | 包写 | helper 调用 | 查表 | map 读 | map 写 | 退出 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| just_drop | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| firewall | 2 / 8 / 2 | 2 / 3 / 2 | 0 | 1 | 1 | 1 / 4 / 1 | 1 / 4 / 1 | 1 |
| just_tx | 2 / 8 / 2 | 32 | 12 | 1 | 1 | 1 / 4 / 1 | 1 / 4 / 1 | 1 |
| case_mark、case_swap | 2 / 8 / 2 | 36 | 19 | 0 | 0 | 0 | 0 | 1 |
| EXB2 空包 | 2 / 8 / 2 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

## 按种类核对

| 站点种类 | eBPF | JIT | LLVM AOT | 合计 |
| --- | --- | --- | --- | --- |
| context_read | 24 | 96 | 24 | 144 |
| packet_read | 106 | 107 | 106 | 319 |
| packet_write | 50 | 50 | 50 | 150 |
| helper_call | 2 | 2 | 2 | 6 |
| map_lookup | 2 | 2 | 2 | 6 |
| map_read | 2 | 8 | 2 | 12 |
| map_write | 2 | 8 | 2 | 12 |
| finish | 13 | 13 | 13 | 39 |
| all | 201 | 286 | 201 | 688 |

JIT 比 eBPF 或 LLVM AOT 各多 **85** 个站点，分为三部分。

- 12 个读取上下文的程序各有两次 32 位读。JIT 把每次读拆成四条 `lbu`，共增加 12 × 2 × 3 = **72** 个站点。
- firewall 的 16 位以太类型读拆成两次字节读，增加 **1** 个站点。helper 仍一次读完 4 字节键。
- firewall 和 just_tx 各有一次 32 位 map 读和一次 32 位 map 写。JIT 每次使用四条字节指令，共增加 2 × 2 × 3 = **12** 个站点。

## 指令位置

[逐站点清单](sites.csv) 的每一行给出 C 行号、事件、十进制及十六进制字节 PC、序号、对象内偏移、宽度、原始指令字节和反汇编。对象内偏移与宽度来自源码和指令分析，空白表示不适用。PC 相对镜像起点。eBPF 的十进制 slot 号乘 8 得到字节 PC。RV32 JIT 和 LLVM AOT 按真实指令边界读取，包括压缩指令。清单在每个镜像内按 PC 排列。一次访问的多条路径和同一棵树的多个叶只计一次。

### 同一 PC 的多个事件

下表取 firewall。用 `PC/ordinal` 区分同一机器指令产生的不同事件。PC 为十六进制，省略序号时默认为 0。

| C 行 | 事件 | eBPF | JIT | LLVM AOT |
| --- | --- | --- | --- | --- |
| 23 | context_read · data_end | 08 | 54, 5c, 68, 74 | 02 |
| 24 | context_read · data | 10 | 90, 98, a4, b0 | 00 |
| 33 | packet_read · 以太类型 | 30 | 100, 108 | 16 |
| 43 | helper_call | 70/0 | 1b0/0 | 3e/0 |
| 43 | packet_read · 偏移 26 的键 | 70/1 | 1b0/1 | 3e/1 |
| 43 | map_lookup | 70/2 | 1b0/2 | 3e/2 |
| 45 | map_read | 90 | 1f4, 1fc, 208, 214 | 48 |
| 45 | map_write | a0 | 238, 244, 250, 25c | 4c |
| 35、46、48 | finish | b0 | 298 | 56 |

以 eBPF 的 `0x70` 为例，`firewall` 在 IPv4 路径上执行一次查表调用。按 PC 查询得到一棵树、三个叶和四个 case。发起调用和读取键各占一个叶、一个 case。成员查询占一个叶，命中和未命中各一个 case。相应的三段历史依次截止于调用、读键、查表结果。三种模式均如此。另一个 PC 上的 `finish` 有三个叶和三个 case。

`just_tx` 的调用位于 eBPF `0x200`、JIT `0x550`、LLVM AOT `0x11a`。三种模式均为一棵指令树、两个叶和两个 case。序号 1 固定给读键动作。栈上的私有键不产生公开读事件，序号 2 仍表示成员查询。将指针写入返回寄存器不产生 `map_read` 或 `map_write`。以 eBPF 为例，实际读取值的指令位于 `0x220`，写回位于 `0x230`。这些操作才是 map 值访存。

叶数也能因编译而改变。按「叶 / case」统计，`just_tx` 的退出在 eBPF、JIT 中均为 19 / 19，AOT 为 17 / 20。`case_mark` 和 `case_swap` 的退出分别在前两种模式下为 24 / 24，AOT 为 22 / 25。

实现见 [按指令和站点索引](../../src/whole_model/inference.rs)、[叶的分组规则](../../src/whole_model/observation.rs)和 [helper 的事件记录](../../src/whole_model/xdp/helper.rs)。

### 三种模式的退出位置

| 程序 | 给定包长下可达的 C 返回行 | eBPF exit | JIT ret | LLVM AOT ret |
| --- | --- | --- | --- | --- |
| just_drop | 9 | 0x8 | 0x78 | 0x10 |
| firewall | 35/46/48 | 0xb0 | 0x298 | 0x56 |
| just_tx | 56/63 | 0x300 | 0x848 | 0x190 |
| case_mark | 50/52/65 | 0x348 | 0x68c | 0xec |
| case_swap | 50/52/65 | 0x348 | 0x68c | 0xec |
| bsort | 219 | 0x1e0 | 0x2814 | 0x17a |
| copy | 194 | 0x1e0 | 0x1774 | 0x16e |
| fletcher32 | 207 | 0x1e0 | 0x1ae8 | 0x17a |
| log2 | 213 | 0x1e0 | 0x2450 | 0x17a |
| matmul | 279 | 0x1e0 | 0x2e1c | 0x178 |
| noop | 182 | 0x1d8 | 0x105c | 0x126 |
| prime | 193 | 0x1d8 | 0x14b0 | 0x16c |
| strcmp | 206 | 0x1e0 | 0x2480 | 0x16e |

例如 matmul 的 AOT 短包分支从 `0x1e` 跳到 `0x176`，清零返回值，再执行 `0x178` 的 `ret`。镜像中另有 `0x604` 的 `ret`，空包不能到达。只搜索反汇编里的返回指令会多算一棵树。

## 数据来源与复查

1. [输入清单](inputs.csv) 锁定 13 份 C 源、39 个镜像及各自布局的 SHA-256。归档 C 与上面链接的版本逐字节相同。对每个程序先检查 C，再按布局读取三种 `images/*.bin` 的代码区，用 LLVM 23.1.1 反汇编定位观测，核对站点的原始字节。
2. 预期清单来自人工审阅和针对这些镜像的反汇编规则，采用 Sailspan 自己的观测约定。辅助脚本按程序指定 helper 角色和键来源，按已核实的返回地址选择 EXB2 的 AOT 退出，空包读完 8 字节上下文后跳过主体访存，并按调用后计数器读写覆盖的字节数区分 map 和包访问。脚本还对照预设总数做断言。它没有通用的指针来源分析或控制流可达性证明。
3. 推理版本为 [Route-B 实验提交 aeaeaa8](https://github.com/nan-mu/sailspan/commit/aeaeaa82c2f72ff154c3bfb6467a8255b63ae18b)，后经 #98 合入。每对只统计右侧的目标镜像。11 份来自原比较报告的 `right.trees`，28 份由单侧 `infer` 重新导出站点、叶和 case 数并对照上轮总数。所有镜像的 pending、faults、unclassified 都是 0。RV32 测试驱动使用按镜像和布局哈希限定的 `TrustedOuterExits` 返回授权，JIT 还扫描 `auipc + jalr` 对生成 `internal_jumps`。这些外部输入和原始驱动未随本清单分发。
4. [推理站点索引](trees.csv) 按程序、模式、包长和事件种类分组，`pc_ordinal` 用十进制 `PC:序号` 表示，`leaves_cases` 按同一顺序给出每个站点的 `叶数:case数`。同一 PC 的多种角色各保留一项。
5. 以下脚本检查两份清单的键、计数和叶数格式。提供解压后的基准目录时，还检查输入哈希和站点的指令字节。脚本不运行推理器，不能独立验证 C 行号、对象偏移、宽度或路径可达性，也无法发现两份清单共同遗漏的站点。

```sh
cargo run --bin stage1_observations_check
cargo run --bin stage1_observations_check -- /path/to/artifacts
```
