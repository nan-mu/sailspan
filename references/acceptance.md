# 验收数据与独立语义预期

在相同正式机器输入/输出接口执行以下实验。依据 [eBPF ISA](https://docs.kernel.org/bpf/standardization/instruction-set.html) 与实际字节检查，不从被测产物倒推期望。M 表示入口内存，r_i 为入口寄存器，撇号为出口；load 按 little-endian，ALU32 零扩展，算术按位宽取模。核对路径非空及所声明输入域的覆盖、未修改状态保持和局部 PC 增量。

## A · 寄存器继承

真实机器码对应 `r2 = r1; r2 += 14; r3 = r2`，入口 r1/r2/r3 独立符号化。正常路径 r2' = r3' = (r1+14) mod 2^64，PC 增 3 槽；检查溢出和未修改状态。实际 Node ITL/AST 中第二、三条必须继承前序结果，而不是再读独立入口符号。允许等价约束，不固定临时符号名。

## B · 内存继承

真实机器码对应 `*(u32 *)(r1 + 0) = w2; w3 = *(u32 *)(r1 + 0)`。正常写入路径 r3' 等于写入的低 32 位并零扩展；失败路径按核实的 Sail 内存契约保留相应内存状态并停止。验证同址重复读取、可能别名及重叠宽度/小端字节，其他地址保持。不能仅证明特定常量地址或只有两个内存事件。

## C · 固定 firewall 对象

使用 [libbpf-mcu v0.1.2-rc.1 firewall.7z](https://github.com/nan-mu/libbpf-mcu/releases/download/v0.1.2-rc.1/firewall.7z) 的 objects/firewall_bpf.o，按 [release.rs](https://github.com/nan-mu/sailspan/blob/ae0df8439dd30d38105beaa7164795e433dda412/src/release.rs) 校验归档及成员。对象 SHA-256 `d37ae51e9cf13b9d2ae7f893877dc3b7ada17e03d824a241cc90dba892dedce4`。不得重新编译替代对象。

固定结构参照：[Instruction Table](https://github.com/nan-mu/sailspan/blob/dd7b2fa189b3daf258655d9bc47dcc6adf8d5f0d/.audit/taskbook/mcp/sailspan/firewall/disassembly.json)、[Node Artifact](https://github.com/nan-mu/sailspan/blob/dd7b2fa189b3daf258655d9bc47dcc6adf8d5f0d/.audit/taskbook/mcp/sailspan/firewall/nodes.json)。22 条逻辑指令、23 槽、6 Node、6 Boundary；16 普通指令全量推演。CO-RE 保留四处源重定位身份与未解析前提，局部计算采用对象原始编码，不模拟运行时加载。

| Node | Instruction IDs | 预期局部效果 |
| --- | --- | --- |
| n0 | 0–4 | r0'=2；r3'=ZExt(load32(M,r1+4))；r1'=ZExt(load32(M,r1))；r2'=r1'+14；两次读取共享入口内存。 |
| n1 | 6 | r4'=ZExt(load16(M,r1+12))。 |
| n2 | 8 | r1'=r1+34。 |
| n3 | 10–12 | r2'=r2+12；ID 12 完整 16 字节 LDDW，区分原始零占位与符号化未解析 blacklist 有效 operand，保留对应真实 Trace 与重定位身份，不虚构 Map 地址/fd；PC 增 4 槽。 |
| n4 | 14–15 | r1'=r0，r0'=2；r1 读取入口 r0。 |
| n5 | 17–20 | v=(load32(M,r1)+1) mod 2^32；r2'=ZExt(v)；成功将 v 写回同址、其他字节保持、r0'=1；失败按核实契约保留未更新内存、在 ID 19 停止，不执行 ID 20。 |

各 Node 独立符号入口，不执行 Boundary。输出全部机器可读局部语义、原始 Trace 与必要来源。可引用 [已提交的运行审计](https://github.com/nan-mu/sailspan/blob/035c5c5bd4118a77827d38faf2909249c0bd73df/.audit/taskbook/mcp/sailspan/d37a5fa1ad3c95c5c5cf6bc8729df71dfe4f9c68.md) 的原始输入和结构证据；旧逐指令 SMT 关系只能作为对照，不是本次连续推演实测。仅可解析、SAT 或数量正确不能替代上述独立语义检查。
