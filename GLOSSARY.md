# Sailspan

## Language

**eBPF Object**: 编译器生成的原始 eBPF ELF 对象（.o），包含程序机器码、符号和重定位。 _Avoid_: 运行时镜像、XPOST 容器。

**Instruction Slot**: eBPF 编码中 8 字节的位置单位。LDDW 占两槽，但属于一条指令。

**Instruction Table**: 按对象内稳定编号索引的反汇编指令序列，包含原始对象位置及必要的符号/重定位信息。

**Instruction ID**: 指令表中唯一标识一条逻辑指令的编号；不同于 Instruction Slot。

**Node**: 连续且内部不含程序级控制流边界的普通指令序列。

**Boundary**: 从 Node 中分离的程序级控制流指令或指令序列，例如条件跳转、Helper 调用、退出。

**Candidate Target**: 静态编码或符号/重定位指向的潜在目的位置，不表示可达性。

**Node Generation**: 从对象的指令与静态控制流结构划分 Node 和 Boundary 的过程。

**Node Evaluation**: 独立推演 Node 内部普通指令的局部语义。

**Node Summary**: Node Evaluation 的结果，包括符号输入、输出、局部约束、内存效果及执行证据。

**Boundary Evaluation**：在一个 Boundary 自己的局部入口状态上，推导每种控制结果成立的条件及其目标、运行时请求或终止信息。
