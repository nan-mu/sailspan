# Sailspan

本文件记录 PR5 本轮采用的领域术语，与同一提交的 taskbook.md 和 decisions.md 一起读取。

## Language

**eBPF Object**: 编译器生成的原始 eBPF ELF 对象（.o），包含程序机器码、符号和重定位。 _Avoid_: 运行时镜像、XPOST 容器。

**Instruction Slot**: eBPF 编码中 8 字节的位置单位。LDDW 占两槽，但属于一条指令。

**Instruction Table**: 按对象内稳定编号索引的反汇编指令序列，包含原始对象位置及必要的符号/重定位信息。

**Instruction ID**: 指令表中唯一标识一条逻辑指令的编号；不同于 Instruction Slot。

**Node**: 由原始指令表引用的连续计算块；内部不跨程序控制流或本轮规定的行为边界。块内效果可组合为入口到出口的状态变换。

**Boundary**: 与计算块分离的控制转移或行为操作，例如条件跳转、Helper 调用、退出及 packet 写入。边界保存守卫、参数与后继效果；成为边界不自动使该操作进入最终观察等价关系。

**Candidate Target**: 静态编码或符号/重定位指向的潜在目的位置，不表示可达性。

**Node Generation**: 从对象的指令与静态控制流结构划分 Node 和 Boundary 的过程。

**Node Evaluation**: 对 Node 的形式入口符号进行无求解器查询的局部符号运算，构造可复用的状态变换。

**Node Summary**: 具有明确适用条件、入口符号、共享表达式、虚拟寄存器出口映射和保持规则的块状态变换；其语义对应须有 Rocq 证明。尚未完成位置绑定或证明的模板不等同于已验证摘要。

**Boundary Evaluation**: 在边界自己的形式入口上构造守卫、参数、目标与效果；第一阶段只构造表达式，第二阶段才结合全局现场判断可达性。没有普通 Node 时也能独立构造边界。

**Virtual Register**: 以逻辑对象身份及固定位置或明确参数化的位置族标识的存储单元，涵盖架构寄存器、packet、stack、map、context 等；不同指针表达式不自动代表不同单元。

**Symbolic State**: 第二阶段由分析器维护的控制位置、寄存器表达式、共同输入绑定和路径条件。_Avoid_: Z3 状态。

**Solver Context**: 求解器为具体查询维护的声明、断言及实现上下文；不是程序符号现场的语义定义。

**Node Template**: 第一阶段构造的参数化块表达式，允许保留有来源的待绑定位置及义务；实例化和证明成功后才能作为完整摘要参与接受判定。

**Boundary Preimage**: 通过块出口表达式代入，把边界守卫或事件参数表示成块入口的表达式。

**Loop-Carried Dependency**: 本轮输出成为下轮输入形成的数据依赖；与变量是否出现在继续条件中分别判断。
