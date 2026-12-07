# 寄存器化的源码依据与关键反例

本文件只提供本轮实现需要的来源和小例规格。源码事实由作者只读核对；下面反例尚未在 PR7 实现中运行，不是已通过的测试报告。

## 可复用的部分与边界

### Sailspan 基线

固定版本为 `bc24cd389aac2ed38cab319c5e81e8507690396a`：

- [`relation.rs::apply_memory`](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/src/relation.rs#L78-L135) 将后续内存事件应用到当前字节数组，读取按字节拼装，写入按 success 条件提交。可借用其当前后态、顺序和条件更新含义；不必继承 trace 消费及报告接口。
- [`whole_model/vector.rs`](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/src/whole_model/vector.rs#L78-L157) 有 packet 的 Select/Store 表示，并检查既有条件是否蕴含索引范围。可复用精确符号关系思路，不继承 ranked 模式或 Jib primop 安装流程。
- [`whole_model/maps.rs`](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/src/whole_model/maps.rs#L13-L125) 已区分 map 契约与地址绑定，也存在有限槽数和值宽限制。[当前初始化](https://github.com/nan-mu/sailspan/blob/bc24cd389aac2ed38cab319c5e81e8507690396a/src/whole_model.rs#L545-L600) 将 stack 整体设为零。它们是旧环境的选择，不能被 PR7 自动提升成任意对象的普遍契约。

### Classifier 的区间处理

固定版本为 `c2b6256e1dc1d0eec4f657e3cafe2e65431e6866`：

- [`Interface/Update.lean` 的 Live.sides / degenerate](https://github.com/nan-mu/classifier/blob/c2b6256e1dc1d0eec4f657e3cafe2e65431e6866/src/Interface/Update.lean#L15-L36) 在覆盖写后保留未覆盖左右区间及对应值片段。
- [`Expression/Interval.lean::readInterval`](https://github.com/nan-mu/classifier/blob/c2b6256e1dc1d0eec4f657e3cafe2e65431e6866/src/Expression/Interval.lean#L36-L57) 截取、拼装覆盖读区间的片段，不为空洞直接造值。
- [`Expression/Virtual.lean`](https://github.com/nan-mu/classifier/blob/c2b6256e1dc1d0eec4f657e3cafe2e65431e6866/src/Expression/Virtual.lean#L278-L344) 的 `PacketAccess.write` 在非恒定偏移分支返回空更新，`readStored` 的相应分支从入口字节构造读取。这里仅陈述函数局部代码，不推断整个 Classifier 的可达输入或运行结果；这些分支不能照搬为 PR7 的精确符号地址处理。

只复用适用的区间思想和算法材料，不迁移 Lean 工程、证明、FFI 或完整表达式语言。

### 方法依据

[K2 原论文](https://k2.cs.rutgers.edu/wp-content/uploads/sites/85/2021/09/k2.pdf) §4.2 保留地址相等条件与最新写入；§5、附录 C.1 在类型和偏移可确定时简化为命名位置，不能确定时保留符号编码。附录 B.1 区分 key 缓冲区地址与 key 值的别名。PR7 采用这些原则，不移植综合器或验证流程，不把论文当作循环和环境适配已经正确的证明。

[CompCert Memory](https://compcert.org/doc/html/compcert.common.Memory.html) 将对象、偏移、内容和访问权限分别表示，定义 load/store/alloc/free。这里只借鉴状态信息的分离，不移植它的语言规则、证明工程或未定义行为假设；实际访问语义以 PR5 给定关系为准。

按 D017 说明所用方法如何满足任务书的保持条件。可以采用等价表达，不增加一份方法审计表或独立文献综述。

## 四组关键反例的独立期望

下列例子是直接给出的内存关系，不要求真实机器码或 helper 实现。对象内容、布局、有效性及条件写在输入中；实现不能根据例子名称识别答案。

### 1. 对象身份和引用绑定

给出一个 stack 帧 S、一个 packet P、一个 ctx C 和一个 map 的 value 条目 Q，S/P/C/Q 在输入中声明为不同存储对象。使 `C.data` 中的指针值绑定到 P 的起点。

经 S 的偏移 0 写入 11，经 Q 的偏移 0 写入 22，经读取 `C.data` 获得的指针写 P 的偏移 0 为 33。随后分别读 S、Q 和直接 P 引用，应得到 11、22、33。C 的字段位值与对象绑定保持原样；本例不要求向只读 ctx 字段写入。四类的已定位访问均应使用实际寄存器状态，不只打印分类名称。

同组再给出同一 map 容器内已存在条目的两个引用，其 key 表达式不同，但条件明确蕴含 key 值相等，且没有条目失效。两引用必须指向同一条目内容。lookup 的绑定作为输入关系提供：保存 key 值 K 所得的引用，随后即使将原 key 缓冲区写成 K'，旧引用仍指向 K 的条目；既不能按缓冲区地址区分相等 key，也不能将旧引用改指 K'。

### 2. 部分覆盖和部分初始化

在输入明确为小端、对象范围足够且访问合法时，顺序执行：

```text
write32(P+0, 0x11223344)
write8 (P+1, 0xAA)
read32 (P+0)
```

最后值为 `0x1122AA44`；读偏移 0、1、2、3 分别为 `44、AA、22、11`。宽视图与窄视图不能各自保留不同后态。写入发生在当前状态，后续读使用这次更新。

另给出只初始化了低两个字节的 S，且输入访问规则禁止读取未初始化字节：读低 16 位按其内容返回，读 32 位保持相应失败条件。即便剩余字节尚未物化，也不能自动清零使宽读取成功。此规则仅属于该输入契约，不将某种语言的未定义行为规则强加给所有模型。

### 3. 具体与符号访问双向交错

A 为可读写的二字节对象，i 是本次执行固定的符号输入，条件 `i∈{0,1}`。顺序执行：

```text
A[0] = 1
A[1] = 2
A[i] = 9
u = A[0]
A[0] = 7
v = A[i]
```

期望：

\[
u=\operatorname{ite}(i=0,9,1),\qquad
v=\operatorname{ite}(i=0,7,9).
\]

这一组同时检查符号写进入寄存器视图、固定写进入符号读取、同一 i 和存储版本贯穿多步。可把这些操作分在前后两段，让后段直接消费前段转换后的状态，不另建跨块接口。

附一个同址未写先读的小分支：对同一原始字节连续读两次，两次应引用同一输入值，而不是产生独立符号。若已有机制足以覆盖这一点，无须增加独立测试函数。

### 4. 有效条件、失效与地址重用

给出相同的存储内容和地址，但长度 L 为 0 或 1；输入规则要求偏移 0 的一字节访问满足 `L=1`。寄存器化后正常读取和失败仍按该条件区分，不能因为对应寄存器已有数值而跳过有效性条件。权限同样作为给定访问条件保留，无须另做权限类型矩阵。

另给出对象 O 及其引用，先做一次普通值更新，引用应读到更新值，O 的身份不变。然后使用显式给定的环境转移：O 失效，在相同数值地址创建 O'，并规定旧引用失效、新引用可访问。新引用读到 O' 的给定内容，旧引用保持原失败结果。这个例子只检查表示对已给定生命周期的保持，不宣称真实 map 的每次更新或删除都具有同一种失效规则。

这些小例分别阻止身份、区间、混合路径及元信息四类错误。它们不承担两架构等价、所有 map 类型、任意循环或真实环境模型正确性的证明。
