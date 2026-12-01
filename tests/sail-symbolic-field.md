# 已运行的 Sail 抽象转移与 XDP 对象实验

这两次实验回答了“写进 Sail 的状态能否直接进入 Isla 推理”。两份原型均从 eBPF 模型派生。它们可作为 PR4 建模的起点。二者尚未用作跨架构的整程序比较。

**Checker 实验。** 对象是实际编译出的 eBPF 指令字节 `71 11 00 00 00 00 00 00`。入口 R1 的类型是包指针，来源 id 和固定偏移是 0，把已知可读范围 R 设为无符号 8 位符号量。入口与转移分别见 [symbolic_read.sail](../references/prototype/symbolic_read.sail) 和 [mini-checker.sail](../references/prototype/mini-checker.sail)。运行时未提供包字节。

用 isla-sail 生成的 Jib SHA-256 为 `600438293dadbec2b61bbeed690bc7337c5b0b42836f71c8eb0ba0c8045dc621`。Rust 驱动调用 isla-lib，得到两条路径。实际输出为：

~~~text
allowed: SAT covered=255 min=1 max=255
rejected: SAT covered=1 min=0 max=0
coverage=256/256 overlap=0 architectural_memory_events=0
~~~

允许路径返回 CNext，目标寄存器成为取值 0…255 的标量，tnum 的 mask 为 0xff。拒绝路径返回 CHalt(CheckPacketBounds)。将两条实际路径谓词分别与 R≥1 和 R=0 取异或，Z3 4.13.0 两次返回 unsat。Linux 6.1.176-1 在该程序字节读取后的下一条指令入口采到 R1 的 mask=0xff、32/64 位的四组范围均为 0…255，另有 live=4、precise=0。此原型只表示一组标量范围以及 tnum，未表示这些活性与精度字段。

**XDP 对象实验。** [xdp.sail](../references/prototype/xdp.sail) 定义 ctx 两个字段、空包或单字节包及返回动作。将它接到 eBPF 访存和退出规则，Jib SHA-256 为 `0465c7923d7ceb0320a0456667ff92f44ad8a5464757e9791a525886c7f2f7a1`。对有边界检查的程序输入单字节 0x01，Isla 记录到 XdpCtxDataEnd、XdpCtxData、XdpReadPacketByte(0,1)、XdpReturnPass。在空包上，无边界检查的程序产生 XdpBoundsError。有检查与无检查的两份程序各自得到三条符号路径，实际路径与由包是否存在、字节是否为零写出的对应条件逐条取异或，六次均为 unsat。

原型额外记录了诊断性包读。PR4 的比较口径见任务书的观察契约。两个原型中的四寄存器、固定地址、空包或单字节等限制只属于这组历史输入。完整实验的源码、驱动、原始日志、SMT 查询和复跑命令保存在演示页的「本步证据 → 下载完整实验包」，对应目录为 `checker-symbolic/`、`checker-model/` 和 `xdp-domain/`。[实验页](https://chatgpt.com/library?file_id=libfile_2c4b754bc6b48191a6b78415eb7be5f0&account_id=personal)
