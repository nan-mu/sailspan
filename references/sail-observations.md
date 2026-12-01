# 在 Sail 中定义检查状态和 XDP 可观察行为

2026-12-01 已采纳。维护者与云博士讨论后确定此路线，并在 sailspan PR4 委托中确认。

对 eBPF，在 Sail 中显式表示验证目标涉及的 checker 抽象数据结构和状态转移。对 XDP，在 Sail 中定义对象、操作及其可观察结果。两类状态分别表达加载时的检查知识和执行时的程序行为。

用 isla-sail 将改动后的模型编译为 Jib IR。Rust 前端通过 isla-lib 对模型中的结构和操作直接求值，取得行为发生的条件、参数与状态更新。验证器消费这些结果，判定给定两份机器程序在共同输入上的可观察行为是否一致。通用指令 trace 可用于核对推理过程。

沿用 [ADR 0001](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/4daa177d0471e301926f814a6e32964a254d4a14/docs/adr/0001-isla-lib-analysis.md) 的节点和边界分工。D008 中按事件更新状态的顺序仍适用。对于 XDP 行为，事件的领域含义由 Sail 给出，因此 Rust 无需从裸地址读写或反汇编模式重建该含义。
