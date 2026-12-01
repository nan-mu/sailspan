# case_mark 定长符号输入对照

对象为 sailspan `c97b0667d031c92ebff7a0160bdb87fd3527a9cc` 的 [case_mark 与 LLVM AOT 的归档](https://github.com/nan-mu/sailspan/blob/c97b0667d031c92ebff7a0160bdb87fd3527a9cc/.audit/taskbook/mcp/sailspan/pr4/complete-v0.1.3/reports/case_mark-llvm-aot.json.gz)。审核者取出 `result.queries` 中目的为 `cross-program difference` 的原始 SMT-LIB，在最后的 `(check-sat)` 前插入表中约束，分别用本地 libz3 的新 context 求解。包长使用 64 位无符号位向量，两个字节使用 8 位位向量，其余输入沿用查询中的符号和约束。

| packet_length | packet_12 | packet_0 | 实际结果 |
| ---: | ---: | ---: | --- |
| 82 | 0x08 | 0x00 | sat |
| 82 | 0x08 | 0xff | sat |
| 82 | 0x00 | 自由 | unsat |
| 81 | 0x08 | 自由 | unsat |

这次复核表明在归档公式中，固定长度仍可容纳不同内容的见证，改变协议字节或长度即可排除该子域中的差异。此次直接复算归档 SMT，未重新运行 Rust CLI 或独立验证从发布字节导出公式的过程。复用它作为旧版对照；四行完整不等价证明和最终模型上的证据属于本轮验收。
