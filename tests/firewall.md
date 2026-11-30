# 固定 firewall 对象与独立预期

开发基线 `52d465126f7e0790882a62ef46330f8c1c32e594` 的 `tests/fixtures/firewall_bpf.o` 对应 libbpf-mcu `v0.1.2-rc.1` 的 `firewall.7z` 成员 `objects/firewall_bpf.o`。本次起草直接核对了对象字节、SHA-256、ELF 头、段、重定位和 `xdp` 段十六进制，命令为 `readelf -h -SW -rW -x xdp firewall_bpf.o`。对象为 8,096 字节的小端 ELF64/EM_BPF，SHA-256 为 `d37ae51e9cf13b9d2ae7f893877dc3b7ada17e03d824a241cc90dba892dedce4`。以下位置均为段内 **8 字节槽位**，供核查任意稳定编号方案。[原对象](https://github.com/nan-mu/sailspan/blob/52d465126f7e0790882a62ef46330f8c1c32e594/tests/fixtures/firewall_bpf.o) · [发行包](https://github.com/nan-mu/libbpf-mcu/releases/download/v0.1.2-rc.1/firewall.7z)

`xdp` 段位于文件偏移 `0x40`，大小 `0xb8`，共 23 槽、22 条逻辑指令。`.relxdp` 的 `R_BPF_64_64 blacklist` 位于段偏移 `0x60`，即槽 12 的双槽 `LDDW`。第二槽是槽 13，原始立即数为零。CO-RE 记录对应槽 1、2、6、10，可核对该对象已记录的 LLVM 反汇编和重定位预期。[按槽位记录的 LLVM 对照](https://github.com/nan-mu/sailspan/blob/52d465126f7e0790882a62ef46330f8c1c32e594/tests/firewall.rs)

依据实际字节和 ISA 静态解读，普通节点依次覆盖槽 `0–4`、`6`、`8`、`10–13`、`15–16`、`18–21`。其中 `10–13` 只有三条逻辑指令。下表中的寄存器取各边界入口的值，`u64` 表示无符号比较，`w4` 是 `r4` 的低 32 位。[BPF ISA](https://www.rfc-editor.org/rfc/rfc9669.html)

| 边界槽位 | 条件或结果 | 目标 / 续行槽位 |
| --- | --- | --- |
| 5 | `u64(r2) > u64(r3)` | 真 22，假 6 |
| 7 | `w4 != 8` | 真 22，假 8 |
| 9 | `u64(r1) > u64(r3)` | 真 22，假 10 |
| 14 | 静态 helper 1 的调用请求 | 请求发生后，正常恢复的程序位置为 15 |
| 17 | `r1 == 0`，64 位 | 真 22，假 18 |
| 22 | 顶层 `Program_Exit`，结果取此时的 `r0` | 终止 |

**两个局部结果怎样接上。** 槽 15 将 `r0` 复制给 `r1`，槽 16 把 `w0` 写为 2。设该节点入口 `r0 = a`，则边界入口 `r1 = a` 且 `r0 = 2`。槽 17 的局部谓词代入后应得到 `a == 0` 通往槽 22，`a != 0` 通往槽 18。取 `a = 0` 和 `a = 1` 分别给出两条路径的见证。该推断只用这三条机器指令，避免对 helper 的实际结果作假设。这里记录的是输入和独立期望，新 Rust 程序的各项输出由 PR3 实测。
