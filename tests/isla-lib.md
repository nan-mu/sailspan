# 原始 eBPF Jib IR 与 isla-lib 单步基线

任务书作者在 Linux 实测了以下组合。11 个模型源文件及项目定义逐一核对过 Git blob。模型使用论文 artifact 提交 `767a79b954aeec91464303220a65f92008cbdb8f` 的 `model/`，Sail 0.20.3，配套 `isla-sail` 插件包 0.20.3-r1，Rust 库使用 Isla 提交 `e9b5d945394277656593a0d429466d7fa0a2b4b3`，Z3 4.16.0。从模型目录执行下列命令得到 `ebpf.ir`。[Sail 项目](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/ebpf.sail_project) · [Rust 库](https://github.com/rems-project/isla/tree/e9b5d945394277656593a0d429466d7fa0a2b4b3/isla-lib)

```sh
isla-sail --all-modules --isla-preserve step_program --isla-preserve execute --isla-preserve ext_decode --isla-preserve init_and_run_program --isla-preserve begin_internal_call --isla-preserve finish_tail_call -o ebpf ebpf.sail_project
```

该次生成物 SHA-256 为 `1ae2748fc1059bb98d119b7d2364a7639315a73ca9856786e6ecdaeff7cbece2`。复编时有编译器局部形参编号变化，按函数一致重命名后逐行相同，两个文件的实测结果一致。可以从固定源码重建，验收无需复现单一字节哈希。

Rust 探针直接调用 `IrParser`、`initialize_architecture`、`LocalFrame`、`start_single` 和库中的求解器。从每条可行路径的末态、寄存器和内存事件检查下列结果。通用单步入口为 `step_program`，普通单槽预解码对照调用 `ext_decode` 再调用 `execute`。

| 输入与前提 | 实测观察 |
| --- | --- |
| `w0 += 3`，符号 `r0` | 两种入口的最终 PC 均为 1，结果偏离低 32 位模加后零扩展的反例均为 UNSAT。预解码后的执行阶段只读写 `PC` 和 `r0` |
| `if r0 == 7 goto +2`，入口 PC 为 0 | PC 为 3 的路径与 `r0 != 7` 联合 UNSAT，PC 为 1 的路径与 `r0 == 7` 联合 UNSAT。两条路径自身均 SAT |
| 普通一字节读、写，基址 `0x420000`，偏移 4 | 读事件地址为 `0x420004`，宽 1。写请求的值为 `0x2a`，通用后端同时允许成功和失败。单步事件没有验证跨指令的读回关系 |
| `call 1` | PC 为 1，结果为 `Call_Request(CallByStaticID, 1)` |
| 顶层 `exit`，`r0 = 42` | 模型默认内部调用栈读为 `Val::Poison`，检查空栈时得到 `op_tail Poison`。只将 `runtime_control.internal_call_stack` 设为 `Val::List(vec![])`，相同 IR 返回 `Program_Exit(())`，最终 `r0 = 42` |
| 完整/截断 `LDDW`，以及伪 map-fd 标签 | 完整双槽写回 64 位常数并令 PC 加 2，缺第二槽返回非法编码。伪 map-fd 值 7 写回 7，模型自身未赋予 map 对象身份 |

可直接复用模型版本、上述宿主入口和失败基线。多指令节点必须在新程序中检验持续的状态和内存，同样的单步检查无需在旧探针重复执行。若使用跨 Rust 调用的方式推进指令，要保留分支各自的 frame **以及**约束 checkpoint。普通数据访存的结果只支持无标签情形，两条未实现的 tag 原语与已测普通访问分开处理。[顶层退出与内部调用返回](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/core/state.sail#L151-L172) · [程序及双槽解码](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/program/program.sail) · [帧与 checkpoint](https://github.com/rems-project/isla/blob/e9b5d945394277656593a0d429466d7fa0a2b4b3/isla-lib/src/executor/frame.rs#L307-L340)
