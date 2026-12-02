# 上游 Sail 接入点

本文件记录 PR5 设计阶段已读取的真实源码，供建立 Adapter 和工具链时使用。这里是静态源码核对，不是已编译、已运行或已证明的实现。以下 RISC-V 版本是调查 pin，最终可选择与 Isla 兼容的固定上游版本；不得把拟议 hook 当成现成接口。

## eBPF：OpenSourceVerif/sail-ebpf

PR4 原局部分析使用 767a79b954aeec91464303220a65f92008cbdb8f。以下均为该提交：

- [ebpf.sail_project](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/ebpf.sail_project)：prelude/core/alu/jmp/mem/program/main 的模块组织。
- [program.sail:66–96](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/program/program.sail#L66-L96)：step_program 从原程序取指，单独处理 LDDW，调用 execute。优先复用这一入口或其原始 decode/execute 组合；不要重复实现译码。
- [mem_insts.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_insts.sail)：上游决定有效地址、宽度、符号扩展及 PC 更新，调用内存接口。
- [mem_interface.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_interface.sail)：ebpf_read_mem_bytes / ebpf_write_mem_bytes 使用 Sail v1 concurrency interface，构造 read/write request 并处理结果。可考虑替换平台内存 backend 或最小接口适配，不改指令语义。错误分支不能默认返回零。
- [jmp_insts.sail:475–530](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/jmp/jmp_insts.sail#L475-L530)：静态 helper 调用推进 PC 并返回 Call_Request；内部调用及程序退出不同。
- [core/state.sail:140–173](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/core/state.sail#L140-L173)：begin_internal_call 和 finish_program_or_internal_call 维护上游调用语义。
- [core/regs.sail](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/core/regs.sail)：PC 为 slot，独立 r0…r10。

## RISC-V：riscv/sail-riscv

调查提交 61a273bd1b25a4ffd70fa6ada5918ded0b101127：

- [riscv.sail_project](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/riscv.sail_project)：模块与平台依赖。
- [postlude/step.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/postlude/step.sail)：fetch、ext_decode/ext_decode_compressed、扩展启用、nextPC、ExecuteAs 和 execute 分发。直接使用上游执行机制时保留其必要前置和后继状态；仅调用 execute 未必等同完整 step。
- [extensions/I/base_insts.sail:281–331](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/extensions/I/base_insts.sail#L281-L331)：LOAD/STORE 调用 vmem_read/vmem_write，保留上游宽度和错误处理。
- [core/phys_mem_interface.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/core/phys_mem_interface.sail)：v2 concurrency interface；read_ram/write_ram 构造请求、转换字节及元数据。与 eBPF 的接口版本不同。
- [sys/mem.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/sys/mem.sail)：checked_mem_read/write 包含 PMP/PMA 检查、非对齐拆分和 MMIO/RAM 分派；mem_read_priv_meta 与 mem_write_value_priv_meta 在整体操作结果后调用对应 callback 或 exception callback。仅在 RAM 层接入会看到拆分后的访问，不等于原观察粒度；需要验证宽度/失败/部分提交及 hook 的精化关系，不能直接删除检查。
- [core/regs.sail](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/core/regs.sail)：PC、nextPC、X 寄存器访问。使用真正 RV32 配置，不用 RV64 后截断代替。

## 基线和设计边界

[PR4 model/README.md](https://github.com/nan-mu/sailspan/blob/dbeeb4e1c6f0750b817a47f85747e603e21a5464/model/README.md) 说明现行 xdp.sail 是自行实现的双 ISA 子集，而非上游模型的 Adapter。[构建脚本](https://github.com/nan-mu/sailspan/blob/dbeeb4e1c6f0750b817a47f85747e603e21a5464/model/rebuild.sh) 当前输入单个 Sail 文件，工具链为 0.20.3；PR5 需要真正支持上游项目的模块和配置，尚未确认现行工具链能编译调查中的 RISC-V 版本。

建议的连接关系是：上游指令语义 → 各 ISA 的内存/ABI Adapter → 同一共享 XDP Sail 环境 → 观察；分别编译生成 IR。任何示意函数名和文件名均可由实现者按实际接口调整。真正的验收在 taskbook.md，不把示意接口当成已经存在的 API。
