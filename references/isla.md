# Isla 连续推演的集成依据

本文件说明 G2/G3 的上游入口和已确认限制，用于选择最小适配路径，不规定实现语言或另设目标。以下是固定源码审查结论，尚未实测 eBPF 多指令执行。

## 连续执行

- [Sail eBPF program.sail @ 767a79b](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/program/program.sail)：已有 step_program、run_program、execute 与双槽解码，run_program 在 Retire_Success 后继续。现有 [footprint.sail](https://github.com/nan-mu/sailspan/blob/035c5c5bd4118a77827d38faf2909249c0bd73df/evaluation/footprint.sail) 只接受单指令。优先复用模型并增加最小顺序入口。
- [Isla footprint.rs @ b8e614b](https://github.com/rems-project/isla/blob/b8e614bda4a20e42c37d8b216853653133d04322/src/footprint.rs)：支持 custom function，使用 LocalFrame、TaskState、checkpoint、executor 和事件树；当前 CLI 的普通 opcode_bytes 上限 8 字节，已有 LDDW 走 partial 128 位输入。优先使用现有执行器/库 API 或最小文件/words 入参适配，不把任意长 Node 塞入固定宽度 opcode。
- 若直接使用 step_program 的取指依赖具体 PC，区分局部索引与符号化入口/出口 PC，或明确实际 section slot 的前提并检查 PC 增量（模型为 128 位槽编号）。处理最后一条正常退休、LDDW 两槽、局部终止和分叉。
- 保留 Cycle/Instr 或等价机器索引作为指令事件边界。不要依靠汇编展示文本定位或解码。

## 顺序内存

[Isla memory.rs @ b8e614b](https://github.com/rems-project/isla/blob/b8e614bda4a20e42c37d8b216853653133d04322/isla-lib/src/memory.rs#L545-L648) 的默认 read_symbolic 创建 fresh 位向量；write_symbolic 记录 WriteMem 并返回符号 Bool。共享 LocalFrame 不足以保证 load-after-store 或重复 load 的关联。MemoryCallbacks 是已有顺序内存约束接入点；先找现成实现，再做最小适配。检查符号地址、别名、重叠宽度、小端字节、写入成功/失败与路径状态的继承。不得假定符号地址互异、改为固定地址或过滤失败路径。检查 [Sail 内存效果](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_interface.sail#L79-L103)，确保必要内存约束可以从最终机器产物读回。语义域与合法访问前提明示，不假定 Linux verifier 已处理。

## isla-lang

[固定版本 bda86c9](https://github.com/rems-project/isla-lang/tree/bda86c9f0bd28bbaa2481f50ddc986ede342805a)：isla_lang.ml 导出 AST/Parser/Lexer/PP；isla_lang.ott 定义 Trace tree、ReadReg/WriteReg、ReadMem/WriteMem、SMT、Cycle/Instr 与 segment；traces.v 提供 Coq Trace 和符号替换；litmus.v 的 Litmus.Test.threads 明确是 multi-instruction traces。它能表示连续指令和分叉，但 parser 不执行状态规则。本轮只需 OCaml 原生 AST 和可读回序列化，不要求 Coq 库或额外通用 IR。G2 产生的真实状态继承必须保留到机器输出。

## Islaris 备选

仅在主路线取得实际阻塞证据后使用。参考 [opsem.v @ c978e10](https://github.com/rems-project/islaris/blob/c978e10f50db5c40f0fdf113f5f76a779782c6f9/theories/opsem.v) 的 trace_step/seq_step、[lifting.v](https://github.com/rems-project/islaris/blob/c978e10f50db5c40f0fdf113f5f76a779782c6f9/theories/lifting.v) 的状态规则，必要时以 isla-lang 结构化组合 ITL。已知 seq_step 对已映射内存的 LWriteMem 忽略 res（TODO），不能直接用于证明写入失败保持内存。根据真实 Sail 契约作最小适配，并实际消费节点 Trace；仅生成 Coq 文件、无依据公理、删除失败分支或恢复旧 SMT composer 均不满足目标。保留同等验收，若仍阻塞明确报告，不扩大到通用形式化证明。
