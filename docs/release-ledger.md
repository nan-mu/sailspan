# v0.1.3 逐组发布验收

`scripts/release_ledger.py` 每次从固定的 13 个归档重建输入。每个原始 ELF 与三个发布镜像各占一行；39 行在 `original` 下，24 个空包对照在 `short_controls` 下。每行记录原始 ELF、ELF 的 xdp 段、目标镜像、装载布局、绑定、适用的 AOT 对象和归纳输入。归档哈希和 ELF 哈希同时约束重定位，布局哈希覆盖完整 fixup 表。原始机器执行仍须由对应模型或经检查的定理建立。

`required_observation` 来自宿主契约，`verifier_observation` 来自重建的 manifest。网络的正常包交付使用 `packet_delivery`。八个 EXB2 程序使用 `in_place_response`，成功和 ABORTED 后均读取实际缓冲区。旧模型只提供交付观察时，两个字段不同，正式验收保持未决。每个短包对照继承所属程序的宿主契约。[EXB2 发布 ABI](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/docs/benchmarks.md#exb2-compute-abi)

`firewall` 和 `just_tx` 的 6 行还以 `map_observation` 绑定 XPOST 独占 ingress 租约及宿主提交。执行期间控制面读 map 会收到 Busy，重入的 ingress 会被拒绝，release 等当前执行结束才开放控制面。两项宿主实验都在 disable 之后取计数。比较须保留每个可见 helper、终止或故障边界的 map 对象、已提交状态和适用事件的顺序。原始读写宽度与写序可用来解释实现；无中间可见边界时，一次 word 写和四次 byte 写本身不足以建立对外差异。[访问门控](https://github.com/nan-mu/xpost/blob/9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56/src/map/mod.rs#L48) · [单次 ingress](https://github.com/nan-mu/xpost/blob/9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56/src/xdp/ingress/mod.rs#L105) · [租约释放](https://github.com/nan-mu/xpost/blob/9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56/src/xdp/mod.rs#L772) · [just_tx](https://github.com/nan-mu/xpost/blob/9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56/xpost-test/common/src/exam/just_tx.rs#L690) · [firewall](https://github.com/nan-mu/xpost/blob/9cb03b795c8d45c5d107cf8e63b90dca6f1dcb56/xpost-test/common/src/exam/firewall.rs#L246)

## 运行

在仓库根目录使用 Python 3.11 或更高版本、LLVM、7-Zip、Z3 及 Cargo。下面的 `ARCHIVES` 代表包含 13 个 `.7z` 的目录，`OUTPUT` 代表该次运行专用的输出目录。Rocq 构建依赖和生成源见仓库的 [Sail/Rocq 接口说明](sail-rocq-bridge.md)。

```sh
cargo build --release --locked
python3 scripts/release_ledger.py init ARCHIVES OUTPUT
python3 scripts/release_ledger.py run ARCHIVES OUTPUT --jobs 3 --timeout 60
python3 scripts/release_ledger.py inspect ARCHIVES OUTPUT
python3 scripts/release_ledger.py run ARCHIVES OUTPUT --row copy-jit --retry --timeout 180
python3 scripts/release_ledger.py prove ARCHIVES OUTPUT --row just_drop-ebpf --support SUPPORT --generated GENERATED
python3 scripts/release_ledger.py check ARCHIVES OUTPUT --support SUPPORT --generated GENERATED
```

`--binary` 指定调用者信任的普通验证器，默认是 `target/release/sailspan`。逐组的源级与符号检查必须使用同一受信二进制。其生成的 Sail、Rocq 理论与支持库、符号模型与适配器必须匹配已审查的版本集合；扩展方法时须复核变更的命题与依赖，再更新 [模型和理论哈希](../scripts/release_checks/whole_image_v1.json)。回执包含实际执行的证明检查器哈希；最终检查重新运行验证器和内核，并逐项比较结构化的两侧命题、终止步、完整回执和原件偏移。模型、输入绑定或普通验证器版本变化时从新目录初始化。

`run` 完成一行即原子替换账本，证据先写入 `evidence/<sha256>.json.gz`。重复运行默认续做未尝试的行。超时或错误保留原行，使用 `--row` 和 `--retry` 可用新预算重试；重试会撤下该行旧的正式结论。单次 verify、replay 和 check-certificate 的时限为 `--timeout`，每次 Z3 为 `--solver-timeout`，同一行的子进程共用 `--row-timeout` 总预算。超时会清理该调用并保存阶段。进程锁避免并发写入互相覆盖。`inspect` 重建固定行集、核对文件内容与报告中的机器、ABI 和原域，返回成功表示账本完整。`prove` 只在证明及符号报告均通过复验后保存正式结论。`check` 从头检查提交的终态证据，任一原域行或短包缺证即返回非零。输出中的 accepted 是本次实际复验的数量。

## 旧门槛及证据承接

| 义务 | 正式检查 |
| --- | --- |
| 归档、装载字节、ABI、模型和精确行集 | 重建原固定资产及 ELF/镜像关系，核对 manifest 和每个报告的两侧身份，并独立核对 39+24 个域。 |
| 原域非空、覆盖、确定性、跨侧比较 | 重新运行受信 CLI 并比较完整报告与摘要。沿用 `check_release_matrix.check_row` 对实际 SMT 查询独立求解并检查所需极性。 |
| 循环、终止、JIT 合成和内存前提 | 凡采用归纳路径，沿用原检查器的建模 PC、逐规则、访问引理、入口和全域前提检查。缺少适用的源证据仍未决。 |
| 机器语义、约化依赖、条件合并和最终观察 | 当前支持的 `WholeImage` 路径逐侧从完整 eBPF 字节和生成的 Sail/Rocq 步语义直接证明首次终止、此前事件和对象保持。另查双侧完整轨迹与最终包定理、输入域、程序绑定和闭合假设。该证明直接覆盖整段执行。其它变换须提供适用于实际机器行为的可复核证明才能新增接受路径。 |
| `different` 的合法见证、实际结果和首次分歧 | 旧 `verify/replay/check-certificate` 与查询可记录为诊断。正式关闭还需独立机器执行确认同一输入下的可见 action、包、map 等输出；当前版本会使缺少完整重放的行保持未决。已有完整反例只需成立于该合法输入。 |

历史整批 `check_release_matrix.py` 保留重跑、归纳、SMT 和固定输入证书审计；正式发布验收统一使用 `release_ledger.py check`。局部 `--check-summary` 回执、普通 SMT 的 equivalent、旧的首写分歧或求解超时均保存为未决。源级路径重新执行受信检查器，由它重建固定支持库与生成的模型、调用 Rocq 内核。账本检查器再将实例、四个定理及共同输入与机器报告核对。证明强度和具体覆盖范围随每行回执交付。[原接受器](../scripts/check_release_matrix.py) · [源证据接线](../scripts/release_checks/ledger_proof.py)
