# v0.1.3 发布 eBPF 源码、实际包长与分支

**8 个 EXB2 的候选实际包长是 0、8257、8258。** 前两个长度检验短包路径，8258 才进入请求头、数据和循环。两种 case 在 **82 字节**就能因内容分别产生 PASS 和 TX；在上限 IPv4 长度下，**1513 和 1514 字节**还能区分两个同为 PASS 的机器码路径。just_drop 的整个 0…1518 域只执行两条指令。11 个工作负载的历史源码均已找回，并逐个重编出与发布 ELF 完全相同的文件。[固定源码树](https://github.com/nan-mu/libbpf-mcu/tree/917cceb77ec0016820a0b0092916873111004022/experiments) · [发布页](https://github.com/nan-mu/libbpf-mcu/releases/tag/v0.1.3)

可编辑配置位于本目录的 `*.coverage.json`。各文件的 `contract` 定义原域，`samples` 指定代表长度；未指定的包字节保留符号。执行步骤见[配置说明](README.md)。本文开头的研究覆盖 11 个程序，末节补充 firewall 和 just_tx。

## 固定源码与发布字节

GitHub 的轻量标签 `v0.1.3` 指向 `917cceb77ec0016820a0b0092916873111004022`，发布 ID 为 `463202430`。本地候选 checkout 的 HEAD 为 `ce6693a5…`，没有本地同名 tag。核对使用固定提交的 blob。每个 7z 的文件长度、SHA-256 与 GitHub 资产记录一致。解包后分别核验 `index.toml` 中的 C、eBPF ELF、解释器镜像和布局的长度与摘要，再与提供的 neutral-release-v3 文件逐字节核对。归档中带有实际 C 源码，这 11 份均等于固定提交对应的 `experiments/` 文件。[标签引用](https://api.github.com/repos/nan-mu/libbpf-mcu/git/ref/tags/v0.1.3) · [发布资产与摘要](https://api.github.com/repos/nan-mu/libbpf-mcu/releases/463202430/assets)

从固定提交取出 `include-bpf/`，按各归档 `report.md` 的 eBPF 参数，用 Homebrew clang 23.1.1 重编。11 个完整 ELF（包括调试信息）均与归档匹配。每份 ELF 抽取的 `xdp` 段均逐字节等于 `images/ebpf.bin`。布局均为偏移 0 的单一代码区、入口 0、8 字节对齐，maps 和 fixups 为空。下文的 slot 是 8 字节指令槽编号，字节偏移为 slot×8。分支位置取自实际 ELF 的 `llvm-objdump -dl` 并抽查装载发布镜像后的执行。[构建规则](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/crates/mcu/src/graph.rs#L151)

| 程序 | 7z 资产 ID | xdp 槽数 | 发布和重编得到的 ELF SHA-256 |
|---|---:|---:|---|
| noop | 812184149 | 251 | `308446680d0d81a3f1f5f81e96e14eeb6824569260f9d01c4d1126d5811d0cce` |
| prime | 812184210 | 326 | `b957d7fc03678b826c175deecd72c4d7854581e2b6e430fd0022be4ba4454ac3` |
| log2 | 812184042 | 519 | `f3085508064cee00afe63b932be56496b0ac78e0d2dd11702178c78bca336ebc` |
| copy | 812183732 | 343 | `b2ba5762cf665081f76ffd32af99a9f06cc7dcb4b775e1308cf39eede569c070` |
| fletcher32 | 812183851 | 380 | `8e66072b67e0159185e38b9305dccc0ccb1662c6a65d51218929cd9d319b0dbd` |
| bsort | 812183500 | 505 | `cffefb3a4a3019fb47f1c7522d2867aa6f1459638abc94752f81ab49e9bef449` |
| strcmp | 812184260 | 448 | `6b8803526b2ebb626c83701a4aef9b50630cde7b06bf45c45e20c1a3c2cb999b` |
| matmul | 812184099 | 559 | `0718963b2091758594b72af3e2d78f018f6473410df4732d9ba3b62d37461867` |
| just_drop | 812183925 | 2 | `74996f5a3c1b09ae65d269f9429f1091aba4a80dc7bf72463cfd8458a76d229e` |
| case_mark | 812183581 | 106 | `c5221fd76485efd93fe716b764f47c06d10bb3ef2225bbce8a27be40c73c2089` |
| case_swap | 812183661 | 106 | `767ac03cf52895999c771e58d3a0e481f48cbaaba0d687da1e9df809f44a6544` |

eBPF 编译使用 `-nostdinc -I include-bpf -include vmlinux.h`。该头文件提供 `__u64`、`struct xdp_md` 的前两个 u32 字段 data/data_end 及 XDP 动作。网络程序还包含 `bpf/bpf_helpers.h`（传递引入 `bpf_helper_defs.h`），`SEC("xdp")` 负责指定入口段。EXB2 的解析、常量、偏移和循环宏在各自 C 文件内。八个程序均以字节拼装小端字段，`EB_LOOP` 禁止 Clang 展开标记的循环，`eb_offset` 对标量取 `& 0x3fff`，`EB_CHECK` 检查实际指针加本次访问宽度是否越过 end。两个 case 的 `jtx_be16` 拼装大端字段，`JTX_SWAP` 展开六次交换。11 个入口均无 helper 或 map 调用。[上下文布局](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/include-bpf/vmlinux.h#L35146) · [动作](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/include-bpf/vmlinux.h#L22613) · [SEC 宏](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/include-bpf/bpf/bpf_helpers.h#L33)

## EXB2

令 L 为实际包长，N、R、V、I、S 分别为请求声明的规模、轮数、变体、输入字节、暂存字节。源码入口依次检查 `data+8258>end` 和 `end-data!=8258`。在原域 0…8258 下，L<8258 在第一个检查直接返回 ABORTED、无包写；其余合法长度仅有 8258。第二个检查的失败边要求超过 8258（且先通过第一个检查），属于域外。头长 64 和各内核的字节数都不是额外的可执行入口包长。[入口与固定容量](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/bsort.c#L210) · [matmul 入口](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/matmul.c#L266)

在 L=8258，入口先写响应区，再逐步校验魔数、版本=2、头长=64、当前任务 ID、两个零保留字、R∈[1,65536] 及各任务的 N、V、I、S。源字段偏移依次为 magic 0，版本 4，头长 6，任务 8，N 12，R 16，V 20，seed 24，I 28，S 32，保留字 56、60。输入从 64 开始，暂存从 64+I 开始。成功的整数布局满足 64+I+S≤8258。相同 L 下，保留每个实际未通过的有序检查、内核数据分叉、循环次数、完成及退出状态；若原 Φ 强制有效请求，须单独求证被排除的校验失败边。七个旧任务每轮重读 N 并检查是否变大，matmul 检查是否改变。在稳定请求、响应与头字段不重叠的契约下，这类失败和各 EB_CHECK 的可达性均应从实际模型核查。[请求解析与响应](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/bsort.c#L136) · [matmul 的预验证与轮循环](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/matmul.c#L210)

| 工作负载 / 固定 C | ID | L=8258 时的谓词、循环族与样本字段 | 发布 eBPF 的代表 slot |
|---|---:|---|---|
| [noop](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/noop.c) | 0 | N=0、V=0、I=S=0。仅外层 R 轮；R=1、2、65536 对应不同重复次数。 | 168/190 外层循环，179 重读 N。 |
| [prime](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/prime.c) | 1 | 0≤N≤8192，V=I=S=0。x 从 2 到 N，d 从 2 到 d>x/d 或整除时退出。N=0、1、2、4、5、8192 对应空循环、首次素数、合数提前退出与继续试除等情形。 | 206/214 外层候选数，273/281 试除边界，285 余数判断。 |
| [log2](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/log2.c) | 2 | 0≤N≤1024，V∈{0,1}，I=N×(V?8:4)，S=0。每轮 N 个字。64 位输入区分高字为零或非零；选中字按 2¹⁶、2⁸、2⁴、4、2 逐级比较，每次根据已右移的值判断。N=0、1、1024；同 N 下字值保持符号。 | 242 选择位宽，256 选择高/低字，258–290 为一次阈值梯。 |
| [copy](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/copy.c) | 3 | 0≤N≤4096，I=S=N，V=0。N=0、1、4096 检查空复制、单字节及最大复制；源区和目标区相邻，各轮依次读写 N 字节。 | 195/200 源与目标有效范围，205/206 循环边界。 |
| [fletcher32](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/fletcher32.c) | 4 | 0≤N≤4096，I=N，S=V=0。每两个字节读一个小端字，每 360 个字折叠；N 为奇数时还读末字节。N=0、1、2、719、720、721、4096，720 是工作数据量而非包长。 | 195 奇数尾分叉；230、238、241 均比较 360，来自同一源码条件。 |
| [bsort](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/bsort.c) | 5 | 0≤N≤128，I=S=4N，V=0。先复制 N 个字，再完整冒泡排序，比较 N(N−1)/2 次。每次 a>b 才交换；同一 N=2 可分别取升序、逆序、相等。N=0、1、128 检查空、单元素、上界。 | 207 空输入，235/239 复制循环，246/250 相邻比较的循环，343 决定是否跳过交换。 |
| [strcmp](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/strcmp.c) | 6 | 0≤N≤4096，I=2(N+1)，S=V=0。两段最终位置均须为零；程序按对比较前 N 个位置，遇不等、相等且为零，或耗尽 N 时退出。分别保留首个退出位置和已读对数；N=4096 时第二个终止符在偏移 8257。 | 172/178 终止符界限，180/182 终止符值；285 字节相等性，随后循环边判断相等字节是否为零。 |
| [matmul](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/exec_bench/matmul.c) | 7 | 1≤N≤26，I=8N²、S=4N²、V=0。先扫描两个矩阵的 2N² 个 u32；元素>255 时保留首次失败的位置。通过后每轮 N³ 次乘加、N² 个结果。N=1、2、26；比较 255 与 256。N=26 的 I=5408、S=2704，绝不能统一套用 4096。 | 193/201/209 元素扫描及上界检测，352/358 两个输入位置，388/415/422 内外循环，399 结果写入前的范围检查。 |

在全部八个发布镜像上，用已有 `scripts/exb2_concrete.py` 的独立解释器核查。长度 0 和 8257 都返回 0、没有包写。对 8257，noop/prime 的实际 slot 序列是 `0,1,2,3,4,5,59`，其余六个是 `0,1,2,3,4,5,60`。完整请求继续到第二个检查，noop/prime 在 slot 7 比较，其余在 slot 8 比较。八份两轮有效请求均返回 2，status=0 且 completed=2。相同长度的全零请求均返回 0 并写 BAD_MAGIC=1。实际解释器执行了有效请求及一组无效样本；无效样本是否计入具体 Φ 由所用清单决定。上述输出是 eBPF 侧的执行记录。

## just_drop、case_mark、case_swap

**just_drop** 直接返回 XDP_DROP，不读取 ctx 或包。发布代码 slot 0 置 w0=1，slot 1 退出。独立解释器对 L=0 和 1518 均返回 1，包写数为零。[固定源码](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/just_drop/just_drop.c#L4)

**case_mark 与 case_swap** 具有相同的接收条件。两份源码的成功分支都交换 MAC、写 CAS2、将 UDP checksum 清零，并分别写入标记值 1 和 2。下表列出发布机器码遇到的短路条件。每个失败分支都要求其前面的条件已通过，并直接进入 slot 105；成功分支写包后返回 3。相同 PASS 动作仍须区分不同失败位置。[case_mark](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/case/case_mark.c#L15) · [case_swap](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/case/case_swap.c#L44)

| 发布 slot | 继续执行的条件 |
|---|---|
| 5 | L≥82。内联解析器源码还有 L≥74 检查，已被外层 82 支配，发布机器码没有第二个 74 分支。 |
| 7、9、11、13、19 | Ethernet 类型为 IPv4，首个 IPv4 字节为 0x45，协议为 UDP，片段字段按 0x3fff 掩码取值为零。 |
| 24、25、29 | 60≤IPv4 总长 ip≤1500 且 14+ip≤L。这是报文字段驱动的动态包长分界。 |
| 35、36、41 | UDP 长度 u=ip−20、u≥40、目的端口 8080。依据前序 ip≥60 及 u=ip−20，slot 36 的失败条件在整数算术上互斥，正式不可达结论仍需在相应输入约束下检查。 |
| 43、45、47、49、51、53、55、57 | 从包偏移 42 起，JTX1、版本 1 及后续字段 0、0、32 逐一匹配。 |
| 58、60、62、64、66 | u=48，偏移 74…77 的四字节标记各为零。结合前序条件，TX 需要 ip=68、L≥82。 |
| 67…105 | 成功后写标记、CAS2、校验和与六对 MAC 字节，返回 TX。源代码对已确认为零的偏移 74…76 的冗余写已被消除；实际成功路径有 19 条单字节包写。 |

**修改采样长度的实例。** 两种 case 仅选 [0,81] 时，所有内容都在 slot 5 返回，没有条件能够启动解析。加入 82 后，直接使用上游 82 字节 case 请求可观察到 `66→67` 并返回 TX；仅将标记的最后一个字节改为 1，在相同长度可观察到 `66→105` 并返回 PASS。两种结果均已用加载实际发布镜像的独立解释器执行；两种程序的 TX 分别留下正确的标记值。同一帧补一个尾字节得到 83，两路仍在。最小 TX 长度无须要求精确等于 82。[上游测试输入与期望帧](https://github.com/nan-mu/libbpf-mcu/tree/917cceb77ec0016820a0b0092916873111004022/tests/fixtures/network)

另以 ip=1500、u=1480，在 L=1513 的真实路径为 `29→105`；L=1514 或 1515 的真实路径为 `29→30`，随后 `58→105`。动作均为 PASS。配置同时保留原域上端点 1518。对于一般合法 ip，slot 29 的阈值为 14+ip；固定几个数字不能代替证明符号 ip 的条件。L=74 位于外层拒绝域，未单列为必要样本。[动态边界](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/experiments/case/case_mark.c#L23)

## 复查与尚待证明的事项

以下以 noop 为例。在空临时目录展开固定提交的 `include-bpf/` 和 `experiments/exec_bench/noop.c`，将 `PKG` 指向经发布摘要校验并解开的 noop 归档。其他工作负载替换归档与固定源码路径即可。源文件使用绝对路径传给 clang，并按归档日志设置调试路径映射，以便比较完整 ELF。

```sh
PIN=917cceb77ec0016820a0b0092916873111004022
UPSTREAM=/path/to/libbpf-mcu
PKG="$RELEASE_MATRIX/artifacts/noop"
git -C "$UPSTREAM" archive "$PIN" include-bpf experiments/exec_bench/noop.c | tar -xf -
ROOT=$(pwd -P)
/opt/homebrew/opt/llvm/bin/clang -O2 --target=bpf -Wall -Wno-missing-declarations \
  -fno-stack-protector -g "-ffile-prefix-map=$ROOT/=" -fdebug-compilation-dir=. \
  -nostdinc -I include-bpf -include vmlinux.h -c "$ROOT/experiments/exec_bench/noop.c" -o rebuilt.o
cmp rebuilt.o "$PKG/objects/noop_bpf.o"
llvm-objcopy --dump-section xdp=xdp.raw rebuilt.o copy.o
cmp xdp.raw "$PKG/images/ebpf.bin"
llvm-objdump -dl --no-show-raw-insn rebuilt.o
```

动态复核复用 Sailspan 的 [EXB2 具体执行脚本](../../../../../../scripts/exb2_concrete.py)。其中 `build_interpreter` 的 `jit/src/bpf.rs` 与 `jit/src/bpf_vm.rs` 在该脚本的 oracle pin 和 v0.1.3 提交间均逐字节相同。以 `request(CASES[name])` 重建两轮请求，向既有解释器传入发布的 `images/ebpf.bin`、输入文件与输出文件。核对分支时，仅在临时副本的执行循环 `let insn = insns[pc];` 前加入 `eprintln!("{pc}");`，记录连续 slot。case 试验使用前述上游帧，按指定 L 截短或补零，动态分界例只修改大端 ip 和 u；对比 slot 路线及输出包。无需运行 RV32 后端。

仍待主任务在完整 Φ 上，从实际 Sail/Isla 转移检查每个可达类的存在性、遗漏或不可达边，建立循环族入口、保持和终止义务，并验证各类内的全域行为。两侧运行时等价、完整路径覆盖及证书重放均不在本研究结果中。

## firewall 与 just_tx 的补充验证

两份源码及头文件取自同一 v0.1.3 提交，使用上面的 Clang 选项和各自
`experiments/<name>/<name>.c` 重编。两份 ELF 均与发布对象逐字节相同。
编译 `firewall` 得到 SHA-256
`4174b6d8c3f13d9848a2c0cdd7c40718cd66ef9c5e56e12fe986d2ceca7022f8`，
`just_tx` 得到 `4215e30526d39f83595c7d2a93c661cd759017fd79d3c0278e23f28396a1b678`。

| 程序 | 从源码和指令选择长度的依据 | 同长时仍影响路径的输入 |
| --- | --- | --- |
| firewall | slot 5 拒绝不足 14 字节的以太头，slot 9 检查 34 字节的 IPv4 头。取 0、13、14、15、33、34、35、1518。 | slot 7 的 EtherType、slot 14 查找的源地址、slot 17 检查的返回指针。原域带有真实的 256 项 hash map。 |
| just_tx | 至少 74 字节。IPv4 长度字段允许 60…1500，还须满足 `14 + ip_len <= length`。取 0、73、74、75、1513、1514、1515、1518。 | IPv4、UDP、分片与端口字段、JTX1 负载头和 map 查找。固定的 key 为 17，数组有 256 项。可达性仍由原契约判定。 |

使用现有 `sailspan coverage` 对完整 0…1518 域运行，两个配置都保留符号包内容。
firewall 返回 `covered`（5 个路径类、55 条查询），just_tx 返回 `covered`
（20 个路径类、190 条查询）。将每条 SMT-LIB 查询交给同机的独立 Z3 进程，
245 次返回值与报告一致。报告和摘要见[路径覆盖矩阵](matrix.json)。
这使旧入口的代表长度覆盖达到 5/13。新版循环证书及双方程序对的全域裁决仍待验证。
