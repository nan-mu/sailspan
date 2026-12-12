# XDP packet delivery equivalence

For an ingress program with exclusive access to an input packet, the packet
handed off by `XDP_PASS` is built from the terminating buffer.
`XDP_TX` likewise hands off the terminating frame for transmission on the
receiving interface. Use this observation only where the caller uses these
actions this way. Select `packet_delivery` for ingress or `in_place_response`
for callers that read the buffer after return. The released EXB2 caller reads
its response in place, including on an error return. Both modes are recorded
in verification, replay and certificate reports. [EXB2 host contract](https://github.com/nan-mu/libbpf-mcu/blob/917cceb77ec0016820a0b0092916873111004022/docs/benchmarks.md#L20) · [Linux BPF run documentation](https://docs.kernel.org/bpf/bpf_prog_run.html)

## 可观察状态

两侧接收相同的逻辑输入。到达终态时，令 `L` 为模型中的实际包长，且有 `L ≤ capacity`。比较器从该状态直接读取包、可写上下文字节和 map。逻辑 map 的存在位决定各槽的键和值是否可读。该模型的 lookup 和已存在值的更新保留槽位身份，两侧按共同输入中的同一槽比较。

- ingress 的 PASS/TX 交付实际 `packet[0:L]`。DROP/ABORTED 交付动作及外部副作用，包的可见长度为零。其他动作保留显式义务。
- EXB2 的可见长度在每次正常返回时均为 `L`。两个相同的 ABORTED 返回仍可能产生不同响应。
- 运行时包越界以故障类型及当时实际已提交的包、上下文、map 和先前外部事件比较。尝试访问的偏移与宽度留在原始轨迹中。未实现的 Sail 操作继续产生分析义务。
- 两侧按顺序比较实际 helper 调用及其逻辑参数、lookup 结果、map 写和上下文写。完整物理调用现场留在路径关系中。内部包写和 map 读对最终包、后继控制、key、map 更新或故障的影响由真实指令继续推演。

对每条完成路径逐字节核对终态值与该侧入口的类型化输入。两个值是同一符号，或等于同一钉定字节时，该路径在该偏移保留了输入。求两侧所有完成路径上其余偏移的并集 `S`。对 `i ∉ S`，若交付长度相同，则双方该字节均等于共同输入字节或均不可见。因此比较动作、长度、外部副作用及 `S` 上所有可见字节，即可比较整包。原始包长、分支相关性和其他未决路径仍参与覆盖检查。具体反例恢复全部字节，独立的 `check-certificate` 用完整终态逐字段核验。

The path comparison checks nonemptiness of Φ, coverage by complete paths,
absence of reachable proof obligations and determinism of the projection.
It establishes equivalence when no shared input has distinct projected
outputs. A difference requires a resolved shared input and actual paths with
different projected outputs, followed by a fresh execution. The raw ordered
observations are stored separately for that witness and checked again by
`replay` and `check-certificate`.

### Identical upstream eBPF executions

An exact identity proof can compare the full behavior before any projection.
It requires the reviewed upstream eBPF IR, identical linked instruction
operands, entry and read-only data, and identical physical bindings for the
shared logical inputs. The verifier runs each supplied ranked certificate
against the corresponding real machine code and checks termination and
packet-only operation coverage on both sides. The same initial state and
step relation then yield the same set of complete state and observation
histories for each input, even at returns whose packet visibility still
requires an external contract. Equal histories agree under any common
observation function. This rule is recorded as
`observation_proof: "identical_terminating_steps"`. The packet profile
uses this rule only for exact eBPF identity.

## Packet memory rules

The following are consequences of the projection of the **actual** final
frame. Rust encodes equality of the final vector slice and does not implement
the ISA, reconstruct stores from their events, or swap any operations during
execution. The lane semantics follow the successful packet branch of the
[shared Sail access function](../model/upstream/xdp-environment.sail).
Both ISA adapters delegate endianness and partial commit to their actual
upstream execution. A reported fault or unclassified effect prevents this
profile from treating the prefix as successful.

Consider two writes A and B in a packet-only region, with the same incoming
logical state and successful accesses in both orders. Assume no observation
escapes between them and the actual address and byte values for each write
are equal in both executions. That last premise is necessary when an
earlier write affects a later load, pointer, branch or value. Each Sail store
assigns its addressed lanes and leaves every other byte unchanged. For an
arbitrary byte index there are four cases.

| Index membership | Post-state byte after A then B | Post-state byte after B then A |
| --- | --- | --- |
| Outside both writes | Initial byte | Initial byte |
| In A only | A lane | A lane |
| In B only | B lane | B lane |
| In both writes | B lane | A lane |

Thus disjoint ranges commute, including conditionally disjoint symbolic
ranges after the path condition entails disjointness. Overlap commutes
exactly when the common lanes agree, given the same addresses and data
premise. Same-address stores of different widths leave all lanes that only
one write covers intact. A sequence of writes can be merged when at every
live index the merged effect equals the last successful write that covers
that index, or the original byte if none covers it. A restoration is
invisible at delivery when the actual final byte equals the incoming byte.
A consumed read is retained in the value relation through the actual Sail
step. These statements exclude overflow and failed or partly committed
requests unless the actual committed lane sets and observations have been
established.

The pointwise argument is preserved by a continuation that sees related
states and produces related effects. For a local rewrite, equal packet
bytes alone do not establish that premise. Registers, context, internal
stack and other live state must also correspond where the continuation can
use them. The whole-program comparator traverses the real continuation on
each side, including reads, address arithmetic, branches and their
failures, before projecting the final outcome.
