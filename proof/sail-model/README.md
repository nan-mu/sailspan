# Handwritten Sail platform model in Rocq 9.2

[The Route B bridge](SailArchBridge.v) builds fixed eBPF and RV32 instances
of [Stage 1's `SailArch`](../stage1/SailStep.v). A runtime input is a
`Memory`. The image fixes the entry PC, register convention, platform,
layout, relocations and code. Each step fetches the raw instruction at the
current PC and has one choice, `tt`.

## Which programs are closed

A `ClosedImage` supplies an inhabited legal domain and proves `supported`
for **every** member. In this construction all executions take the specified
number of normal steps followed by one finish or fault. A missing instruction,
refusal or early stop fails that contract. Legality checks initialization,
memory and the image's data preconditions. The support proof is separate
from the input predicate.

| Instance | Additional domain in the demo layout | Normal steps | Terminal |
| --- | --- | ---: | --- |
| `ebpf_sail_arch` | The one-entry table `demo_table`, arbitrary legal packet and stack | 6 | Stack key 42, lookup at slot zero, read value 2, finish |
| `rv32_sail_arch` | Packet length at least 8 | 3 | Copy the first packet word to offset 4 and return it |
| `fault_arch` | Packet length 8 | 1 | Packet fault at offset 8, width 1 |
| [eBPF copy and RV32 split](PacketCopy.v) | Packet length at least 8 | 3 and 4 | Return the first word after one store or two halfword stores |

[ClosedForest.v](ClosedForest.v) constructs a `ForwardRun` from the actual
root. Its direct dispatcher replays the entire arrival state. Each expansion
proves soundness and coverage, carrying the input guard, state, events and
parent along the path. The single terminal leaf depends on the input.
Both work and pending lists are empty. [ClosedPrograms.v](../end-to-end/ClosedPrograms.v)
uses these runs and the replay forest to prove `complete` and `ready` and
exhibits active histories. The Stage 1 equivalence theorem is unchanged.

## What the raw words determine

[EbpfSail.v](EbpfSail.v) decodes canonical slots and an LDDW continuation.
The subset includes MOV64, ADD64, constant and map-FD LDDW, ordinary scalar
loads and stores, selected sign-extending loads, JA, JEQ, static lookup and
EXIT. A narrow instruction requires a zero extra slot. Register bindings
travel in the state. Moves copy authority, immediate pointer offsets preserve
the relevant object, and map hits retain their pointer and business key.
An unbound scalar cannot authorize a lookup. Context data and data-end carry
distinct tags.

[Rv32Sail.v](Rv32Sail.v) derives the width, operation and scalar schedule
from the word. It handles ADDI, LUI, AUIPC, scalar loads and stores, BEQ,
BNE, JAL, JALR and selected compressed ADDI and register-jump forms.
The load guard tests the entire interval for overlap with dirty stack bytes.
`full_load` and `full_store` prove the whole-callback results for arbitrary
data. The existing fragment proofs cover disjoint assembly, abort and commit.

[ModelSoundness.v](ModelSoundness.v) proves `raw_words_determine_outcome`
and `rv32_raw_words_determine_outcome`. With the same platform, entry and
initial data, pointwise equal raw images yield equal terminal histories,
including sources, even at different execution budgets. The examples reject
a dirty exit, a dirty exit after a valid instruction and the unsupported
RV32 word `0x33` as closed programs. The pair `0x1000000b7`, `0x95`
returns 1. At a branch join the same eBPF load can use different authorities.

## Observations and reductions

Each occurrence keeps its ISA, PC, original word, continuation or width,
ordinal, kind and payload. The model adds successful packet and context
read labels 11 and 12 to [XdpSail.v](XdpSail.v). They preserve offset,
width, value and the source address while retirement status stays zero.
The RV32 example retains PCs 0, 4, 8 and 12. A helper request keeps the
key read's source before the lookup result. A fault retains prior reads.
Status 1 finishes, 4 and 10 report packet and stack faults, and other stops
become `StepUnsupported`, which carries no terminal history.

[The hash proof](SailArchBridge.v#L130-L263) relates masked OR to the
sequential scan and [the Stage 1 reduction](../stage1/HashLookup.v) under
ownership, 32-bit key, capacity, filter and non-wrapping range hypotheses.
Membership never reads value bytes. A miss yields zero and `AccessNone`.
[RouteBBridge](../stage1/RouteBBridge.v) encodes a miss as zero and a hit
as the slot plus one. The model retains a separate hit indicator for slot zero.

[The RV32 refinement](SailArchBridge.v#L265-L471) preserves registers until
an abort. After abort it preserves the invalid kind and prevents a write
even if the raw reduction changes scratch bits. A fresh request starts a
new transaction. [The store result](SailArchBridge.v#L921-L933) relates
the fragment schedule to the fast end check and the checked XDP write.

## Checks

Run in the repository root with Rocq 9.2 and Stdlib on the path or set
`ROCQ_BIN` to the Rocq executable.

```sh
cargo test --locked --test sail_model_proofs
./proof/sail-model/check.sh
cargo test --locked --test sail_model_proofs -- --include-ignored
```

The default Rust tests check the nine input pins, platform constants and
proof escape tokens outside comments in all four proof directories. The
ignored test runs the isolated [checker](check.sh). It enumerates proofs
and definitions from Rocq's `.glob` files, verifies each `Print Assumptions`
response, runs the curated Stage 1 audit and checks the libraries with
`rocq check -silent`. The joint checker also imports the model.

## Source map

Ranges are inclusive at the versions pinned in
[the Rust test](../../tests/sail_model_proofs.rs). The kernel verifies the
Rocq terms. The correspondence to the pinned Sail source remains a review
obligation.

| Sail source | Rocq implementation and proofs | Behavior |
| --- | --- | --- |
| [xdp-decode.sail 1–20](../../model/upstream/xdp-decode.sail#L1-L20) | [XdpSail.v 34–40](XdpSail.v#L34-L40) | Tagged shape, next and destination PCs, flow, role, default selector 255. |
| [xdp-hash.sail 1–13](../../model/upstream/xdp-hash.sail#L1-L13) | [XdpSail.v 72–96](XdpSail.v#L72-L96), [XdpSail.v 104–149](XdpSail.v#L104-L149) | 256 guarded iterations, XOR and two's-complement zero test, masked OR and found bit. |
| [xdp-hash.sail 14–16](../../model/upstream/xdp-hash.sail#L14-L16) | [XdpSail.v 98–102](XdpSail.v#L98-L102), [SailArchBridge.v 180–243](SailArchBridge.v#L180-L243) | Eight-byte stride on a hit and null on a miss. |
| [xdp-environment.sail 1–55](../../model/upstream/xdp-environment.sail#L1-L55) | [XdpSail.v 9–17](XdpSail.v#L9-L17), [XdpSail.v 153–186](XdpSail.v#L153-L186), [XdpSail.v 211–221](XdpSail.v#L211-L221) | Bit widths, layout, backing vectors, map state, event and call fields. |
| [xdp-environment.sail 56–67](../../model/upstream/xdp-environment.sail#L56-L67) | [XdpSail.v 223–240](XdpSail.v#L223-L240), [XdpSail.v 425–441](XdpSail.v#L425-L441) | Emit, status, live fault fields and unsupported result. |
| [xdp-environment.sail 69–81](../../model/upstream/xdp-environment.sail#L69-L81) | [XdpSail.v 62–69](XdpSail.v#L62-L69) | Initialization bitmap over the 1024-byte backing store. |
| [xdp-environment.sail 83–107](../../model/upstream/xdp-environment.sail#L83-L107) | [XdpSail.v 49–60](XdpSail.v#L49-L60), [XdpSail.v 242–249](XdpSail.v#L242-L249), [XdpSail.v 320–332](XdpSail.v#L320-L332) | Ordered dispatch, bounds, little-endian accesses and an additional successful read marker. |
| [xdp-environment.sail 108–132](../../model/upstream/xdp-environment.sail#L108-L132) | [XdpSail.v 251–283](XdpSail.v#L251-L283), [XdpSail.v 515–533](XdpSail.v#L515-L533) | Context fields, explicit read markers and protected writes. |
| [xdp-environment.sail 133–162](../../model/upstream/xdp-environment.sail#L133-L162) | [XdpSail.v 285–292](XdpSail.v#L285-L292), [XdpSail.v 326–332](XdpSail.v#L326-L332) | Stack offsets relative to the top, initialization and read-only storage. |
| [xdp-environment.sail 163–196](../../model/upstream/xdp-environment.sail#L163-L196) | [XdpSail.v 294–332](XdpSail.v#L294-L332), [XdpSail.v 490–510](XdpSail.v#L490-L510) | Bound slots, per-value bounds, byte replacement, map ID and business key. |
| [xdp-environment.sail 198–208](../../model/upstream/xdp-environment.sail#L198-L208) | [XdpSail.v 349–356](XdpSail.v#L349-L356) | A live key source must still denote the latest present slot. |
| [xdp-environment.sail 210–252](../../model/upstream/xdp-environment.sail#L210-L252) | [XdpSail.v 360–381](XdpSail.v#L360-L381), [XdpSail.v 394–400](XdpSail.v#L394-L400) | Handle and frame validation, stack/packet/rodata/live-value key sources and failed reads. |
| [xdp-environment.sail 253–265](../../model/upstream/xdp-environment.sail#L253-L265) | [XdpSail.v 182–186](XdpSail.v#L182-L186), [XdpSail.v 383–392](XdpSail.v#L383-L392) | Array or hash selection, last pointer and key, result marker. |
| [xdp-environment.sail 267–289](../../model/upstream/xdp-environment.sail#L267-L289) | [XdpSail.v 380–406](XdpSail.v#L380-L406) | Frame guard, request, key dependency, helper ID 1 and acknowledgement. |
| [xdp-environment.sail 291–295](../../model/upstream/xdp-environment.sail#L291-L295) | [XdpSail.v 223–240](XdpSail.v#L223-L240), [XdpSail.v 376–381](XdpSail.v#L376-L381) | Fresh per-step projection with quiet event registers and no pending fault. |
| [rv32-memory.sail 1–19](../../model/upstream/rv32-memory.sail#L1-L19) | [Rv32Sail.v 11–16](Rv32Sail.v#L11-L16), [Rv32Sail.v 72](Rv32Sail.v#L72), [Rv32Sail.v 299–304](Rv32Sail.v#L299-L304) | Window, port, latched request fields, data-seen and invalidation. |
| [rv32-memory.sail 21–33](../../model/upstream/rv32-memory.sail#L21-L33) | [Rv32Sail.v 17–21](Rv32Sail.v#L17-L21), [Rv32Sail.v 122–128](Rv32Sail.v#L122-L128) | Begin, width and kind guards, second data request rejection. |
| [rv32-memory.sail 35–50](../../model/upstream/rv32-memory.sail#L35-L50) | [Rv32Sail.v 23–37](Rv32Sail.v#L23-L37) | Modulo-64 offset, byte mask, disjoint fragments and insertion. |
| [rv32-memory.sail 52–67](../../model/upstream/rv32-memory.sail#L52-L67) | [Rv32Sail.v 39–70](Rv32Sail.v#L39-L70), [SailArchBridge.v 429–471](SailArchBridge.v#L429-L471) | Expected word and mask checks, truncated commit, memory preservation. |
| [rv32-memory.sail 69–104](../../model/upstream/rv32-memory.sail#L69-L104) | [Rv32Sail.v 73–91](Rv32Sail.v#L73-L91), [Rv32Sail.v 112–120](Rv32Sail.v#L112-L120), [Rv32Sail.v 586–601](Rv32Sail.v#L586-L601) | Fetch window, first whole load, subsequent slices. |
| [rv32-memory.sail 106–120](../../model/upstream/rv32-memory.sail#L106-L120) | [Rv32Sail.v 93–108](Rv32Sail.v#L93-L108), [Rv32Sail.v 172–176](Rv32Sail.v#L172-L176), [Rv32Sail.v 194–208](Rv32Sail.v#L194-L208) | Plain store callback, little-endian pieces and commit. |
| [rv32-memory.sail 122–154](../../model/upstream/rv32-memory.sail#L122-L154) | [Rv32Sail.v 286–297](Rv32Sail.v#L286-L297), [Rv32Sail.v 523–550](Rv32Sail.v#L523-L550) | Dirty reads, register writes, link flag and scratch copy propagation. |
| [rv32-adapter.sail 1–29](../../model/upstream/rv32-adapter.sail#L1-L29) | [Rv32Sail.v 299–304](Rv32Sail.v#L299-L304), [Rv32Sail.v 316–322](Rv32Sail.v#L316-L322), [Rv32Sail.v 406–410](Rv32Sail.v#L406-L410) | Frame state, initialization guard, 32-bit registers and retirement counter. |
| [rv32-adapter.sail 31–58](../../model/upstream/rv32-adapter.sail#L31-L58) | [Rv32Sail.v 412–433](Rv32Sail.v#L412-L433) | JIT and ordinary frames, alignment, helper arguments, result, clobbers and return PC. |
| [rv32-adapter.sail 60–80](../../model/upstream/rv32-adapter.sail#L60-L80) | [Rv32Sail.v 178–189](Rv32Sail.v#L178-L189), [Rv32Sail.v 464–566](Rv32Sail.v#L464-L566) | Fetch validation, per-step resets, supported decoded effects and refusal. |
| [rv32-adapter.sail 81–112](../../model/upstream/rv32-adapter.sail#L81-L112) | [Rv32Sail.v 435–457](Rv32Sail.v#L435-L457) | Link and redirect, one-step token, sentinel exit and frame tracking. |
| [rv32-adapter.sail 114–125](../../model/upstream/rv32-adapter.sail#L114-L125) | [Rv32Sail.v 387–404](Rv32Sail.v#L387-L404) | Direct and indirect link classifications. |
| [rv32-adapter.sail 126–178](../../model/upstream/rv32-adapter.sail#L126-L178) | [Rv32Sail.v 306–404](Rv32Sail.v#L306-L404) | Flow and role shapes for the supported raw encodings. Compressed jumps are limited to register-indirect forms. |
| [rv32-bridge.sail 1–15](../../model/upstream/rv32-bridge.sail#L1-L15) | [Rv32Sail.v 299–322](Rv32Sail.v#L299-L322), [Rv32Sail.v 417–433](Rv32Sail.v#L417-L433), [XdpSail.v 425–441](XdpSail.v#L425-L441) | PC, register, call, return and status signals. |
| [rv32-bridge.sail 17–20](../../model/upstream/rv32-bridge.sail#L17-L20) | [Rv32Sail.v 51–70](Rv32Sail.v#L51-L70), [Rv32Sail.v 191–208](Rv32Sail.v#L191-L208), [Rv32Sail.v 603–626](Rv32Sail.v#L603-L626) | Flat little-endian RAM and the XDP backend for complete requests. |
| [ebpf-environment.sail 1–44](../../model/upstream/ebpf-environment.sail#L1-L44) | [XdpSail.v 153–186](XdpSail.v#L153-L186), [EbpfSail.v 15–41](EbpfSail.v#L15-L41) | Seed memory and register bank. Operand tags now travel in the arriving state. |
| [ebpf-environment.sail 46–66](../../model/upstream/ebpf-environment.sail#L46-L66) | [EbpfSail.v 43–46](EbpfSail.v#L43-L46), [XdpSail.v 65–69](XdpSail.v#L65-L69) | Address sum before truncation and stack initialization. |
| [ebpf-environment.sail 68–105](../../model/upstream/ebpf-environment.sail#L68-L105) | [EbpfSail.v 48–80](EbpfSail.v#L48-L80) | Dirty and width guards, per-object access checks and fault widths. |
| [ebpf-environment.sail 107–116](../../model/upstream/ebpf-environment.sail#L107-L116) | [EbpfSail.v 82–98](EbpfSail.v#L82-L98) | Successful stack write marks bytes in the allowed upper 512 bytes. |
| [ebpf-environment.sail 118–132](../../model/upstream/ebpf-environment.sail#L118-L132) | [EbpfSail.v 100–102](EbpfSail.v#L100-L102), [EbpfSail.v 422–429](EbpfSail.v#L422-L429), [XdpSail.v 182–186](XdpSail.v#L182-L186) | Lookup pointer, hit flag and correspondence to helper completion. |
| [ebpf-adapter.sail 1–17](../../model/upstream/ebpf-adapter.sail#L1-L17) | [EbpfSail.v 27–41](EbpfSail.v#L27-L41), [EbpfSail.v 223–229](EbpfSail.v#L223-L229) | Byte PC to slot PC and back, save indices 0 through 10. |
| [ebpf-adapter.sail 19–34](../../model/upstream/ebpf-adapter.sail#L19-L34) | [EbpfSail.v 119–177](EbpfSail.v#L119-L177), [EbpfSail.v 309–325](EbpfSail.v#L309-L325) | Wide operand formation and map-handle guard on a decoded LDDW. |
| [ebpf-adapter.sail 36–46](../../model/upstream/ebpf-adapter.sail#L36-L46) | [EbpfSail.v 272–307](EbpfSail.v#L272-L307), [EbpfSail.v 394–404](EbpfSail.v#L394-L404) | Static helper ID, argument validity, call boundary, key witness, r0 and dirty mask. |
| [ebpf-adapter.sail 48–59](../../model/upstream/ebpf-adapter.sail#L48-L59) | [EbpfSail.v 309–350](EbpfSail.v#L309-L350), [EbpfSail.v 414–420](EbpfSail.v#L414-L420) | Retirement, calls, dirty exit rejection and low 32-bit action. |
| [ebpf-adapter.sail 61–67](../../model/upstream/ebpf-adapter.sail#L61-L67) | [EbpfSail.v 37–41](EbpfSail.v#L37-L41), [SailArchBridge.v 93–107](SailArchBridge.v#L93-L107) | Entry alignment, ISA, initial dirty mask, context and stack bindings. |
| [ebpf-adapter.sail 69–88](../../model/upstream/ebpf-adapter.sail#L69-L88) | [EbpfSail.v 244–267](EbpfSail.v#L244-L267), [EbpfSail.v 309–358](EbpfSail.v#L309-L358) | Execution with fresh redirect flag, dirty checks and status dispatch. |
| [ebpf-adapter.sail 90–129](../../model/upstream/ebpf-adapter.sail#L90-L129) | [EbpfSail.v 9–12](EbpfSail.v#L9-L12), [EbpfSail.v 104–211](EbpfSail.v#L104-L211) | Widths, selectors, wide fallthrough and decoded transfer/observation roles. |
| [ebpf-bridge.sail 1–15](../../model/upstream/ebpf-bridge.sail#L1-L15) | [EbpfSail.v 15–41](EbpfSail.v#L15-L41), [EbpfSail.v 119–124](EbpfSail.v#L119-L124), [EbpfSail.v 272–307](EbpfSail.v#L272-L307) | Registers, object and map binding, call and helper signals. |
| [ebpf-bridge.sail 17–20](../../model/upstream/ebpf-bridge.sail#L17-L20) | [EbpfSail.v 43–46](EbpfSail.v#L43-L46), [EbpfSail.v 244–252](EbpfSail.v#L244-L252), [EbpfSail.v 381–388](EbpfSail.v#L381-L388) | Dirty read and signed address sum checks. |

## Boundary of the translation

[The rebuilds](../../model/upstream/README.md) use
[ebpf-bridge.sail](../../model/upstream/ebpf-bridge.sail) and
[rv32-bridge.sail](../../model/upstream/rv32-bridge.sail). The bridges expose
the instruction ABI. Rust resolves objects, keys, helpers and memory effects
at arrival. [ebpf-environment.sail](../../model/upstream/ebpf-environment.sail)
and [xdp-environment.sail](../../model/upstream/xdp-environment.sail) are
legacy inputs outside both rebuilds. Their checked operations and the
256-iteration [hash loop](../../model/upstream/xdp-hash.sail) guide the
handwritten environment here. The source map records which behaviors were
modeled. The file pins detect drift. Neither establishes a simulation.

The [RV32 profile](../../model/upstream/rv32-xdp.json) sets 16 PMP entries
and a first PMA region covering `[0, 2^32)`. The
[Jib zero-count branch](../../model/rv32-xdp.ir#L38545-L38559) permits
all privilege modes. Replacing a nonzero count needs the Stage 1 disabled
guard. The example hardware rejects misalignment. The low-level callbacks
accept explicit fragment schedules. The scalar decoder fixes one complete
data callback and fetches the instruction in halfwords.

The proofs cover a Route B handwritten ISA subset. An official Sail Coq
export, complete ISA semantics, loader and relocation correctness, privileged
traps, timers, and correspondence to the full upstream execution loops are
outside the result. Canonicalization, byte layout, relocation sites, hardware
and the register convention belong to the fixed artifact. Determinism for
equal raw slots does not certify those choices against an ELF or source tree.

For real artifacts, pin the source, build inputs and image manifest and
establish instruction and event provenance independently. Relate the
[eBPF](../../model/rebuild-ebpf-xdp.sh) and
[RV32](../../model/rebuild-rv32-xdp.sh) builds to these decoders, bitvectors,
registers, callback schedules and ordered effects. The Rust and `isla-lib`
execution paths, the answers used from Z3, and the actual extractor's
`faithful` edge and coverage obligations still need evidence. See the
[joint checks](../end-to-end/README.md) for the precise comparison claims.
