# Sail platform semantics in Rocq 9.2

[The bridge](SailArchBridge.v#L16-L115) instantiates stage 1's
[`SailArch`](../stage1/SailStep.v#L116-L139) twice. Each input binds an immutable
decoded image and platform configuration, an entry PC, a register bank and memory.
The PC selects the instruction. The only step choice is `tt`. The adapters compute
the next state and ordered markers. A site records PC, ordinal and event kind.
Provenance retains the ISA, PC, word and extra word or width.

Status 0 retires, 1 finishes, and 4 and 10 report packet and uninitialized-stack
faults with their offsets and widths. Other stops become `StepUnsupported`.
That constructor has no history field. Raw adapter traces retain rejected calls
at the request boundary where available. Both instances preserve the full
configuration, including the PMP count and the bound map handle.

## Checks

Run from the repository root with Rocq 9.2 and Stdlib on the path or set
`ROCQ_BIN` to the absolute path of the Rocq executable.

```sh
cargo test --locked --test sail_model_proofs
./proof/sail-model/check.sh
cargo test --locked --test sail_model_proofs -- --ignored
```

The first command only needs Rust. It checks the nine SHA-256 pins, the model
contract and relevant constants. The ignored test runs the shell checker.
The checker copies the sources into a fresh temporary directory, compiles both
libraries, enumerates proofs and definitions from Rocq's `.glob` files, and
checks each `Print Assumptions` result. It also runs stage 1's curated audit
and `rocq check -silent`. A new source file must appear in the compilation order.

## What is proved

- [Hash lookup](SailArchBridge.v#L119-L251) relates the actual 256-iteration
  masked OR to the sequential lookup and [Rust reduction](../stage1/HashLookup.v#L355-L454).
  It requires 32-bit keys, ownership of live keys, at most 256 entries, a sound
  candidate filter and a non-wrapping value range. Slot zero is a valid hit.
  A miss yields zero and `AccessNone`. Membership never inspects value bytes.
  A distinct, earlier read may legitimately obtain the query key from a live
  value, as [this example](SailArchBridge.v#L666-L674) demonstrates.
- [Byte and slot round trips](XdpSail.v#L423-L503) cover unaligned little-endian
  packing, partial slot replacement and the two 32-bit context fields. The
  [flat RAM theorem](Rv32Sail.v#L426-L449) uses stage 1's store encoder.
- [RV32 refinement](SailArchBridge.v#L254-L460) uses
  [`Rv32Reductions`](../stage1/Rv32Reductions.v#L435-L699) and the actual
  [`RouteBBridge.request_post`](../stage1/RouteBBridge.v#L340-L347).
  It compares registers until abort. After abort the raw reduction can still
  change scratch bits, while the RAM callbacks reject later fragments. Both
  keep the unsupported kind and preserve memory. A fresh `begin_request` starts
  another transaction. [The store theorem](SailArchBridge.v#L713-L725)
  connects the fragment schedule used by the adapter to the fast end result
  and the checked XDP write.
- [Executable histories](SailArchBridge.v#L485-L620) prove `O_P` from legal
  inputs for eBPF stack key → hash slot zero → map read → exit, RV32 context
  read → packet read/write → sentinel return, and an eBPF packet fault.

## Source map

Ranges are inclusive at the versions pinned in
[the Rust test](../../tests/sail_model_proofs.rs). The mapping describes a
manual translation. The kernel verifies the Rocq terms. Correspondence from
the original Sail syntax remains a review obligation.

| Sail source | Rocq implementation and proofs | Behavior |
| --- | --- | --- |
| [xdp-decode.sail 1–20](../../model/upstream/xdp-decode.sail#L1-L20) | [XdpSail.v 28–34](XdpSail.v#L28-L34) | Tagged shape, next and destination PCs, flow, role, default selector 255. |
| [xdp-hash.sail 1–13](../../model/upstream/xdp-hash.sail#L1-L13) | [XdpSail.v 66–90](XdpSail.v#L66-L90), [XdpSail.v 98–143](XdpSail.v#L98-L143) | 256 guarded iterations, XOR and two's-complement zero test, masked OR and found bit. |
| [xdp-hash.sail 14–16](../../model/upstream/xdp-hash.sail#L14-L16) | [XdpSail.v 92–96](XdpSail.v#L92-L96), [SailArchBridge.v 169–232](SailArchBridge.v#L169-L232) | Eight-byte stride on a hit and null on a miss. |
| [xdp-environment.sail 1–55](../../model/upstream/xdp-environment.sail#L1-L55) | [XdpSail.v 9–17](XdpSail.v#L9-L17), [XdpSail.v 147–180](XdpSail.v#L147-L180), [XdpSail.v 205–215](XdpSail.v#L205-L215) | Bit widths, layout, backing vectors, map state, event and call fields. |
| [xdp-environment.sail 56–67](../../model/upstream/xdp-environment.sail#L56-L67) | [XdpSail.v 217–230](XdpSail.v#L217-L230), [XdpSail.v 395–411](XdpSail.v#L395-L411) | Emit, status, live fault fields and unsupported result. |
| [xdp-environment.sail 69–81](../../model/upstream/xdp-environment.sail#L69-L81) | [XdpSail.v 56–63](XdpSail.v#L56-L63) | Initialization bitmap over the 1024-byte backing store. |
| [xdp-environment.sail 83–107](../../model/upstream/xdp-environment.sail#L83-L107) | [XdpSail.v 43–54](XdpSail.v#L43-L54), [XdpSail.v 232–238](XdpSail.v#L232-L238), [XdpSail.v 291–303](XdpSail.v#L291-L303) | Ordered dispatch, both packet bounds, little-endian read and write. |
| [xdp-environment.sail 108–132](../../model/upstream/xdp-environment.sail#L108-L132) | [XdpSail.v 240–254](XdpSail.v#L240-L254), [XdpSail.v 485–503](XdpSail.v#L485-L503) | Context data and end pointers, partial reads, protected writes. |
| [xdp-environment.sail 133–162](../../model/upstream/xdp-environment.sail#L133-L162) | [XdpSail.v 256–263](XdpSail.v#L256-L263), [XdpSail.v 297–303](XdpSail.v#L297-L303) | Stack offsets relative to the top, initialization and read-only storage. |
| [xdp-environment.sail 163–196](../../model/upstream/xdp-environment.sail#L163-L196) | [XdpSail.v 265–303](XdpSail.v#L265-L303), [XdpSail.v 460–480](XdpSail.v#L460-L480) | Bound slots, per-value bounds, byte replacement, map ID and business key. |
| [xdp-environment.sail 198–208](../../model/upstream/xdp-environment.sail#L198-L208) | [XdpSail.v 320–327](XdpSail.v#L320-L327) | A live key source must still denote the latest present slot. |
| [xdp-environment.sail 210–252](../../model/upstream/xdp-environment.sail#L210-L252) | [XdpSail.v 331–351](XdpSail.v#L331-L351), [XdpSail.v 364–370](XdpSail.v#L364-L370) | Handle and frame validation, stack/packet/rodata/live-value key sources and failed reads. |
| [xdp-environment.sail 253–265](../../model/upstream/xdp-environment.sail#L253-L265) | [XdpSail.v 176–180](XdpSail.v#L176-L180), [XdpSail.v 353–362](XdpSail.v#L353-L362) | Array or hash selection, last pointer and key, result marker. |
| [xdp-environment.sail 267–289](../../model/upstream/xdp-environment.sail#L267-L289) | [XdpSail.v 350–376](XdpSail.v#L350-L376) | Frame guard, request, key dependency, helper ID 1 and acknowledgement. |
| [xdp-environment.sail 291–295](../../model/upstream/xdp-environment.sail#L291-L295) | [XdpSail.v 217–230](XdpSail.v#L217-L230), [XdpSail.v 346–351](XdpSail.v#L346-L351) | Fresh per-step projection with quiet event registers and no pending fault. |
| [rv32-memory.sail 1–19](../../model/upstream/rv32-memory.sail#L1-L19) | [Rv32Sail.v 11–16](Rv32Sail.v#L11-L16), [Rv32Sail.v 72](Rv32Sail.v#L72), [Rv32Sail.v 226–230](Rv32Sail.v#L226-L230) | Window, port, latched request fields, data-seen and invalidation. |
| [rv32-memory.sail 21–33](../../model/upstream/rv32-memory.sail#L21-L33) | [Rv32Sail.v 17–21](Rv32Sail.v#L17-L21), [Rv32Sail.v 122–128](Rv32Sail.v#L122-L128) | Begin, width and kind guards, second data request rejection. |
| [rv32-memory.sail 35–50](../../model/upstream/rv32-memory.sail#L35-L50) | [Rv32Sail.v 23–37](Rv32Sail.v#L23-L37) | Modulo-64 offset, byte mask, disjoint fragments and insertion. |
| [rv32-memory.sail 52–67](../../model/upstream/rv32-memory.sail#L52-L67) | [Rv32Sail.v 39–70](Rv32Sail.v#L39-L70), [SailArchBridge.v 418–460](SailArchBridge.v#L418-L460) | Expected word and mask checks, truncated commit, memory preservation. |
| [rv32-memory.sail 69–104](../../model/upstream/rv32-memory.sail#L69-L104) | [Rv32Sail.v 73–91](Rv32Sail.v#L73-L91), [Rv32Sail.v 112–120](Rv32Sail.v#L112-L120), [Rv32Sail.v 409–424](Rv32Sail.v#L409-L424) | Fetch window, first whole load, subsequent slices. |
| [rv32-memory.sail 106–120](../../model/upstream/rv32-memory.sail#L106-L120) | [Rv32Sail.v 93–108](Rv32Sail.v#L93-L108), [Rv32Sail.v 172–176](Rv32Sail.v#L172-L176), [Rv32Sail.v 194–208](Rv32Sail.v#L194-L208) | Plain store callback, little-endian pieces and commit. |
| [rv32-memory.sail 122–154](../../model/upstream/rv32-memory.sail#L122-L154) | [Rv32Sail.v 213–224](Rv32Sail.v#L213-L224), [Rv32Sail.v 362–389](Rv32Sail.v#L362-L389) | Dirty reads, register writes, link flag and scratch copy propagation. |
| [rv32-adapter.sail 1–29](../../model/upstream/rv32-adapter.sail#L1-L29) | [Rv32Sail.v 226–230](Rv32Sail.v#L226-L230), [Rv32Sail.v 245–252](Rv32Sail.v#L245-L252), [Rv32Sail.v 277–281](Rv32Sail.v#L277-L281) | Frame state, initialization guard, 32-bit registers and retirement counter. |
| [rv32-adapter.sail 31–58](../../model/upstream/rv32-adapter.sail#L31-L58) | [Rv32Sail.v 283–304](Rv32Sail.v#L283-L304) | JIT and ordinary frames, alignment, helper arguments, result, clobbers and return PC. |
| [rv32-adapter.sail 60–80](../../model/upstream/rv32-adapter.sail#L60-L80) | [Rv32Sail.v 178–189](Rv32Sail.v#L178-L189), [Rv32Sail.v 333–405](Rv32Sail.v#L333-L405) | Fetch validation, per-step resets, supported decoded effects and refusal. |
| [rv32-adapter.sail 81–112](../../model/upstream/rv32-adapter.sail#L81-L112) | [Rv32Sail.v 306–328](Rv32Sail.v#L306-L328) | Link and redirect, one-step token, sentinel exit and frame tracking. |
| [rv32-adapter.sail 114–125](../../model/upstream/rv32-adapter.sail#L114-L125) | [Rv32Sail.v 258–270](Rv32Sail.v#L258-L270) | Direct and indirect link classifications. |
| [rv32-adapter.sail 126–178](../../model/upstream/rv32-adapter.sail#L126-L178) | [Rv32Sail.v 235–275](Rv32Sail.v#L235-L275) | Shapes for normalized decoded constructors including compressed byte displacements. |
| [rv32-bridge.sail 1–15](../../model/upstream/rv32-bridge.sail#L1-L15) | [Rv32Sail.v 226–252](Rv32Sail.v#L226-L252), [Rv32Sail.v 288–304](Rv32Sail.v#L288-L304), [XdpSail.v 395–411](XdpSail.v#L395-L411) | PC, register, call, return and status signals. |
| [rv32-bridge.sail 17–20](../../model/upstream/rv32-bridge.sail#L17-L20) | [Rv32Sail.v 51–70](Rv32Sail.v#L51-L70), [Rv32Sail.v 191–208](Rv32Sail.v#L191-L208), [Rv32Sail.v 426–449](Rv32Sail.v#L426-L449) | Flat little-endian RAM and the XDP backend for complete requests. |
| [ebpf-environment.sail 1–44](../../model/upstream/ebpf-environment.sail#L1-L44) | [XdpSail.v 147–180](XdpSail.v#L147-L180), [EbpfSail.v 16–38](EbpfSail.v#L16-L38) | Seed memory, operand authority, pointer binding and register bank. |
| [ebpf-environment.sail 46–66](../../model/upstream/ebpf-environment.sail#L46-L66) | [EbpfSail.v 40–42](EbpfSail.v#L40-L42), [XdpSail.v 59–63](XdpSail.v#L59-L63) | Address sum before truncation and stack initialization. |
| [ebpf-environment.sail 68–105](../../model/upstream/ebpf-environment.sail#L68-L105) | [EbpfSail.v 45–77](EbpfSail.v#L45-L77) | Dirty and width guards, per-object access checks and fault widths. |
| [ebpf-environment.sail 107–116](../../model/upstream/ebpf-environment.sail#L107-L116) | [EbpfSail.v 79–95](EbpfSail.v#L79-L95) | Successful stack write marks bytes in the allowed upper 512 bytes. |
| [ebpf-environment.sail 118–132](../../model/upstream/ebpf-environment.sail#L118-L132) | [EbpfSail.v 97–99](EbpfSail.v#L97-L99), [EbpfSail.v 303–310](EbpfSail.v#L303-L310), [XdpSail.v 176–180](XdpSail.v#L176-L180) | Lookup pointer, hit flag and correspondence to helper completion. |
| [ebpf-adapter.sail 1–17](../../model/upstream/ebpf-adapter.sail#L1-L17) | [EbpfSail.v 27–38](EbpfSail.v#L27-L38), [EbpfSail.v 162–167](EbpfSail.v#L162-L167) | Byte PC to slot PC and back, save indices 0 through 10. |
| [ebpf-adapter.sail 19–34](../../model/upstream/ebpf-adapter.sail#L19-L34) | [EbpfSail.v 116–127](EbpfSail.v#L116-L127), [EbpfSail.v 215–227](EbpfSail.v#L215-L227) | Wide operand formation and map-handle guard on a decoded LDDW. |
| [ebpf-adapter.sail 36–46](../../model/upstream/ebpf-adapter.sail#L36-L46) | [EbpfSail.v 196–213](EbpfSail.v#L196-L213), [EbpfSail.v 277–287](EbpfSail.v#L277-L287) | Static helper ID, argument validity, call boundary, key witness, r0 and dirty mask. |
| [ebpf-adapter.sail 48–59](../../model/upstream/ebpf-adapter.sail#L48-L59) | [EbpfSail.v 215–248](EbpfSail.v#L215-L248), [EbpfSail.v 297–301](EbpfSail.v#L297-L301) | Retirement, calls, dirty exit rejection and low 32-bit action. |
| [ebpf-adapter.sail 61–67](../../model/upstream/ebpf-adapter.sail#L61-L67) | [EbpfSail.v 37–38](EbpfSail.v#L37-L38), [SailArchBridge.v 59–67](SailArchBridge.v#L59-L67) | Entry alignment, ISA, initial dirty mask, context and stack bindings. |
| [ebpf-adapter.sail 69–88](../../model/upstream/ebpf-adapter.sail#L69-L88) | [EbpfSail.v 169–191](EbpfSail.v#L169-L191), [EbpfSail.v 215–258](EbpfSail.v#L215-L258) | Execution with fresh redirect flag, dirty checks and status dispatch. |
| [ebpf-adapter.sail 90–129](../../model/upstream/ebpf-adapter.sail#L90-L129) | [EbpfSail.v 10–12](EbpfSail.v#L10-L12), [EbpfSail.v 101–150](EbpfSail.v#L101-L150) | Widths, selectors, wide fallthrough and decoded transfer/observation roles. |
| [ebpf-bridge.sail 1–15](../../model/upstream/ebpf-bridge.sail#L1-L15) | [EbpfSail.v 16–38](EbpfSail.v#L16-L38), [EbpfSail.v 116–121](EbpfSail.v#L116-L121), [EbpfSail.v 196–213](EbpfSail.v#L196-L213) | Registers, object and map binding, call and helper signals. |
| [ebpf-bridge.sail 17–20](../../model/upstream/ebpf-bridge.sail#L17-L20) | [EbpfSail.v 40–42](EbpfSail.v#L40-L42), [EbpfSail.v 169–176](EbpfSail.v#L169-L176), [EbpfSail.v 264–271](EbpfSail.v#L264-L271) | Dirty read and signed address sum checks. |

## Boundary of the translation

The [upstream build notes](../../model/upstream/README.md#L90-L98) identify
both environment files as legacy inputs. The current images use the ABI
bridges and Rust arrival binding. Here the checked environment supplies the
flat memory and helper effects. Registers such as the two observation slots
are projected onto the values live within a step. The marker history keeps
the request and key source when a later acknowledgement clears an event.
A successful map write changes only value bytes. The five action names
in [XdpSail.v](XdpSail.v#L19-L25) are conventional labels. Both adapters
preserve the low 32 bits even for an unrecognized action.

PMP, PMA and alignment come from the imported RISC-V model. The
[profile](../../model/upstream/rv32-xdp.json#L128-L197) sets **16** PMP
entries and a first PMA region covering `[0, 2^32)`. The
[Jib zero-count branch](../../model/rv32-xdp.ir#L38545-L38559) permits all
privileges. Replacing a nonzero count requires the stage-1 disabled guard.
[Alignment](Rv32Sail.v#L138-L168) returns `MagOk CannotSplit 0` for aligned
accesses and takes the upstream misaligned policy as input. The example
hardware rejects misalignment. A schedule supplies the actual offsets and
widths of RAM callbacks. The proofs check their coverage and effects.

The inputs still supply decoded constructors, canonicalization and relocation
facts, typed operand authority, and physical callback schedules. These are
trusted inputs. The model executes the represented operations, with unsupported
results for missing or unmodeled instructions. It does not implement full
RV32I+M+C or eBPF binary decoding, privileged traps, timers, the complete
`try_step` or `execute` bodies, or prove loader, Jib, Isla, Rust arrival or
machine/source correspondence. In particular, line coverage of an adapter
does not establish that a word decodes to its supplied tag.

For a generated front end, use the pinned projects and patches in
[the eBPF](../../model/rebuild-ebpf-xdp.sh) and
[RV32](../../model/rebuild-rv32-xdp.sh) rebuild scripts with the Sail Coq
backend. Relate its bitvectors, register file, exceptions and memory effects
to these states. Prove decoder agreement for the supplied tags, then a
one-step simulation preserving ordered markers, faults, refusal and immutable
bindings. Those proofs would discharge the outstanding source and execution
assumptions before lifting the result to finite histories.
