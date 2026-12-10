# Standalone XDP inference acceptance

[Taskbook](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/73c2464e6662812671611fd43dc6151005c3f40a/taskbook.md) · [Decisions](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/73c2464e6662812671611fd43dc6151005c3f40a/decisions.md) · [Typed eBPF model](finish-pr7.md)

## Construction and consumption

`whole_model::inference::analyze_xdp` takes a linked eBPF ELF object, analysis limits and optional input pins. It derives the map contract and relocation bindings from the object and executes `model/ebpf-typed-xdp.ir` in Isla. The same entry produces the static graph and the forward forest used by the observation queries.

| Object | Construction and consumer | Invariant |
| --- | --- | --- |
| Source and instance | `SourceGraph::build` groups nonoverlapping linked `SailInstruction` sequences. A `Source` has one instruction fragment, a shared typed `SailInterface`, and all exits. `Evaluator::node_steps` runs the fragment through the interface's `xdp_step`. `Instance` retains the source address, its arrival's relations and its predecessor. | All outcomes of one arrival share one input relation. Reaching the same source by distinct edge histories creates separate instances, even when they end with equal machine values. |
| Local input, local output, I / O / P | `InputRelation::bind` binds I and the native symbol map to the incoming checkpoint. `OutputRelation::compose` takes the actual Isla trace suffix. It extracts O from newly defined native symbols used by the outgoing state or effects and recursively unfolds their Isla definitions to build P. Guards, native definitions and state updates remain available. | Each P expression has free symbols in I. Literals stay in the state or event fields. A trace with an incompatible prefix cannot be composed. |
| Mapping and global relations | `OutputRelation::compose` extends the bound native-to-global map, installs outgoing values over the input state and retains the actual extended solver checkpoint. `Entities::install` uses the composed state, including the helper's register invalidation mask, pointer provenance and checkpoint as the entry for the next real Sail evaluation. | An unchanged entity retains its previous value and definition. The shared original input map retains the first packet, length and map leaves. A shared native trace prefix keeps its symbol identity, and unrelated scopes can distinguish equal raw symbol numbers. |
| Migrations and source graph | `SourceGraph::build` makes predecessors, static candidate locations and reverse task slices from linked instructions. `evaluate` consumes these slices and runs a jump through `Evaluator::instruction_step` with its own input and output relation. The matching `Incoming` carries that evaluated edge and its effects into the target arrival. | Reverse reachability keeps back edges. Feasibility comes from the real Isla path and Z3 with the bound source relation. An unresolved exit retains the state and provenance of completed instructions along with its checkpoint and reason. |
| Forest and observation trees | Local evaluation captures state, provenance and checkpoint as each instruction emits native events. `Forest::query_where` selects and deduplicates occurrence references in the existing forest. `Forest::history` follows predecessors and stops the event list at the requested occurrence. | A shared observation prefix has one occurrence identity across its later outcomes. Separate arrivals and repeated loop events stay distinct. Each tree holds references, and the referenced forest instances keep their successors. |

## Machine-code checks

Run `LIBRARY_PATH=/opt/homebrew/lib cargo test --locked --offline inference::tests --lib` and `LIBRARY_PATH=/opt/homebrew/lib cargo test --locked --offline`. The synthetic cases in [inference/tests.rs](../src/whole_model/inference/tests.rs) build ELF objects and use the same public analysis entry as the release objects. All PCs below are linked byte addresses.

| Case | Observable and relational checks |
| --- | --- |
| Same store, different arrived pointer | The one-byte store at PC 80 writes stack −1 when original `packet_0` is zero and packet +0 otherwise. The source is shared. The solver proves both predicates, the two input and migration histories remain recoverable, and querying packet writes selects only the packet arrival. |
| Same values, distinct migrations | The conditional instruction at PC 48 has offset zero. Both arms reach PC 56, which sets the same register value, and both reach the common EXIT at PC 64. Separate incoming edges and complementary predicates survive equal outgoing state. |
| Loop and exit | PC 64 checks the loop condition, PC 72 writes a byte, PC 80 increments the counter and PC 88 jumps back. The low two bits of byte zero give 0–3 write occurrences before the common EXIT at PC 112. The assertions cover repeated histories, order, shared predecessors and the condition retained at a budget of 12 steps. |
| Symbolic displacement | At PC 64 the load uses `packet[8 + (packet[0] & 1)]`. Z3 checks the relation to the original bytes 0, 8 and 9 at length 16. The EXIT checkpoint proves equivalence between the native symbol and its unfolded P and retains the load's original symbol binding. The same code at length 9 can exit before the read. |
| Helper and later instruction in one source | Helper PC 72 consumes the four-byte little-endian key from the packet. Its observation precedes PC 80 changing `r8` to 41 in the same source, and the later map read at PC 96 keeps the key. Hit and miss have independent outcomes. The helper event snapshot preserves the earlier register state and the outgoing `ebpf_dirty_gprs` value `0x003e` is inherited by the successor. |
| One prefix, two outcomes | A store at PC 48 sets packet byte zero to `0x33` before helper PC 80. Both helper outcomes retain the same store reference and its original relation also survives in both return histories. The key sees the changed byte. The earlier observation checkpoint excludes symbols and predicates created by the helper. |
| Step budget inside a source | A seven-step budget stops the preceding machine at PC 56. The pending condition shares the instance output relation, including the PC and the byte `0x33` stored at PC 48. |
| XPost v0.1.3 ELFs | With the supplied 82-byte packet constraints, the three objects each have one feasible XDP_TX return. `just_tx`, `case_mark` and `case_swap` produce 12, 19 and 19 packet writes respectively. `just_tx` also retains its helper, lookup, map read and map write in order. |

The release objects are versioned under [tests/fixtures/xdp/v0.1.3](../tests/fixtures/xdp/v0.1.3). SHA-256 values are recorded below for independent replay.

| ELF | SHA-256 |
| --- | --- |
| `just_tx/objects/just_tx_bpf.o` | `4215e30526d39f83595c7d2a93c661cd759017fd79d3c0278e23f28396a1b678` |
| `case_mark/objects/case_mark_bpf.o` | `c5221fd76485efd93fe716b764f47c06d10bb3ef2225bbce8a27be40c73c2089` |
| `case_swap/objects/case_swap_bpf.o` | `767ac03cf52895999c771e58d3a0e481f48cbaaba0d687da1e9df809f44a6544` |

The taskbook defers independent formal proof, internal eBPF calls, RV32 and the 39 cross-architecture cases. The specified proof premises for the typed model are recorded in [the PR7 acceptance record](finish-pr7.md).
