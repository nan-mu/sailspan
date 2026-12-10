# Typed eBPF XDP acceptance

[Taskbook at the reviewed revision](https://gitea.nas.nan-mu.cc/mcp/sailspan/src/commit/73c2464e6662812671611fd43dc6151005c3f40a/taskbook.md)

## Objects and execution

The Linux verifier tracks register provenance and fixed and variable offsets along each reachable path. K2 separates address spaces and abstracts map entries by key. Sailspan uses the same distinction between unrelated storage objects. Its Sail instruction still performs the load or store on the incoming machine state. The Rust decoder records the access direction, width, base register and immediate displacement. The reaching register state selects the object, and Sail computes the effective address, runs the bounds checks and emits the native offset and value. A single instruction can select different objects on different arrivals. The [BPF verifier documentation](https://docs.kernel.org/bpf/verifier.html) and [K2 §4.2, §4.3 and Appendix E](https://conferences.sigcomm.org/sigcomm/2021/files/papers/3452296.3472929.pdf) describe the corresponding abstractions.

Packet and stack objects use base-relative byte offsets. Context bytes and the data and data-end pointer fields retain their separate meanings. A map value access retains the native key from the reaching lookup and the effective byte offset within that value. The actual Sail lookup searches the modeled backing storage at execution time and leaves the hit and miss predicates in the native trace. The access rule contains no entry count, slot enumeration, selected byte expression or solver query. A fixed packet displacement identifies the byte positions even when all bytes at those positions are symbolic. A variable displacement keeps the native arithmetic and low-level bounds predicates.

## Input correspondence and proof scope

The typed and original Sail executions use the same linked words, entry, bounds, layout, pins and original symbolic leaves. The original packet length maps to `xdp_len`, with data-end derived by adding the length to the same base. Packet and context byte leaves map to the corresponding indices in `xdp_packet` and the modeled extra context vector. Initial map value leaves map by slot and width, with four-byte values zero-extended into eight-byte storage. Hash-map key and presence leaves map by slot. Array keys and presences are determined by the array contract. Parameter-register leaves, if supplied, retain the same names and zero-extensions. A pinned leaf substitutes the same literal in both executions. Stack, other initialized registers and ELF relocation values are shared constants.

A stepwise equivalence argument uses the shared layout and initialized, live pointers for the supported instructions. For the typed 512-byte stack the correspondence is restricted to that frame. Regions must be disjoint, and the 32-bit context pointer representation must not wrap. A map access must originate in a successful lookup and stay within the selected value. Present hash keys are unique. Under these premises the native offset and object select the same backing bytes as the effective address, preserve the relevant bounds conditions and update the same observable state. The differential tests check specific linked objects under their stated input constraints.

## Reproduction

Run `LIBRARY_PATH=/opt/homebrew/lib cargo test --locked --offline whole_model::ebpf::tests --lib`. The four tests exercise these cases.

- The same one-byte store at linked PC 80 reaches stack offset −1 and packet offset 0 under complementary predicates.
- A real load from `packet[8 + (packet[0] & 1)]` retains the symbolic index and both reachable bytes. The test also checks that the wrong byte can disagree on a feasible input.
- A linked hash lookup at PC 72 receives a four-byte symbolic key from a fixed packet slice. The value access at PC 88 retains this key. Both hit and miss are feasible.
- The three XPost v0.1.3 ELFs in `tests/fixtures/xdp/v0.1.3` execute under shared 82-byte packet constraints. The comparator checks the original Sail observations and committed state. The typed access records expose 12, 19 and 19 packet stores for `just_tx`, `case_mark` and `case_swap` respectively, and retain the applicable lookup, map value and packet data dependencies.

Rebuild the typed IR with `./model/rebuild-ebpf-xdp.sh` using Sail 0.20.3-r1 and upstream revision `767a79b954aeec91464303220a65f92008cbdb8f`. The resulting SHA-256 is `76cd49483685384b4298fab10f21dcfa297b7a049efd81413f37138f2bbad997`.

The standalone typed execution test establishes the two live access bindings. The corresponding source and migration instance test belongs to the PR6 machine-code entry point.
