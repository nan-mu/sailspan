# Sail adapters

Both builds use Sail and isla-sail 0.20.3-r1. The Rust library pins
isla-lib at `e9b5d945394277656593a0d429466d7fa0a2b4b3`. The scripts
compile in a fresh directory and normalize compiler-generated names.

## Native decoding

Both builds include [the decoder signature and result](xdp-decode.sail).
`xdp_decode` invokes the model's decoder on a concrete fetch candidate.
Its result carries the upstream instruction value, fallthrough address,
transfer kind and target, and the possible observation role. A model can
also supply a selector for an access whose base has typed object bindings.
Physical requests leave that selector absent. The graph builder consumes
the same fields in both cases. The ISA supplies the request and its
instruction guards. The [Rust environment](../../src/whole_model/xdp/runtime.rs)
checks the incoming state and records committed effects at arrival.

## Shared map membership

Both adapters use the [same lookup](../../src/whole_model/xdp/map.rs).
A hash hit requires a live slot with a matching 32-bit key. The search
checks all slots for duplicates. An array hit requires an in-range index.
The returned pointer uses the bound value base and an eight-byte stride.
A slot is local to one layout. Observations identify the map and business key.

The map contract supports one to 256 slots. Inactive slots may contain
arbitrary old keys. Input validation requires a private function from
32-bit business keys to eight-bit slots to assign each live key to its
position. Such a function exists exactly when live keys are distinct.
No value is prescribed for any other key.

The verifier enforces this domain on the shared logical inputs. It can
then project the local witness out of each native prefix when the exact
membership constraint over the original inputs is recognized. A reference
to a projected witness in any other assertion, definition or observation
invalidates the comparison. This separation is necessary when a target
guard is negated. An arbitrary private function can violate its constraint
even on a legal table.

## eBPF

[The build script](../rebuild-ebpf-xdp.sh) archives commit
[767a79b](https://github.com/OpenSourceVerif/sail-ebpf/tree/767a79b954aeec91464303220a65f92008cbdb8f/model).
Its optional argument points to a Git checkout containing that object.
[The patch](ebpf-project.patch) adds the [ABI bridge](ebpf-bridge.sail)
and [entry adapter](ebpf-adapter.sail). The adapter passes both LDDW slots
to the upstream decoder. Sail retains address, width and instruction checks.
Atomic and probe accesses are unsupported. [Flat memory](../../src/model/memory.rs)
retains typed witnesses for data flow and provenance.

The [eBPF binding](../../src/whole_model/ebpf/runtime.rs) translates a helper
call using its ID, map handle, key address and frame top. The four-byte key
read in the ISA trace describes a dependency. The shared environment
validates and consumes the key once before testing membership. A failed
call can still have an observed request.

## RV32IMC

[The build script](../rebuild-rv32-xdp.sh) verifies the source archive of
[61a273b](https://github.com/riscv/sail-riscv/tree/61a273bd1b25a4ffd70fa6ada5918ded0b101127).
Its optional argument is a path to that exact archive. The build uses
[the XDP profile](rv32-xdp.json), [platform patch](rv32-platform.patch),
[RAM binding](rv32-memory.sail), [entry adapter](rv32-adapter.sail) and
[ABI bridge](rv32-bridge.sail). This experimental build keeps the upstream page split, PMP and PMA bodies.
[Guarded Isla calls](../../src/whole_model/rv32/reductions.rs) check
the effective privilege, PMP configuration, physical range or alignment
before taking a shortcut. The page split applies only at the two virtual
memory callers. The PMP count changes only during a proved no-match call
and is restored before returning. The 64-bit PMA search is unchanged.
Set `SAILSPAN_RULE_COUNTS=1` to count distinct evidence events per block.

Upstream `try_step` performs fetch, decode, execution, trap dispatch and
retirement. The RAM binding distinguishes instruction fetch from physical
data accesses and checks the coverage of fragments of an architectural
request. An incomplete write cannot supply a committed observation.
The entry binds a0 to the context and sp to the private stack. A return
uses the link register and the bound sentinel. Dispatcher calls require a
validated target and an actual link edge. A zero-based dispatcher needs
the associated relocation. Reading an invalid caller-saved register
cannot commit a memory access. Copying such a register in an allowed
scratch move propagates the invalidity.

The supported environment tracks the current lookup result and its source
business key. Key reads from a map value require a live binding and the
full four-byte interval within that object. Calls with unresolved arguments,
unsupported effects or ambiguous object ownership remain open obligations.

## Normalization

Both rebuild scripts run `cargo run --bin normalize_upstream -- jib FILE`
to rename generated parameters in place. RV32 first runs the same tool
with `rv32-config FILE` to correct PMA constants.

The legacy environments still include `xdp-hash.sail`. Neither rebuild
script uses them. To expand one for inspection, run
`cargo run --bin normalize_upstream -- stage-environment ebpf-environment.sail /tmp/ebpf.sail`.
Relative input paths for this command resolve under `model/upstream`.
Relative output paths resolve from the caller's working directory.
