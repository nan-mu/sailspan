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
When the model selects storage during the step, the selector is absent.
The graph builder consumes the same fields in both cases. Conditional guards,
committed updates and actual accesses come from `xdp_step`.

## Shared map membership

Both adapters include the same [hash lookup](xdp-hash.sail). The
[source staging step](stage-environment.py) expands that single include
before Sail runs so that source file numbering stays stable in both IRs.
A hit requires the presence bit and a matching 32-bit key. A separate
found bit distinguishes a hit in slot zero from a miss. Live keys must
be distinct. At most one slot contributes to the bitwise OR of the
masked eight-bit indices. The resulting pointer uses that adapter's
bound value base and an eight-byte stride. A slot is local to one
layout. The observable identity uses the map and business key.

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
[The patch](ebpf-project.patch) adds the [XDP environment](ebpf-environment.sail)
and [entry adapter](ebpf-adapter.sail). The adapter passes both LDDW slots
to the upstream decoder. Sail checks each request's address, permissions,
kind and width. [Isla memory callbacks](../../src/model/memory.rs) bind
the actual primitive results to the incoming object versions. Atomic and
probe accesses are unsupported.

For a lookup, the environment checks the map and the key pointer. A
successful key read supplies the logical argument before the membership
decision. A failed call can still have an observed request. The original
frame and trace carry register, object and spill dependencies as execution
progresses.

## RV32IMC

[The build script](../rebuild-rv32-xdp.sh) verifies the source archive of
[61a273b](https://github.com/riscv/sail-riscv/tree/61a273bd1b25a4ffd70fa6ada5918ded0b101127).
Its optional argument is a path to that exact archive. The build uses
[the XDP profile](rv32-xdp.json), [platform patch](rv32-platform.patch),
[RAM binding](rv32-memory.sail), [entry adapter](rv32-adapter.sail) and
[XDP environment](xdp-environment.sail).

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
