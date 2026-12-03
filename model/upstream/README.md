# Upstream eBPF XDP model

`../rebuild-ebpf-xdp.sh` archives the `model` tree at sail-ebpf commit
`767a79b954aeec91464303220a65f92008cbdb8f`. It compiles the archived
project using Sail and isla-sail 0.20.3-r1. An optional path to a Git
checkout supplies the same tree offline. The runtime uses isla-lib
`e9b5d945394277656593a0d429466d7fa0a2b4b3`.

The [project patch](ebpf-project.patch) adds the shared XDP environment
and eBPF adapter as project modules. The build replaces only the upstream
[memory interface](https://github.com/OpenSourceVerif/sail-ebpf/blob/767a79b954aeec91464303220a65f92008cbdb8f/model/mem/mem_interface.sail)
with the XDP memory backend. The backend receives the address, access
kind, width, and value from the upstream instructions. Plain reads
and writes use the shared XDP objects. Atomic and probe accesses are
unresolved. The upstream instruction decoder, register operations,
control transfers, and execution rules compile from the archived files.

The Node executor supplies the two slots of an LDDW together, and
`decode_ldimm64` applies upstream decoding to those words. The actual
slot PC stays in the upstream register during execution. The adapter
converts between that PC and the byte addresses used by Nodes. Static
helper requests carry the five upstream GPRs and the current R10 frame
to shared Sail. Internal calls use the upstream continuation. The
current XDP backing allows the initial frame and one callee frame.

Two clean build probes produced byte-identical Jib after alpha-renaming
compiler-generated formal parameters in their own function scopes.
The normalizer reserves a fresh name prefix and leaves quoted literals,
source locations, and all operations intact.

```sh
./model/rebuild-ebpf-xdp.sh
cargo test --locked --test upstream_xdp
```

The public `verify` tests cover an internal stack round trip,
conditional packet writes and their order, logical packet identity
at different bindings, LDDW and the first map helper call, and
rejection of a mismatched ISA. This is the eBPF entry milestone. The
PR4 model and reports remain the baseline while RV32 and the new
whole-program induction obligations are being prepared.
