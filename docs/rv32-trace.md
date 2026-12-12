# RV32IMC execution histories

[`sailspan::rv32::run`](../src/whole_model/rv32.rs) runs a raw little-endian
image or an XPost image with its layout. It uses the checked-in
[Sail RISC-V model](../model/upstream/README.md#upstream-rv32imc-xdp-model).
The host supplies instruction bytes at the current PC. Each call to
[`xdp_step`](../model/upstream/rv32-adapter.sail) runs upstream `try_step`
and carries the resulting Isla frame and solver constraints to the next PC.

## Try the mixed-width program

Use the [Rust and Z3 prerequisites](../README.md#run-the-t01-checks).
The shell queries below also use `jq`.

```sh
cargo build --locked --release --example rv32_trace
target/release/examples/rv32_trace > trace.json
jq -c '.paths[] | [.steps[].pc]' trace.json
jq -r '.paths[] | .relation | .smtlib, "(assert \(.predicate))", "(check-sat)", "(reset)"' trace.json | z3 -in
```

The [example](../examples/rv32_trace.rs) embeds `c.li a0,3`,
`mul a0,a0,a1`, `beq a0,zero,+6`, `c.addi a0,1` and `c.jr ra`.
Both histories are satisfiable. For `arg_value` (the initial `a1`) equal
to zero, PCs `[0,2,6,12]` return zero. Otherwise PCs `[0,2,6,10,12]`
return `3 * arg_value + 1` modulo 2³². The
[integration test](../tests/rv32.rs) checks these implications with Z3.

The example writes JSON to stdout. Isla may report missing hex parsing
and reservation primitives on stderr during initialization. These paths
use neither facility.

## Run published XPost images

From the repository root, download two [v0.1.3 release assets](https://github.com/nan-mu/libbpf-mcu/releases/tag/v0.1.3)
and verify the archives before extraction. The following commands use
`curl`, `shasum` and `7z`.

```sh
set -e
dir=$(mktemp -d)
url=https://github.com/nan-mu/libbpf-mcu/releases/download/v0.1.3
curl -fL "$url/just_drop.7z" -o "$dir/just_drop.7z"
curl -fL "$url/case_mark.7z" -o "$dir/case_mark.7z"
echo "16e3ddb4b85a19b96c42341a463d632caefac6b93a3c28ff971c623a75244e99  $dir/just_drop.7z" | shasum -a 256 -c -
echo "e1bb6523b9dd15bc414a5e0b8ad1fbe9c800a19e31f8c98154920d6862d93a7c  $dir/case_mark.7z" | shasum -a 256 -c -
cat > "$dir/config.json" <<'EOF'
{
  "binding": {"isa":"rv32", "entry":"0", "ctx_base":196608, "stack_top":262144},
  "limits": {"packet_capacity":1518, "max_steps":768, "max_paths":64}
}
EOF
for program in just_drop case_mark; do
  7z x -o"$dir/$program" "$dir/$program.7z"
  images="$dir/$program/images"
  for mode in llvm-aot jit; do
    out="$dir/$program-$mode.json"
    target/release/examples/rv32_trace "$images/$mode.bin" "$images/$mode.json" "$dir/config.json" > "$out"
    jq -c '[.paths[] | {steps:(.steps | length), outcome}]' "$out"
  done
done
```

With symbolic lengths from 0 through 1518, `just_drop` returns action 1
in nine LLVM AOT steps and 31 JIT steps. The example produces 26 histories
for `case_mark` LLVM AOT and 25 for JIT. Each image has one path returning
action 3 after swapping the first two six-byte addresses. The remaining
paths return action 2.

## Trace a hash lookup

Continue in the same shell with the release's `firewall` program. The
map placeholder lives at a different offset in each image. Read it from
the layout and bind the zero-based helper relocation. Keep the packet,
keys, values and first two presence bits symbolic. The remaining 254
slots are empty in this run.

```sh
curl -fL "$url/firewall.7z" -o "$dir/firewall.7z"
echo "6fad1d8d2373c66b94df606ab17f330dbc4be5a964a56d83573318dc41957069  $dir/firewall.7z" | shasum -a 256 -c -
7z x -o"$dir/firewall" "$dir/firewall.7z"
images="$dir/firewall/images"
for mode in llvm-aot jit; do
  config="$dir/firewall-$mode.config.json"
  jq --slurpfile layout "$images/$mode.json" '
    $layout[0].maps[0] as $m |
    .binding.lookup_target = 0 |
    .binding.map = {handle:$m.offset, symbol:$m.name, values_base:24576} |
    .limits.map = {id:1, kind:"hash", entries:$m.len, value_bytes:4} |
    .pins = (reduce range(2; $m.len) as $i ({}; .["map_present_\($i)"] = 0))
  ' "$dir/config.json" > "$config"
  out="$dir/firewall-$mode.json"
  target/release/examples/rv32_trace "$images/$mode.bin" "$images/$mode.json" "$config" > "$out"
  jq -c '.paths[] | [.outcome.action, [.steps[].access | select(.object == "map_value") | .bytes]]' "$out"
done
```

Each image returns action 2 on four paths and action 1 on one path.
On the hit, LLVM AOT reads and writes a four-byte counter. The JIT uses
four one-byte reads and four one-byte writes. Both histories retain the
helper's four-byte packet key read separately.

## Inputs and results

The command accepts `rv32_trace [IMAGE [LAYOUT|- [CONFIG]]]`. Use `-`
for a raw image when supplying a configuration. The JSON configuration
contains an RV32 `binding`, optional `limits` and optional `pins`.
The entry is a string byte offset. Parameters in `limits.parameters`
give bit widths and `binding.parameter_registers` gives GPR numbers.
A pin such as `"pins":{"packet_length":1,"packet_0":255}` fixes those
logical inputs and retains the equalities in every exported predicate.
Other inputs remain symbolic within the configured domain. A map needs
both a physical binding and a logical map contract. Present hash slots
have distinct keys. See [binding and contract fields](../README.md#verify-a-program-pair).

* `instructions` indexes attempted fetches by runtime byte PC and records
  the file offset, width in bytes and linked instruction word. A branch may
  target the upper halfword of an earlier 32-bit instruction.
* Each path carries its own `relation.smtlib` declarations and definitions.
  Assert `relation.predicate` in that scope before querying terms in the
  path. Use `relation.inputs` for the logical input names and
  `relation.registers` for the final valid GPRs and `PC`. A caller-clobbered
  register is absent until a valid write, including on unresolved prefixes.
* `steps` records the PC, successor expression, Isla fork guards and
  ordered mutable GPR accesses during the instruction. The optional
  `access` is the architectural data request. A faulting request has
  `completed: false`. The separate `helper_read` records the lookup key
  read through the helper ABI. `helper` includes the argument and stack
  snapshot. Bit i of `dirty_gprs` marks register xi invalid after the
  step. The entry mask is zero. Use the preceding mask for instruction
  reads. The optional `helper.invalid_arguments` lists zero-based argument
  slots invalid at the call. Register and snapshot values in invalid slots
  are diagnostic backing bits and carry no ABI guarantee.
  Ordered `observations` use original file offsets and omit
  private stack traffic. Physical accesses remain available on the step.
* `state` projects the final Sail packet length, writable context, map
  slots and changed packet byte terms. An omitted packet offset retains
  its input value. A listed expression may still equal the input on some
  assignments.
* `outcome.kind` is `return`, `fault` or `unresolved`. Inspect the
  returned action or the reason. Unsupported execution, a symbolic next
  PC, a missing fetch or an exhausted budget leaves a prefix with a PC.
  When an instruction fails during execution, `attempt` records the
  observed GPR accesses, guards and any helper request separately. A
  rejected key pointer can have a helper snapshot without a completed read.
  `max_steps` limits instructions per path. If a fork would exceed
  `max_paths`, the prefix before the fork represents all its successors.
  Invalid images, bindings and input domains can fail setup before execution.

Each trace identifies the model, original image and optional layout by
SHA-256. The example reports execution under the specified inputs and
budgets. It makes no cross-architecture equivalence claim.
