#!/usr/bin/env bash
# Arguments are the support Dune build, generated eBPF sources, and generated
# RV environment sources (including riscv_extras.v). See docs/sail-rocq-bridge.md.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "usage: $0 SUPPORT_BUILD EBPF_SOURCES RV_ENV_SOURCES" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")" && pwd)
support=$(cd "$1" && pwd)
ebpf=$(cd "$2" && pwd)
rv=$(cd "$3" && pwd)
[[ $(rocq --print-version) == '9.2 5.2.1' ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work"/{model,theory/production}
cp "$ebpf"/{ebpf_xdp_types,ebpf_xdp}.v "$rv"/{rv32_env_types,rv32_env,riscv_extras}.v "$work/model/"
cp "$root"/production/BridgePrimitives.v "$work/model/"
cp "$root"/*.v "$work/theory/"
cp "$root"/production/{Ebpf,BlockRules,Packet,GuardedMemory,DropImage,WholeImage,LoopIteration,RvEnvironment}.v "$work/theory/production/"
cd "$work/model"
shasum -a 256 -c <<'HASHES'
fa18ff67676764d974a1cff53c9c55c7eb1cdc03295e0040ca34dea708ec7b0e  ebpf_xdp.v
8b1bcd1197d837ee075c52a50f1d16a9e1b2a3325d1b986462d1360d9cf57990  ebpf_xdp_types.v
7512eef8d78598557a8512f99127ef4723388b61296996400be5ce867164d952  rv32_env.v
c239f8bc1d9ecb2d71714eefb104e6fa6bdf3d6ad6cdb162b5bcfab8dd92e165  rv32_env_types.v
c05aef60052ccb293161c521c66c06a48c0693eaae4fca80048206445010e957  riscv_extras.v
HASHES
cd "$work"
q=(-Q "$support/stdpp-stdpp-1.13.0/stdpp" stdpp
   -Q "$support/stdpp-stdpp-1.13.0/stdpp_bitvector" stdpp.bitvector
   -Q "$support/coq-sail-0.20.3/src-stdpp" SailStdpp
   -Q "$work/model" '' -Q "$work/theory" Sailspan)
compile() { rocq compile -q "${q[@]}" "$@"; }
for module in ebpf_xdp_types ebpf_xdp riscv_extras rv32_env_types BridgePrimitives; do
  compile "model/$module.v"
done
compile -require-import BridgePrimitives model/rv32_env.v
for module in BlockSummary AddChain Dependencies FirstWrite CompactLoop CutpointProduct WeakestPre MethodControls Examples CheckBlock XdpOrder production/Ebpf production/BlockRules production/Packet production/GuardedMemory production/DropImage production/WholeImage production/LoopIteration production/RvEnvironment; do
  echo "Checking $module"
  compile "theory/$module.v"
done
rocq check "${q[@]}" -silent -o Sailspan.CheckBlock Sailspan.XdpOrder Sailspan.Examples Sailspan.production.Ebpf \
  Sailspan.production.BlockRules Sailspan.production.Packet Sailspan.production.GuardedMemory Sailspan.production.DropImage Sailspan.production.WholeImage Sailspan.production.LoopIteration Sailspan.MethodControls Sailspan.AddChain Sailspan.CutpointProduct Sailspan.CompactLoop Sailspan.WeakestPre Sailspan.production.RvEnvironment
