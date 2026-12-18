#!/bin/sh
set -eu
out=${SAILSPAN_QEMU_OUT:-.work/qemu}
mkdir -p "$out"
container=${SAILSPAN_QEMU_CONTAINER:-sailspan-qemu-$(basename "$PWD")}
docker run -d --name "$container" -v "$(cd "$out" && pwd):/evidence" debian:bookworm-slim sleep infinity
docker exec "$container" sh -ec '
apt-get update
DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends qemu-system-misc gdb-multiarch
qemu-system-riscv32 --version
gdb-multiarch --version
' >"$out/setup.log" 2>&1
printf '%s\n' "$container" >"$out/container"
