#!/bin/sh
set -eu
root=$1
pair=$2
case_id=${3:-0}
mode=${pair#*-}
mode=${mode%-short}
program=${pair%%-*}
out=${SAILSPAN_QEMU_OUT:-.work/qemu}
cp "$root/artifacts/$program/images/$mode.bin" "$out/$pair.bin"
cp "$root/artifacts/$program/images/$mode.json" "$out/$pair.layout.json"
cp tools/qemu/trace.py "$out/"
docker exec -w /evidence -e PAIR="$pair" -e CASE="$case_id" -e RESULT="$pair-$case_id.actual.json" "$(cat "$out/container")" sh -ec '
qemu-system-riscv32 -machine virt -m 64M -smp 1 -bios none -display none -serial none -monitor none -S -gdb tcp:127.0.0.1:1234 -device loader,file=guest.elf,cpu-num=0 &
pid=$!
trap "kill $pid" EXIT
timeout 90 gdb-multiarch -nx -batch guest.elf -ex "set tcp auto-retry on" -ex "python exec(open(\"trace.py\").read())"
' >"$out/$pair-$case_id.gdb.log" 2>&1
