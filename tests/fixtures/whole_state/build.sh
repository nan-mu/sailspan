#!/bin/sh
set -eu

cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
clang -target bpfel -O2 -c programs.c -o programs.o
clang -target bpfel -O2 -DMAP_TYPE=1 -c programs.c -o hash-programs.o
clang -target riscv32 -march=rv32i -mabi=ilp32 -mno-relax -nostdlib -fuse-ld=lld \
    -Wl,-Ttext=0,--image-base=0,-e,alias rv32-alias.S -o "$scratch/alias.elf"
llvm-objcopy -O binary --only-section=.text "$scratch/alias.elf" rv32-alias.bin
