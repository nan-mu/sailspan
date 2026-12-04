# Whole-program comparison fixtures

The independent expectations in the Rust integration tests follow from the C entry functions. Rebuild the little-endian eBPF object from the repository root using Clang with a BPF backend (the checked-in object used LLVM 23.1.1).

```sh
clang -target bpfel -O2 -c tests/fixtures/xdp/actions.c -o tests/fixtures/xdp/actions.o
```

The four program directories under `v0.1.3` contain selected original members of the libbpf-mcu release archives. The pair manifests were written for Sailspan. Each compares the original eBPF ELF with a separately decoded native image from the same workload. AOT images are independently compiled from C. JIT images are translations of eBPF. The target contract used in these manifests is an Ethernet frame of 0–1518 bytes, including the bounded context and optional map specified per workload. All four comparisons use the same packet length range. [libbpf-mcu v0.1.3 release](https://github.com/nan-mu/libbpf-mcu/releases/tag/v0.1.3)

To reproduce the original inputs, download `<workload>.7z`, extract it in its own directory and compare its C file, original BPF object and native images/layouts with these files. The verifier emits each compared file's SHA-256 in its report.
