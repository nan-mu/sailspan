#!/bin/sh
set -eu
mkdir -p .work/qemu
out=$(mktemp -d "$PWD/.work/qemu/guest.XXXXXXXX")
cp "$1/Cargo.lock" "$out/"
mkdir -p "$out/src" "$out/rbpf"
cp tools/qemu/guest.rs "$out/src/main.rs"
cp -R "$1/rbpf/examples" "$1/rbpf/README.md" "$1/rbpf/src" "$1/rbpf/Cargo.toml" "$out/rbpf/"
git -C "$1" rev-parse HEAD >"$out/xpost-revision"
shasum -a 256 "$out/rbpf/src/interpreter.rs" >"$out/interpreter.sha256"
cd "$out"
python3 - <<'PY'
from pathlib import Path
p=Path('rbpf/src/interpreter.rs')
s=p.read_text()
needle='        if !host.step() {'
assert s.count(needle)==1
p.write_text(s.replace(needle,'''        unsafe extern "C" { fn observe(pc: usize, regs: *const u64); }
        unsafe { observe(insn_ptr * 8, reg.as_ptr()); }
'''+needle))
PY
cat > Cargo.toml <<'TOML'
[workspace]
exclude=["rbpf"]
[package]
name="guest"
version="0.1.0"
edition="2024"
[dependencies]
rbpf={path="rbpf",default-features=false,features=["mcu"]}
TOML
echo 'ENTRY(_start)
MEMORY { ram (rwx) : ORIGIN = 0x80000000, LENGTH = 1M }
SECTIONS {
  .text : { KEEP(*(.boot)) *(.text .text.*) } > ram
  .rodata : { *(.rodata* .srodata*) } > ram
  .data : { *(.data* .sdata* .got*) } > ram
  .bss (NOLOAD) : { *(.bss* .sbss* COMMON) } > ram
}' > guest.ld
RUSTFLAGS="--cfg portable_atomic_unsafe_assume_single_core" cargo rustc --offline --release --target riscv32imc-unknown-none-elf -p guest -- -C link-arg=-Tguest.ld
cp target/riscv32imc-unknown-none-elf/release/guest ../guest.elf
