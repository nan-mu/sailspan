# Reproduce firewall Node Evaluation

Run these commands from the root of a checkout with its submodules initialized.
The recorded run used Rust 1.100.0, OCaml 4.14.2, the Islaris isla-lang pin, Sail
0.20.1, Z3 5.1.0 and Ninja 1.13.2.

## Prepare the original object

```sh
git submodule update --init
mkdir -p .work/firewall
curl -fL -o .work/firewall/firewall.7z \
  https://github.com/nan-mu/libbpf-mcu/releases/download/v0.1.2-rc.1/firewall.7z
printf '%s  %s\n' 88bf2b0345bd14e032fa4a09748bbb0110fc2fd81597a8f76a27db4543d5a37c \
  .work/firewall/firewall.7z | shasum -a 256 -c -
7z x -so -spd -t7z -- .work/firewall/firewall.7z objects/firewall_bpf.o \
  > .work/firewall/firewall_bpf.o
printf '%s  %s\n' d37ae51e9cf13b9d2ae7f893877dc3b7ada17e03d824a241cc90dba892dedce4 \
  .work/firewall/firewall_bpf.o | shasum -a 256 -c -
```

## Build the tools

Use the same native Sail compiler libraries to build the compiler and its
exporter. The exporter submodule has its own pin because Sail 0.20.1 changed
the compiler plugin API.

```sh
repo=$PWD
deps=$(mktemp -d)
opam switch create sailspan-sail ocaml-base-compiler.4.14.2
eval "$(opam env --switch=sailspan-sail --set-switch)"
opam install dune.3.25.0 libsail.0.20.1 sail_maker.0.20.1 ott.0.34
git clone --branch 0.20.1 --depth 1 https://github.com/rems-project/sail.git "$deps/sail"
(cd "$deps/sail" && dune build --release src/bin/sail.exe)
(cd third_party/isla-exporter/isla-sail && dune build --release sail_plugin_isla.cmxs)
export SAIL="$deps/sail/_build/default/src/bin/sail.exe"
export SAIL_DIR="$deps/sail"
export ISLA_PLUGIN="$repo/third_party/isla-exporter/isla-sail/_build/default/sail_plugin_isla.cmxs"
evaluation/build-ir.sh .work/firewall/ebpf.ir
cargo build --locked --bin isla-footprint --manifest-path third_party/isla/Cargo.toml
```

Build the ITL composer with the parser pin used by Islaris. This step requires
the compiler/lexer toolchain and the isla-lang library.

```sh
opam switch create sailspan-traces ocaml-base-compiler.4.14.2
eval "$(opam env --switch=sailspan-traces --set-switch)"
opam pin add --no-action dune.3.9.1 git+https://github.com/ocaml/dune.git#3.9.1
opam pin add --no-action isla-lang.dev \
  git+https://github.com/rems-project/isla-lang.git#bda86c9f0bd28bbaa2481f50ddc986ede342805a
opam install dune.3.9.1 isla-lang ott.0.33 menhir.20240715 pprint.20230830 yojson.3.0.0
(cd evaluation && dune build compose.exe)
cargo build --locked
ln -s "$(command -v z3)" .work/firewall/z3
```

## Generate and evaluate

```sh
ninja -v -f workflows/firewall/build.ninja
cargo test --locked --test node_evaluation -- --ignored
```

The default Ninja target is `.work/firewall/evaluation/summaries.json`. Each
stage depends on its actual executables and data files. Removing either
generation artifact causes Ninja to rerun both stages. A new evaluation
clears its previous summary before checking the inputs, then publishes
a complete summary only after all six Nodes and their paths have been checked.
A successful subsequent invocation without changed inputs reports no work.

For each completed run, use the summary's `evidence_directory` relative to
the output directory. Within it, the Node ID directory contains the original
ITL, relocation variants, actual invocation logs and the SMT-LIB relation
for each path. The toolchain record and the applied ISA configuration sit at
the evidence root. [Summary fields and assumptions](../../evaluation/README.md)
