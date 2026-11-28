# Reproduce firewall Node Evaluation

Run these commands from the root of a checkout. The recorded runs used Rust
1.100.0, Sail 0.20.1, OCaml 4.14.2, Dune 3.9.1 for the consumer, Z3 5.1.0
and Ninja 1.13.2. The Isla library links to libz3.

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

Use the same Sail libraries for the native compiler and its exporter plugin.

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
evaluation/build-ir.sh .work/firewall/node-model.ir
cargo build --locked
cargo build --locked --manifest-path evaluation/Cargo.toml
```

Build the standalone consumer with the pinned isla-lang native library.

```sh
opam switch create sailspan-traces ocaml-base-compiler.4.14.2
eval "$(opam env --switch=sailspan-traces --set-switch)"
opam pin add --no-action dune.3.9.1 git+https://github.com/ocaml/dune.git#3.9.1
opam pin add --no-action isla-lang.dev \
  git+https://github.com/rems-project/isla-lang.git#bda86c9f0bd28bbaa2481f50ddc986ede342805a
opam install dune.3.9.1 isla-lang ott.0.33 menhir.20240715 pprint.20230830 yojson.3.0.0
(cd evaluation && dune build summary.exe)
```

## Run

```sh
ninja -v -f workflows/firewall/build.ninja
cargo test --locked
cargo test --locked --test continuous_nodes -- --ignored
```

The workflow publishes the six machine-readable results at
`.work/firewall/continuous/n*/summary.json`. The rules declare each tool and
machine artifact. The executable and output paths can be changed in the
handwritten graph. If a stage fails, its downstream summary is invalidated
before any replacement can be published.

The four tools can run directly. For example, these commands produce n5's
summary. Run `node-execute` with `--encoded` as a second output when a Node has
an unresolved ELF LDDW relocation. Pass that additional ITL immediately
before the summary output path.

```sh
w=.work/firewall
o=$w/direct
target/debug/node-generate "$w/firewall_bpf.o" "$o/instructions.json" "$o/nodes.json"
target/debug/node-prepare "$w/firewall_bpf.o" "$o/instructions.json" "$o/nodes.json" n5 "$o/input.json"
evaluation/target/debug/node-execute "$o/input.json" "$w/node-model.ir" evaluation/ebpf.toml "$o/node.itl"
evaluation/_build/default/summary.exe "$o/input.json" "$o/node.itl" "$o/summary.json"
```

The executor defaults to a 20-second budget per Node. Use
`--timeout=<seconds>` to choose a different budget for a direct execution.
[Machine artifact contract](../../evaluation/README.md)
