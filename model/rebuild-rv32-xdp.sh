#!/bin/sh
set -eu

model_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
upstream_pin=61a273bd1b25a4ffd70fa6ada5918ded0b101127
upstream_sha256=7401f627bef12c29e310d36f50ca90b20c6e9616da5409227fcd682b66fe16f8
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM

output=rv32-xdp
if [ "${1-}" = "--probe" ]; then
    output=rv32-xdp-probe
    shift
fi

if [ "$#" -gt 1 ]; then
    echo "usage: $0 [--probe] [pinned upstream source archive]" >&2
    exit 2
fi

if [ "$#" -eq 1 ]; then
    cp "$1" "$scratch/source.tar.gz"
else
    curl --fail --location --silent --show-error \
        "https://codeload.github.com/riscv/sail-riscv/tar.gz/$upstream_pin" \
        --output "$scratch/source.tar.gz"
fi
if [ "$(shasum -a 256 "$scratch/source.tar.gz" | cut -d ' ' -f 1)" != "$upstream_sha256" ]; then
    echo "RV32 Sail source archive hash mismatch" >&2
    exit 1
fi
tar -xzf "$scratch/source.tar.gz" -C "$scratch" --strip-components=1
stage=$scratch/model
patch -s -d "$stage" -p1 < "$model_dir/upstream/rv32-platform.patch"
cp "$model_dir/upstream/xdp-environment.sail" "$stage/xdp_environment.sail"
cp "$model_dir/upstream/rv32-memory.sail" "$stage/core/rv32_xdp_memory.sail"
cp "$model_dir/upstream/rv32-adapter.sail" "$stage/postlude/rv32_xdp_adapter.sail"
if [ "$output" = rv32-xdp-probe ]; then
    cp "$model_dir/upstream/rv32-probe.json" "$stage/rv32_profile.json"
else
    python3 "$model_dir/upstream/rv32-xdp-profile.py" \
        "$model_dir/upstream/rv32-probe.json" > "$stage/rv32_profile.json"
fi

docker build --iidfile "$scratch/toolchain" - >&2 <<'DOCKERFILE'
FROM cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7
RUN apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1
DOCKERFILE
tar -cf "$scratch/adapted.tar" -C "$scratch" model
docker run --network none --rm -i "$(cat "$scratch/toolchain")" /bin/sh -ec '
    cd /tmp
    tar -xf -
    isla-sail --all-modules --config model/rv32_profile.json --isla-preserve xdp_step \
        --isla-preserve xdp_initialize -o rv32-xdp-probe model/riscv.sail_project >&2
    cat rv32-xdp-probe.ir
' < "$scratch/adapted.tar" > "$scratch/rv32-xdp-probe.ir"
test -s "$scratch/rv32-xdp-probe.ir"
python3 "$model_dir/upstream/normalize-rv32-config.py" "$scratch/rv32-xdp-probe.ir"
python3 "$model_dir/upstream/normalize-jib.py" "$scratch/rv32-xdp-probe.ir"
cp "$scratch/rv32-xdp-probe.ir" "$model_dir/$output.ir"
