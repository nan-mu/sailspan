#!/bin/sh
set -eu

model_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
upstream_pin=767a79b954aeec91464303220a65f92008cbdb8f
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM

if [ "$#" -gt 1 ]; then
    echo "usage: $0 [local sail-ebpf Git checkout]" >&2
    exit 2
fi

if [ "$#" -eq 1 ]; then
    upstream=$1
else
    upstream=$scratch/upstream
    git init -q "$upstream"
    git -C "$upstream" fetch --quiet --depth 1 \
        https://github.com/OpenSourceVerif/sail-ebpf.git "$upstream_pin"
fi
# Read only the pinned Git tree. A caller's local changes cannot affect the build.
git -C "$upstream" archive --format=tar "$upstream_pin" model > "$scratch/source.tar"
tar -xf "$scratch/source.tar" -C "$scratch"

stage=$scratch/model
patch -s -d "$stage" -p1 < "$model_dir/upstream/ebpf-project.patch"
cp "$model_dir/upstream/ebpf-bridge.sail" "$stage/ebpf_bridge.sail"
cat "$model_dir/upstream/xdp-decode.sail" "$model_dir/upstream/ebpf-adapter.sail" > "$stage/ebpf_adapter.sail"

docker build --iidfile "$scratch/toolchain" - >&2 <<'DOCKERFILE'
FROM cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7
RUN apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1
DOCKERFILE
tar -cf "$scratch/adapted.tar" -C "$stage" .
docker run --network none --rm -i "$(cat "$scratch/toolchain")" /bin/sh -ec '
    cd /tmp
    tar -xf -
    isla-sail --all-modules --isla-preserve xdp_decode --isla-preserve xdp_step --isla-preserve xdp_initialize -o ebpf-xdp ebpf.sail_project >&2
    cat ebpf-xdp.ir
' < "$scratch/adapted.tar" > "$scratch/ebpf-xdp.ir"
test -s "$scratch/ebpf-xdp.ir"
cargo run --quiet --manifest-path "$model_dir/../Cargo.toml" --bin normalize_upstream -- jib "$scratch/ebpf-xdp.ir"
cp "$scratch/ebpf-xdp.ir" "$model_dir/ebpf-typed-xdp.ir"
