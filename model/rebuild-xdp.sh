#!/bin/sh
set -eu

model_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM

if command -v isla-sail >/dev/null 2>&1; then
    cp "$model_dir/xdp.sail" "$scratch/xdp.sail"
    (cd "$scratch" && isla-sail --isla-preserve xdp_step -o xdp xdp.sail)
else
    docker run --rm -i \
        cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7 \
        /bin/sh -ec '
            apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1 >&2
            cd /tmp
            cat > xdp.sail
            isla-sail --isla-preserve xdp_step -o xdp xdp.sail >&2
            cat xdp.ir
        ' < "$model_dir/xdp.sail" > "$scratch/xdp.ir"
fi

cp "$scratch/xdp.ir" "$model_dir/xdp.ir"
