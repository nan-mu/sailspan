#!/bin/sh
set -eu

model_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM

# Install the pinned toolchain separately. The build context contains only
# the Dockerfile, and the compilation container cannot access the network.
docker build --iidfile "$scratch/toolchain" - >&2 <<'DOCKERFILE'
FROM cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7
RUN apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1
DOCKERFILE

docker run --network none --rm -i "$(cat "$scratch/toolchain")" /bin/sh -ec '
    cd /tmp
    cat > checker.sail
    isla-sail --isla-preserve checker_initial --isla-preserve checker_step \
        -o checker checker.sail >&2
    cat checker.ir
' < "$model_dir/checker.sail" > "$scratch/checker.ir"

test -s "$scratch/checker.ir"
cp "$scratch/checker.ir" "$model_dir/checker.ir"
