#!/bin/sh
set -eu

model_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
name=$1
shift
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM

# Only the package installation uses the network. The compiler receives the
# single Sail input on stdin and returns the generated Jib on stdout.
docker build --iidfile "$scratch/toolchain" - >&2 <<'DOCKERFILE'
FROM cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7
RUN apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1
DOCKERFILE
docker run --network none --rm -i "$(cat "$scratch/toolchain")" /bin/sh -ec '
    cd /tmp
    name=$1
    shift
    cat > "$name.sail"
    isla-sail "$@" -o "$name" "$name.sail" >&2
    cat "$name.ir"
' sh "$name" "$@" < "$model_dir/$name.sail" > "$scratch/model.ir"
test -s "$scratch/model.ir"
if [ "$name" = xdp ]; then
    python3 "$model_dir/normalize-xdp-jib.py" "$scratch/model.ir"
fi
cp "$scratch/model.ir" "$model_dir/$name.ir"
