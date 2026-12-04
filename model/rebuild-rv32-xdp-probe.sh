#!/bin/sh
set -eu

model_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec "$model_dir/rebuild-rv32-xdp.sh" --probe "$@"
