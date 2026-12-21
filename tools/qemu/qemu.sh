#!/bin/sh
set -eu
exec cargo run --quiet --locked --offline --manifest-path tools/qemu/Cargo.toml -- "$@"
