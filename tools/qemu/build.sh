#!/bin/sh
set -eu
exec sh tools/qemu/qemu.sh build "$@"
