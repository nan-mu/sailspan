#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "${TMPDIR:-/tmp}/finite-reads.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
cp ./*.v "$build/"
cd "$build"
rocq --version
rocq compile -q -Q . FiniteReads Reconstruction.v
rocq check -silent -o -Q . FiniteReads FiniteReads.Reconstruction
