#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "${TMPDIR:-/tmp}/finite-reads.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
cp ./*.v "$build/"
cd "$build"
rocq --version
set --
for module in Reconstruction ReadOverWrite Observations Counterexamples; do
    rocq compile -q -w +all -Q . FiniteReads "$module.v"
    set -- "$@" "FiniteReads.$module"
done
# Check all dependencies recursively and fail even on a well-typed axiom.
if ! rocq check -silent -o -Q . FiniteReads "$@" >context.log 2>&1; then
    cat context.log >&2
    exit 1
fi
cat context.log
grep -Fxq '* Axioms: <none>' context.log
