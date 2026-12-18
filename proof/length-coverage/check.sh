#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
modules=(Coverage Packets Search Finite Extrema Packing Family Header Joint Examples)
q=(-Q src Sailspan.Lengths)
libraries=()
rocq --version
mkdir src
for name in "${modules[@]}"; do
    cp "$src/$name.v" src/
    rocq compile -q -w +default "${q[@]}" "src/$name.v"
    libraries+=("Sailspan.Lengths.$name")
done
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
for m in "${modules[@]}"; do
    prefix="Sailspan.Lengths.$m."
    awk -v p="$prefix" '/^(Theorem|Lemma|Corollary|Example) / { print p $2 }' "src/$m.v"
done > names
test -s names
awk '{print "Print Assumptions " $1 "."}' names >> Audit.v
rocq compile -q -w +default "${q[@]}" Audit.v > answers
awk '{print "Closed under the global context"}' names > expected
diff -u expected answers
printf "Closed results: %s\n" "$(wc -l < names)"
rocq check -silent -o "${q[@]}" "${libraries[@]}" 2>&1 | tee audit
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
  'Constants/Inductives relying on unsafe (co)fixpoints' \
  'Inductives whose positivity is assumed'; do
    grep -Fxq "* $item: <none>" audit
done
