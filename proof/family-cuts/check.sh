#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$src"/../commutation/{Traces,Occurrences,Memory,Events,Replay}.v .
cp "$src"/../tree-order/{Visits,Bridge}.v .
modules=(Closure Cuts Families Spans Windows Examples)
for m in "${modules[@]}"; do cp "$src/$m.v" .; done
q=(-Q . Sailspan.commutation)
libraries=()
rocq --version
for name in Traces Occurrences Memory Events Replay Visits Bridge "${modules[@]}"; do
    rocq compile -q "${q[@]}" "$name.v"
    libraries+=("Sailspan.commutation.$name")
done
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
for m in "${modules[@]}"; do
    awk -v m="$m" '/^(Theorem|Lemma|Example) / { print "Sailspan.commutation." m "." $2 }' "$m.v"
done > names
test -s names
awk '{print "Print Assumptions " $1 "."}' names >> Audit.v
rocq compile -q "${q[@]}" Audit.v > answers
awk '{print "Closed under the global context"}' names > expected
diff -u expected answers
printf "Closed results: %s\n" "$(wc -l < names)"
rocq check -silent -o "${q[@]}" "${libraries[@]}" 2>&1 | tee audit
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
  'Constants/Inductives relying on unsafe (co)fixpoints' \
  'Inductives whose positivity is assumed'; do
    grep -Fxq "* $item: <none>" audit
done
