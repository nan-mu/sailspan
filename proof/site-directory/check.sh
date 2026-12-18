#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir frontier directory
base=(Runs Dispatch Picker Frontier Progress Resources Machine)
modules=(Closure Roles Table Prefixes Directory Composition Examples)
for m in "${base[@]}"; do cp "$src/../guarded-frontier/$m.v" frontier/; done
for m in "${modules[@]}"; do cp "$src/$m.v" directory/; done
q=(-Q frontier Sailspan.frontier -Q directory Sailspan.directory)
libraries=()
rocq --version
for name in "${base[@]}"; do
    rocq compile -q -w +default "${q[@]}" "frontier/$name.v"
done
for name in "${modules[@]}"; do
    rocq compile -q -w +default "${q[@]}" "directory/$name.v"
    libraries+=("Sailspan.directory.$name")
done
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
for m in "${modules[@]}"; do
    prefix="Sailspan.directory.$m."
    if [[ $m = Examples ]]; then prefix+=TwoInstructions.; fi
    awk -v p="$prefix" '/^(Theorem|Lemma|Corollary|Example) / { print p $2 }' "directory/$m.v"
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
