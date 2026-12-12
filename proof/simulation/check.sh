#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
version=$(rocq --print-version)
echo "Rocq and OCaml versions: $version"
[[ $version == '9.2 '* ]] || { echo "Expected Rocq 9.2" >&2; exit 1; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
modules=(Behavior Simulation Batch Witnesses Choice Counterexample)
libraries=()
for name in "${modules[@]}"; do
  echo "Checking $name"
  cp "$root/$name.v" .
  rocq compile -q -Q . Sailspan.simulation "$name.v" | tee "$name.log"
  libraries+=("Sailspan.simulation.$name")
done

# Require a closed context for every displayed theorem, and recursively
# check the compiled libraries including their dependencies.
expected=$(grep -h '^Print Assumptions ' ./*.v | wc -l)
closed=$(grep -h '^Closed under the global context$' ./*.log | wc -l)
printf "Closed assumption reports: %d of %d\n" "$closed" "$expected"
[[ $closed -eq $expected && $closed -gt 0 ]]
rocq check -silent -o -Q . Sailspan.simulation "${libraries[@]}" 2>&1 | tee context.log
for item in "Axioms" "Constants/Inductives relying on type-in-type" \
            "Constants/Inductives relying on unsafe (co)fixpoints" \
            "Inductives whose positivity is assumed"; do
  grep -Fq "* $item: <none>" context.log
done
