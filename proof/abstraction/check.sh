#!/usr/bin/env bash
# Check the abstract development independently of generated ISA sources.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $(rocq --print-version) == '9.2 5.2.1' ]] || {
  echo "Expected Rocq 9.2 with OCaml 5.2.1" >&2
  exit 1
}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
modules=(Execution Locals Forest Frontier Segments Control Projection Observation Explore Witnesses)
args=(-Q . Sailspan.abstraction)
libraries=()
cd "$work"
for module in "${modules[@]}"; do
  cp "$here/$module.v" .
  echo "Checking $module"
  rocq compile -q "${args[@]}" "$module.v" | tee "$module.log"
  grep -qx 'Closed under the global context' "$module.log"
  if grep -q '^Axioms:' "$module.log"; then
    exit 1
  fi
  libraries+=("Sailspan.abstraction.$module")
done
rocqchk -silent -o "${args[@]}" "${libraries[@]}" 2>&1 | tee context.log
for category in 'Axioms' 'Constants/Inductives relying on type-in-type' \
  'Constants/Inductives relying on unsafe (co)fixpoints' \
  'Inductives whose positivity is assumed'; do
  grep -Fqx "* $category: <none>" context.log
done
