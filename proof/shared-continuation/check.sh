#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")" && pwd)
version=$(rocq --print-version)
if [[ ${version%% *} != 9.2 ]]; then
  echo "Expected Rocq 9.2, found $version" >&2
  exit 1
fi
echo "Rocq and OCaml $version"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
modules=(Semantics Sharing Finite Subtree Examples)
flags=(-Q . Continuation)
for module in "${modules[@]}"; do
  cp "$root/$module.v" .
  echo "Checking $module"
  rocq compile -q "${flags[@]}" "$module.v"
  awk -v module="$module" '
    $1 ~ /^(Lemma|Theorem|Corollary|Example)$/ { print module "." $2 }
  ' "$module.v" >> declarations
done

# Examples imports all four other libraries. Check the transitive closure.
rocq check -silent -o "${flags[@]}" Continuation.Examples 2>&1 | tee summary
grep -Fq '* Axioms: <none>' summary
if grep -E '^\* (Axioms|Constants/Inductives|Inductives)' summary | grep -vF '<none>'; then
  exit 1
fi

{
  echo "From Continuation Require Import ${modules[*]}."
  awk '{ print "Print Assumptions " $1 "." }' declarations
} > Assumptions.v
rocq compile -q "${flags[@]}" Assumptions.v > contexts
paste declarations contexts
test -s declarations
awk '{ print "Closed under the global context" }' declarations > expected
diff -u expected contexts
echo "Verified $(awk 'END {print NR}' declarations) closed declarations"
