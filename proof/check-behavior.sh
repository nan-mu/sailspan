#!/usr/bin/env bash
# Standalone check with Rocq 9.2 and Stdlib. No generated ISA files needed.
set -euo pipefail

root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

modules=()
for module in BehaviorComparison BehaviorDecision BehaviorTrees BehaviorDivergence BehaviorReplay BehaviorExamples; do
  cp "$root/$module.v" .
  echo "Checking $module"
  rocq compile -q -Q . Sailspan "$module.v"
  modules+=("Sailspan.$module")
done
rocq check -silent -o -Q . Sailspan "${modules[@]}" 2>&1 | tee context
grep -Fq 'Axioms: <none>' context
grep -Fq 'relying on type-in-type: <none>' context
grep -Fq 'relying on unsafe (co)fixpoints: <none>' context
grep -Fq 'whose positivity is assumed: <none>' context
