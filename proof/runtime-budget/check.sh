#!/usr/bin/env bash
set -euo pipefail
[[ $(rocq --print-version) == '9.2 '* ]] || { echo 'Rocq 9.2 required' >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$(dirname "$0")"/*.v "$work/"
cd "$work"
modules=()
for module in Machine Explorer Examples; do
  rocq compile -q -Q . RuntimeBudget "$module.v"
  modules+=("RuntimeBudget.$module")
done
rocq check -silent -o -Q . RuntimeBudget "${modules[@]}" 2>&1 | tee context.log
grep -Fq '* Axioms: <none>' context.log
grep -Fq '* Constants/Inductives relying on type-in-type: <none>' context.log
grep -Fq '* Constants/Inductives relying on unsafe (co)fixpoints: <none>' context.log
grep -Fq '* Inductives whose positivity is assumed: <none>' context.log
