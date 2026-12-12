#!/usr/bin/env bash
set -euo pipefail
[[ $(rocq --print-version) == '9.2 '* ]] || { echo 'Rocq 9.2 required' >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$(dirname "$0")"/*.v "$work/"
cd "$work"
for module in Machine Explorer Examples; do
  rocq compile -q -Q . RuntimeBudget "$module.v"
done
rocq check -silent -o -Q . RuntimeBudget RuntimeBudget.Machine RuntimeBudget.Explorer RuntimeBudget.Examples
