#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$dir/Occurrences.v" "$tmp/"
cd "$tmp"
rocq --version
rocq compile -q Occurrences.v
{
    echo 'Require Import Occurrences. Import Examples.'
    sed -nE 's/^[[:space:]]*(Lemma|Theorem|Example)[[:space:]]+([a-zA-Z0-9_]+).*/Print Assumptions \2./p' Occurrences.v
} > Audit.v
rocq compile -q Audit.v | tee output
count="$(grep -c '^Print Assumptions' Audit.v)"
test "$count" -gt 0
test "$(grep -c '^Closed under the global context' output)" = "$count"
rocq check -silent -o Occurrences 2>&1 | tee report
test "$(grep -c ': <none>' report)" = 4
printf '%s declarations and examples checked.\n' "$count"
