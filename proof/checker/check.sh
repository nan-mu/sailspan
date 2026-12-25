#!/usr/bin/env bash
# Standalone Rocq 9.2 + Stdlib. Keep generated files out of the checkout.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root/CertCheck.v" "$work/"
cd "$work"
rocq compile -q -Q . Sailspan.Checker CertCheck.v
rocq check -silent -o -Q . Sailspan.Checker Sailspan.Checker.CertCheck 2>&1 | tee context
for check in 'Axioms' 'relying on type-in-type' 'relying on unsafe (co)fixpoints' 'whose positivity is assumed'; do
    grep -Fq "$check: <none>" context
done

# Check every named result, including every computed regression.
{
    echo 'From Sailspan.Checker Require Import CertCheck.'
    awk '/^(Lemma|Theorem|Example) / {print "Print Assumptions " $2 "."}' CertCheck.v
} > Audit.v
rocq compile -q -Q . Sailspan.Checker Audit.v 2>&1 | tee assumptions
expected=$(grep -c '^Print Assumptions ' Audit.v)
closed=$(grep -c '^Closed under the global context$' assumptions)
test "$expected" -eq "$closed"
echo "CertCheck: $closed/$expected results closed under the global context."
