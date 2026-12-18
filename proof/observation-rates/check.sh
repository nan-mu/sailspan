#!/usr/bin/env bash
set -euo pipefail

case "$(rocq --print-version)" in
  "9.2 "*) ;;
  *) echo 'Expected Rocq 9.2 with the standard library' >&2; exit 1 ;;
esac

src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

for module in Domain Compare Observations Report Examples; do
  cp "$src/$module.v" .
  echo "Checking $module"
  rocq compile -q -Q . Rates "$module.v"
done

# Recheck all transitive dependencies. Fail closed on a changed audit format.
rocq check -silent -o -Q . Rates Rates.Examples 2>&1 | tee audit.log
for field in 'Axioms' 'Constants/Inductives relying on type-in-type' \
             'Constants/Inductives relying on unsafe (co)fixpoints' \
             'Inductives whose positivity is assumed'; do
  grep -Fxq "* $field: <none>" audit.log
done
