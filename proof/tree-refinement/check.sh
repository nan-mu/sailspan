#!/usr/bin/env bash
set -euo pipefail

case "$(rocq --print-version)" in
  9.2\ *|9.2.*) ;;
  *) echo "Rocq 9.2 and its Stdlib are required" >&2; exit 1 ;;
esac

src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
modules=(Model Index Matching Finite Examples)
targets=()
for m in "${modules[@]}"; do
  cp "$src/$m.v" .
  echo "Checking $m"
  rocq compile -q -Q . TreeRefinement "$m.v"
  targets+=("TreeRefinement.$m")
done

rocq check -Q . TreeRefinement -silent -o "${targets[@]}" 2>&1 | tee summary
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
  'Constants/Inductives relying on unsafe (co)fixpoints' \
  'Inductives whose positivity is assumed'; do
  grep -Fxq "* $item: <none>" summary
done
