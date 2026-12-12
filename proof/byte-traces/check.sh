#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
rocq --version
rocqchk -v
[[ $(rocq --print-version) == "9.2 "* ]]
[[ $(rocqchk -v) == *"version 9.2" ]]

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
modules=(Projections Observations Arrays Replay Examples)
for name in "${modules[@]}"; do
  cp "$name.v" "$work/"
done
cd "$work"
libraries=()
for name in "${modules[@]}"; do
  echo "Compiling $name"
  rocq compile -q -Q . ByteTraces "$name.v"
  libraries+=("ByteTraces.$name")
  awk -v m="$name" '/^(Theorem|Lemma|Example) / {print "ByteTraces." m "." $2}' "$name.v" >> names
done

test -s names
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
awk '{print "Print Assumptions " $1 "."}' names >> Audit.v
rocq compile -q -Q . ByteTraces Audit.v > answers
awk '{print "Closed under the global context"}' names > expected
diff -u expected answers
awk 'END {print NR, "proofs closed under the global context"}' names

rocqchk -silent -o -Q . ByteTraces "${libraries[@]}" > kernel 2>&1 || { cat kernel; exit 1; }
cat kernel
for field in 'Axioms' 'Constants/Inductives relying on type-in-type' \
             'Constants/Inductives relying on unsafe (co)fixpoints' \
             'Inductives whose positivity is assumed'; do
  grep -Fxq "* $field: <none>" kernel
done
