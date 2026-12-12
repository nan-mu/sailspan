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
modules=(Families Segments Bytes Partition Programs Examples)
for name in "${modules[@]}"; do
  cp "$name.v" "$work/"
done
cd "$work"
libraries=()
for name in "${modules[@]}"; do
  echo "Checking $name"
  rocq compile -q -Q . Families "$name.v"
  libraries+=("Families.$name")
  awk -v m="$name" '/^(Theorem|Lemma|Example) / {
    print "Families." m "." $2
  }' "$name.v" >> names
done
test -s names
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
awk '{print "Print Assumptions " $1 "."}' names >> Audit.v
rocq compile -q -Q . Families Audit.v > actual
awk '{print "Closed under the global context"}' names > expected
diff -u expected actual
awk 'END {print NR, "proofs closed under the global context"}' names

rocqchk -silent -o -Q . Families "${libraries[@]}" > kernel 2>&1 || { cat kernel; exit 1; }
cat kernel
for field in 'Axioms' 'Constants/Inductives relying on type-in-type' \
             'Constants/Inductives relying on unsafe (co)fixpoints' \
             'Inductives whose positivity is assumed'; do
  grep -Fxq "* $field: <none>" kernel
done
