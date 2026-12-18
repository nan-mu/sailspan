#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
modules=(Expressions Machine LocalCompiler GuardPartition Support Prefixes Hybrid Examples)
q=(-Q . Sailspan.Local)
libraries=()
rocq --version
for m in "${modules[@]}"; do
    cp "$src/$m.v" .
    rocq compile -q -w @all "${q[@]}" "$m.v"
    libraries+=("Sailspan.Local.$m")
    awk -v file="$m" '
        $1 == "Module" { sub(/\.$/, "", $2); prefix = $2 "." }
        $1 == "End" && $2 == prefix { prefix = "" }
        $1 ~ /^(Theorem|Lemma|Corollary|Example)$/ { print "Sailspan.Local." file "." prefix $2 }
    ' "$m.v" >> names
done
test -s names
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
awk '{print "Print Assumptions " $1 "."}' names >> Audit.v
rocq compile -q "${q[@]}" Audit.v > answers
awk '{print "Closed under the global context"}' names > expected
diff -u expected answers
printf 'Closed results %s\n' "$(wc -l < names)"
rocq check -silent -o "${q[@]}" "${libraries[@]}" 2>&1 | tee audit
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
  'Constants/Inductives relying on unsafe (co)fixpoints' \
  'Inductives whose positivity is assumed'; do
    grep -Fxq "* $item: <none>" audit
done
