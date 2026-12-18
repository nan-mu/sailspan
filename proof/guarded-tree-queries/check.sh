#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
source_dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/hash" "$work/queries"
cd "$work"
flags=(-q -w +default -Q hash Sailspan.membership -Q queries Sailspan.Queries)
libraries=()
rocq --version
for module in Bits Table Owner; do
    cp "$source_dir/../hash-membership/$module.v" hash/
    rocq compile "${flags[@]}" "hash/$module.v"
done
for module in Domain Visit Scan Candidate Finite Context Examples; do
    cp "$source_dir/$module.v" queries/
    rocq compile "${flags[@]}" "queries/$module.v"
    libraries+=("Sailspan.Queries.$module")
    awk -v prefix="Sailspan.Queries.$module." \
        '$1 ~ /^(Theorem|Lemma|Corollary|Example)$/ {print prefix $2}' \
        "queries/$module.v" >> names
done
test -s names
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
awk '{print "Print Assumptions " $1 "."}' names >> Audit.v
rocq compile "${flags[@]}" Audit.v > answers
awk '{print "Closed under the global context"}' names > expected
diff -u expected answers
printf "Closed results: %s\n" "$(wc -l < names)"
rocq check -silent -o -Q hash Sailspan.membership -Q queries Sailspan.Queries \
    "${libraries[@]}" 2>&1 | tee audit
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
  'Constants/Inductives relying on unsafe (co)fixpoints' \
  'Inductives whose positivity is assumed'; do
    grep -Fxq "* $item: <none>" audit
done
