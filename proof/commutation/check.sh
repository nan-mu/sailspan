#!/usr/bin/env bash
# Compile only the standalone observation model in a fresh directory.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
modules=(Traces Occurrences Memory Events Replay Behaviors Verdict Certificates Differences Examples)
files=()
for name in "${modules[@]}"; do files+=("$name.v"); done
rocq --version
rocqchk -v
[[ $(rocq --print-version) == "9.2 "* ]]
shasum -a 256 check.sh "${files[@]}"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "${files[@]}" "$work/"
cd "$work"
q=(-Q . Sailspan.commutation)
libraries=()
for name in "${modules[@]}"; do
  echo "Compiling $name"
  rocq compile -q "${q[@]}" "$name.v"
  libraries+=("Sailspan.commutation.$name")
done

# Check every named proof and pair the otherwise anonymous answers with
# their fully qualified names. Any missing answer or extra assumption fails.
printf 'Require %s.\n' "${libraries[@]}" > Audit.v
for name in "${modules[@]}"; do
  awk -v m="$name" '/^(Theorem|Lemma|Example) / {print "Sailspan.commutation." m "." $2}' "$name.v"
done > names
test -s names
awk '{print "Print Assumptions " $1 "."}' names >> Audit.v
rocq compile -q "${q[@]}" Audit.v > answers
echo "Print Assumptions"
paste names answers
awk '{print "Closed under the global context"}' names > expected
diff -u expected answers

echo "rocqchk -silent -o -Q . Sailspan.commutation ${libraries[*]}"
rocqchk -silent -o "${q[@]}" "${libraries[@]}" > kernel 2>&1 || { cat kernel; exit 1; }
awk 'NF {print}' kernel
grep -Fq 'Axioms: <none>' kernel
