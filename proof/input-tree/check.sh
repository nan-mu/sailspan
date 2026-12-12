#!/usr/bin/env bash
# Build a clean copy and audit every declaration, including examples.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[[ $(rocq --print-version) == '9.2 5.2.1' ]] || {
  echo 'Expected Rocq 9.2 with OCaml 5.2.1' >&2
  exit 1
}
if (( $# > 1 )); then
  echo "Usage: $0 [new-report-directory]" >&2
  exit 2
fi
report=
if (( $# )); then
  mkdir "$1"
  report=$(cd "$1" && pwd)
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir abstraction input
cp "$here"/../abstraction/*.v abstraction/
cp "$here"/*.v input/
rocq -v | tee version.log
shasum -a 256 abstraction/*.v input/*.v > sources.sha256
if grep -Enw 'Admitted|admit|Axioms?|Parameters?|Conjecture|Abort' abstraction/*.v input/*.v; then
  exit 1
fi
args=(-Q abstraction Sailspan.abstraction -Q input Sailspan.input)
libraries=()
compile() {
  local dir=$1 module lib
  shift
  for module in "$@"; do
    lib="Sailspan.$dir.$module"
    echo "Checking $lib"
    rocq compile -q "${args[@]}" "$dir/$module.v" >> compile.log
    libraries+=("$lib")
    echo "Require $lib." >> All.v
    # Rocq records examples as def and ordinary theorems as prf.
    awk -v lib="$lib" '
      $1 ~ /^(prf|def|rec|ind|proj|constr|scheme)$/ {
        print "Print Assumptions " lib "." ($3=="<>" ? "" : $3 ".") $4 "."
        n++
      }
      END { if (!n) exit 1 }
    ' "$dir/$module.glob" >> All.v
  done
}
compile abstraction Execution Locals Forest Frontier Segments Control Projection Observation Explore Witnesses
compile input Trie Build Finite Query Extension Fresh Compiled Examples
for source in abstraction/*.v input/*.v; do
  [[ -f ${source%.v}.vo ]] || { echo "Unchecked source $source" >&2; exit 1; }
done
expected=$(grep -c '^Print Assumptions ' All.v)
echo "Checking $expected declarations"
rocq compile -q "${args[@]}" All.v > assumptions.log
if grep -vx 'Closed under the global context' assumptions.log ||
   [[ $(grep -cx 'Closed under the global context' assumptions.log) != "$expected" ]]; then
  echo 'Unexpected assumptions report' >&2
  exit 1
fi
rocqchk -silent -o "${args[@]}" "${libraries[@]}" 2>&1 | tee context.log
for category in 'Axioms' 'Constants/Inductives relying on type-in-type' \
  'Constants/Inductives relying on unsafe (co)fixpoints' \
  'Inductives whose positivity is assumed'; do
  grep -Fqx "* $category: <none>" context.log
done
if [[ -n $report ]]; then
  cp All.v *.log sources.sha256 "$report/"
fi
echo "Verified ${#libraries[@]} libraries and $expected declarations"
