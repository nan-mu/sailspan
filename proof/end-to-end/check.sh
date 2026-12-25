#!/usr/bin/env bash
set -euo pipefail

proof="$(cd "$(dirname "$0")/.." && pwd)"
rocq="${ROCQ_BIN:-rocq}"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cd "$build"
mkdir stage1 stage2 model end
cp "$proof"/stage1/*.v stage1/
cp "$proof"/{commutation/{Traces,Occurrences,Certificates},tree-order/Visits,family-cuts/Cuts}.v \
   "$proof"/stage2/*.v stage2/
cp "$proof"/end-to-end/*.v end/
cp "$proof"/sail-model/*.v model/

files=(stage1/*.v stage2/*.v model/*.v end/*.v)
paths=(-Q stage1 SailspanStage1 -Q stage2 Sailspan.commutation
       -Q model SailspanModel -Q end SailspanEndToEnd)
if grep -En '(^|[[:space:]])(Axioms?|Parameters?|Conjectures?|Give_up|Abort|Admitted|admit)([[:space:].]|$)' "${files[@]}"; then
    echo 'Forbidden proof escape in joint build' >&2
    exit 1
fi

# Require one closed result per command, including the existing curated
# checks. Never discard compiler diagnostics on a failed or open proof.
compile() {
    local file="$1" expected
    expected="$(awk '$1 == "Print" && $2 == "Assumptions" { n++ } END { print n+0 }' "$file")"
    if [[ "$file" == end/*.v && "$expected" -eq 0 ]]; then
        echo "$file has no Print Assumptions checks" >&2
        exit 1
    fi
    if ! "$rocq" compile -q "${paths[@]}" "$file" >output 2>&1; then
        cat output >&2
        exit 1
    fi
    if ! awk -v n="$expected" '
        /^Closed under the global context$/ { closed++; next }
        NF { bad = 1 }
        END { exit (bad || closed+0 != n) }
    ' output; then
        echo "$file expected $expected closed results" >&2
        cat output >&2
        exit 1
    fi
    checked=$((checked + expected))
}

"$rocq" --version
order="$("$rocq" dep -sort "${paths[@]}" "${files[@]}")"
libraries=()
checked=0
audit=end/AuditAll.v
# All input paths here are relative module names inside the fresh build.
for file in $order; do
    name="${file##*/}"
    name="${name%.v}"
    case "$file" in
        stage1/*) lib="SailspanStage1.$name"; prefix="$lib.$name" ;;
        stage2/*) lib="Sailspan.commutation.$name"; prefix="$lib" ;;
        model/*)  lib="SailspanModel.$name"; prefix="$lib" ;;
        end/*)    lib="SailspanEndToEnd.$name"; prefix="$lib" ;;
        *) echo "Unexpected dependency $file" >&2; exit 1 ;;
    esac
    echo "Compiling $lib"
    compile "$file"
    libraries+=("$lib")
    echo "Require $lib." >>"$audit"
    awk -v p="$prefix" '
        $1 ~ /^(Theorem|Lemma|Corollary|Example|Fact|Remark|Proposition)$/ {
            sub(/[^[:alnum:]_].*/, "", $2)
            print "Print Assumptions " p "." $2 "."
        }
    ' "$file" >>"$audit"
done
[[ "${#libraries[@]}" -eq "${#files[@]}" ]]
explicit=$checked
compile "$audit"
echo "$explicit explicit and $((checked - explicit)) generated Print Assumptions checks closed"

libraries+=(SailspanEndToEnd.AuditAll)
"$rocq" check -silent "${paths[@]}" "${libraries[@]}"
echo "rocq check verified ${#libraries[@]} libraries including both audits"
