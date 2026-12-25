#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
rocq="${ROCQ_BIN:-$(command -v rocq || true)}"
if [[ -z "$rocq" ]]; then
    echo "Rocq and Stdlib are required. Set ROCQ_BIN or activate the opam switch." >&2
    exit 1
fi

stage1=(SailStep LocalStep HashLookup SolverBranch Rv32Reductions ForwardForest
        ObservationDecode RouteBBridge Stage1Main)
model=(XdpSail Rv32Sail EbpfSail SailArchBridge ModelSoundness ClosedForest PacketCopy)
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir "$build/stage1" "$build/sail-model"
cp "$here"/../stage1/*.v "$build/stage1/"
cp "$here"/*.v "$build/sail-model/"
cd "$build"
paths=(-Q stage1 SailspanStage1 -Q sail-model SailspanModel)
libraries=()

if grep -En '^[[:space:]]*(Axioms?|Parameters?|Conjecture|Admitted|Abort|Give_up)([.[:space:]]|$)|(^|[^[:alnum:]_])admit([.[:space:]]|$)' stage1/*.v sail-model/*.v; then
    echo "Unexpected proof escape or external assumption" >&2
    exit 1
fi

compile_group() {
    local dir="$1" root="$2" mod lib
    shift 2
    for mod in "$@"; do
        lib="$root.$mod"
        echo "Compiling $lib"
        "$rocq" compile -q "${paths[@]}" "$dir/$mod.v"
        libraries+=("$lib")
        # Rocq 9.2 marks Examples as def, not prf. Include all definitions
        # (also the two actual SailArch records) and use fully qualified names.
        awk -v lib="$lib" '
          FNR == NR {
            if ($1 == "Example") { name=$2; sub(/[^[:alnum:]_].*/, "", name); ex[name]=1 }
            next
          }
          $1 == "prf" || $1 == "def" {
            name=lib "." ($3 == "<>" ? "" : $3 ".") $4
            print ($1 == "prf" || ($4 in ex) ? "proof" : "definition"), name
            delete ex[$4]
          }
          END { for (name in ex) { print "Missing example " name > "/dev/stderr"; exit 1 } }
        ' "$dir/$mod.v" "$dir/$mod.glob" >> "$dir/names"
    done
    # Fail if a new source file has been left out of the dependency order.
    for file in "$dir"/*.v; do
        [[ "$file" == stage1/AuditAssumptions.v || -f "${file%.v}.vo" ]] ||
            { echo "Uncompiled file $file" >&2; exit 1; }
    done
}

audit() {
    local src="$1" count actual
    count="$(grep -c '^Print Assumptions ' "$src")"
    if ! "$rocq" compile -q "${paths[@]}" "$src" > audit.log 2>&1; then
        cat audit.log >&2
        exit 1
    fi
    actual="$(grep -c '^Closed under the global context$' audit.log || true)"
    if [[ "$actual" != "$count" ]] || grep -Ev '^(Closed under the global context|[[:space:]]*)$' audit.log; then
        echo "$src failed ($actual/$count closed)" >&2
        exit 1
    fi
    echo "$src — $actual/$count Closed under the global context"
}

"$rocq" --version
compile_group stage1 SailspanStage1 "${stage1[@]}"
compile_group sail-model SailspanModel "${model[@]}"
for dir in stage1 sail-model; do
    proofs="$(grep -c '^proof ' "$dir/names")"
    defs="$(grep -c '^definition ' "$dir/names")"
    echo "$dir — $proofs proofs including examples, $defs other definitions"
done
{
    printf 'Require %s.\n' "${libraries[@]}"
    awk '{ print "Print Assumptions " $2 "." }' stage1/names sail-model/names
} > AllAssumptions.v
audit AllAssumptions.v
audit stage1/AuditAssumptions.v
echo "Checking all libraries with the independent kernel checker"
"$rocq" check -silent "${paths[@]}" "${libraries[@]}" SailspanStage1.AuditAssumptions
echo "All Sail model checks passed."
