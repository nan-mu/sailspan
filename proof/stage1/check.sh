#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROCQ_BIN="${ROCQ_BIN:-$(command -v rocq || true)}"

if [[ -z "${ROCQ_BIN}" ]]; then
  echo "error: 'rocq' not found in PATH (set ROCQ_BIN=/path/to/rocq or activate your opam switch)" >&2
  exit 1
fi

MODULES=(
  SailStep
  LocalStep
  HashLookup
  SolverBranch
  Rv32Reductions
  ForwardForest
  ObservationDecode
  Stage1Main
)

# 1. Static hygiene check: zero Admitted, admit, Axiom, Parameter, Conjecture, Give_up
echo "[1/4] Checking source files for forbidden proof-escape commands..."
FORBIDDEN_PATTERN='^[[:space:]]*(Axiom|Axioms|Parameter|Parameters|Conjecture|Give_up)\b|\b(Admitted|admit)\.'
if grep -En "${FORBIDDEN_PATTERN}" "${SCRIPT_DIR}"/*.v; then
  echo "error: forbidden proof-escape command found above!" >&2
  exit 1
fi
echo "      OK: 0 forbidden proof-escape commands across all .v files."

# 2. Isolated build directory so the git working tree stays completely clean
BUILD_DIR="$(mktemp -d)"
trap 'rm -rf "${BUILD_DIR}"' EXIT
cp "${SCRIPT_DIR}"/*.v "${BUILD_DIR}/"

echo "[2/4] Compiling ${#MODULES[@]} modules with $( "${ROCQ_BIN}" --version | head -n 1 )..."
for mod in "${MODULES[@]}"; do
  echo "      compile ${mod}.v"
  "${ROCQ_BIN}" compile -q -Q "${BUILD_DIR}" SailspanStage1 "${BUILD_DIR}/${mod}.v"
done

# 3. Kernel verification via rocq check on every compiled .vo module
echo "[3/4] Running independent kernel checker (rocq check) on all modules..."
for mod in "${MODULES[@]}"; do
  echo "      check   SailspanStage1.${mod}"
  "${ROCQ_BIN}" check -Q "${BUILD_DIR}" SailspanStage1 -silent "SailspanStage1.${mod}"
done

# 4. Print Assumptions audit: every audited theorem must be closed under the global context
echo "[4/4] Running Print Assumptions audit (AuditAssumptions.v)..."
AUDIT_OUT="$("${ROCQ_BIN}" compile -q -Q "${BUILD_DIR}" SailspanStage1 "${BUILD_DIR}/AuditAssumptions.v" 2>&1)"
CLOSED_COUNT="$(printf '%s\n' "${AUDIT_OUT}" | grep -c '^Closed under the global context$' || true)"
NON_CLOSED="$(printf '%s\n' "${AUDIT_OUT}" | grep -v '^Closed under the global context$' | grep -v '^[[:space:]]*$' || true)"

if [[ -n "${NON_CLOSED}" ]]; then
  echo "error: non-closed assumptions detected:" >&2
  printf '%s\n' "${NON_CLOSED}" >&2
  exit 1
fi

EXPECTED_THEOREMS="$(grep -c '^Print Assumptions ' "${SCRIPT_DIR}/AuditAssumptions.v")"
if [[ "${CLOSED_COUNT}" -ne "${EXPECTED_THEOREMS}" ]]; then
  echo "error: expected ${EXPECTED_THEOREMS} closed theorems, got ${CLOSED_COUNT}" >&2
  exit 1
fi

echo "      OK: ${CLOSED_COUNT}/${EXPECTED_THEOREMS} audited theorems are 'Closed under the global context' (0 axioms, 0 Admitted)."
echo "ALL STAGE 1 FORMAL PROOF CHECKS PASSED."
