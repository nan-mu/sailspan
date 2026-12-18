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
  RouteBBridge
  Stage1Main
)

# 1. Static hygiene check: zero Admitted, admit, Axiom, Parameter, Conjecture, Give_up, Abort
echo "[1/5] Checking source files for forbidden proof-escape commands..."
FORBIDDEN_PATTERN='^[[:space:]]*(Axiom|Axioms|Parameter|Parameters|Conjecture|Give_up|Abort)\b|\b(Admitted|admit)\.'
if grep -En "${FORBIDDEN_PATTERN}" "${SCRIPT_DIR}"/*.v; then
  echo "error: forbidden proof-escape command found above!" >&2
  exit 1
fi
echo "      OK: 0 forbidden proof-escape commands across all .v files."

# 2. Isolated build directory AND chdir inside it so .vo/.glob/.aux/.lia.cache never touch repo
BUILD_DIR="$(mktemp -d)"
trap 'rm -rf "${BUILD_DIR}"' EXIT
cp "${SCRIPT_DIR}"/*.v "${BUILD_DIR}/"
cd "${BUILD_DIR}"

echo "[2/5] Compiling ${#MODULES[@]} modules with $("${ROCQ_BIN}" --version | head -n 1)..."
for mod in "${MODULES[@]}"; do
  echo "      compile ${mod}.v"
  "${ROCQ_BIN}" compile -q -Q "${BUILD_DIR}" SailspanStage1 "${BUILD_DIR}/${mod}.v"
done

# 3. Kernel verification via rocq check on every compiled .vo module
echo "[3/5] Running independent kernel checker (rocq check) on all modules..."
for mod in "${MODULES[@]}"; do
  echo "      check   SailspanStage1.${mod}"
  "${ROCQ_BIN}" check -Q "${BUILD_DIR}" SailspanStage1 -silent "SailspanStage1.${mod}"
done

# 4. Auto-enumerate EVERY Theorem, Lemma, Corollary, and Example across all 9 modules
echo "[4/5] Running exhaustive Print Assumptions audit across EVERY Theorem/Lemma/Corollary/Example..."
AUTO_AUDIT="${BUILD_DIR}/AutoAuditAll.v"
{
  echo "From SailspanStage1 Require Import ${MODULES[*]}."
  for mod in "${MODULES[@]}"; do
    grep -E '^[[:space:]]*(Theorem|Lemma|Corollary|Example)[[:space:]]+[A-Za-z0-9_]+' "${BUILD_DIR}/${mod}.v" \
      | awk -v m="${mod}" '{ gsub(/[^A-Za-z0-9_].*/, "", $2); print "Print Assumptions " m "." m "." $2 "." }'
  done
} > "${AUTO_AUDIT}"

EXPECTED_ALL="$(grep -c '^Print Assumptions ' "${AUTO_AUDIT}")"
if [[ "${EXPECTED_ALL}" -lt 80 ]]; then
  echo "error: unexpected low theorem count (${EXPECTED_ALL}); enumeration check failed" >&2
  exit 1
fi

AUTO_OUT="$("${ROCQ_BIN}" compile -q -Q "${BUILD_DIR}" SailspanStage1 "${AUTO_AUDIT}" 2>&1)"
CLOSED_ALL="$(printf '%s\n' "${AUTO_OUT}" | grep -c '^Closed under the global context$' || true)"
NON_CLOSED_ALL="$(printf '%s\n' "${AUTO_OUT}" | grep -v '^Closed under the global context$' | grep -v '^[[:space:]]*$' || true)"

if [[ -n "${NON_CLOSED_ALL}" ]]; then
  echo "error: non-closed assumptions detected in exhaustive audit:" >&2
  printf '%s\n' "${NON_CLOSED_ALL}" >&2
  exit 1
fi
if [[ "${CLOSED_ALL}" -ne "${EXPECTED_ALL}" ]]; then
  echo "error: expected ${EXPECTED_ALL} closed results, got ${CLOSED_ALL}" >&2
  exit 1
fi
echo "      OK: ${CLOSED_ALL}/${EXPECTED_ALL} Theorems/Lemmas/Corollaries are 'Closed under the global context'."

# 5. Also verify curated AuditAssumptions.v compiles cleanly and matches exact count
echo "[5/5] Verifying curated AuditAssumptions.v..."
CURATED_EXPECTED="$(grep -c '^Print Assumptions ' "${BUILD_DIR}/AuditAssumptions.v")"
CURATED_OUT="$("${ROCQ_BIN}" compile -q -Q "${BUILD_DIR}" SailspanStage1 "${BUILD_DIR}/AuditAssumptions.v" 2>&1)"
CURATED_CLOSED="$(printf '%s\n' "${CURATED_OUT}" | grep -c '^Closed under the global context$' || true)"
CURATED_NON_CLOSED="$(printf '%s\n' "${CURATED_OUT}" | grep -v '^Closed under the global context$' | grep -v '^[[:space:]]*$' || true)"

if [[ -n "${CURATED_NON_CLOSED}" || "${CURATED_CLOSED}" -ne "${CURATED_EXPECTED}" ]]; then
  echo "error: curated AuditAssumptions.v check failed (${CURATED_CLOSED}/${CURATED_EXPECTED})" >&2
  printf '%s\n' "${CURATED_NON_CLOSED}" >&2
  exit 1
fi
echo "      OK: ${CURATED_CLOSED}/${CURATED_EXPECTED} curated theorems closed (0 axioms, 0 Admitted)."
echo "ALL STAGE 1 FORMAL PROOF CHECKS PASSED."
