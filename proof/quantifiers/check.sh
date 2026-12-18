#!/usr/bin/env bash
# Standalone Rocq 9.2 check. Build only from source in an empty directory.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
version=$(rocq --print-version)
echo "Rocq $version"
[[ ${version%% *} == 9.2 ]]
rocqchk --version

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

modules=(Paths Renaming Residual Boundary Search Unbounded Examples)
libraries=()
for module in "${modules[@]}"; do
  cp "$root/$module.v" .
  echo "Checking $module"
  rocq compile -q -Q . Sailspan.Quantifiers "$module.v"
  libraries+=("Sailspan.Quantifiers.$module")
done

results=(
  equations_exact expand_lets joint_exact guard_coverage
  run_rename equations_rename alpha_rename rename_residual
  matches_exact residual_exact mutual_inclusion clear_exact both_residuals
  settled_exact comparison_exact residual_meaning empty_contract
  outputs_exact member_decidable search_hit search_clear search_both safe_exact
  equivalent_exact different_witness different_exact unknown_exact unknown_reason
  decide_sound checked negation_boundary finite_at_each no_uniform_expansion
)
echo "From Sailspan.Quantifiers Require Import ${modules[*]}." > Audit.v
printf 'Print Assumptions %s.\n' "${results[@]}" >> Audit.v
rocq compile -q -Q . Sailspan.Quantifiers Audit.v | tee assumptions
[[ $(grep -cx 'Closed under the global context' assumptions) == "${#results[@]}" ]]

rocqchk -silent -o -Q . Sailspan.Quantifiers "${libraries[@]}" 2>&1 | tee context
grep -Fq 'Axioms: <none>' context
grep -Fq 'relying on type-in-type: <none>' context
grep -Fq 'relying on unsafe (co)fixpoints: <none>' context
grep -Fq 'whose positivity is assumed: <none>' context
