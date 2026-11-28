#!/usr/bin/env bash
set -euo pipefail

adapter=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd -- "$adapter/.." && pwd)
if [[ $# != 1 ]]; then
  echo "usage: $0 output.ir" >&2
  exit 2
fi
: "${SAIL:?Set SAIL to the pinned Sail executable}"
: "${ISLA_PLUGIN:?Set ISLA_PLUGIN to the pinned Isla exporter}"
out="$(cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "${1%.ir}")"
cd -- "$repo/third_party/sail-ebpf/model"

files=$("$SAIL" --all-modules --list-files-separated ' ' ebpf.sail_project)
read -r -a sources <<< "$files"
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
patch -s -o "$temp/program.sail" program/program.sail < "$adapter/lddw-words.patch"
for i in "${!sources[@]}"; do
  if [[ "${sources[i]}" == program/program.sail ]]; then
    sources[i]="$temp/program.sail"
  fi
done
"$SAIL" --plugin "$ISLA_PLUGIN" --isla \
  --isla-preserve sailspan_footprint --isla-preserve sailspan_wide_footprint \
  --strict-var --strict-bitvector --strict-exponentials --no-memo-z3 \
  "${sources[@]}" "$adapter/footprint.sail" -o "$out"
{
  "$SAIL" --version
  git -C "$repo" ls-tree HEAD -- third_party/isla third_party/isla-exporter third_party/islaris third_party/sail-ebpf
  rg -F 'isla-lang.dev' "$repo/third_party/islaris/islaris.opam"
  shasum -a 256 "$out.ir" "$SAIL" "$ISLA_PLUGIN" "$adapter/footprint.sail" "$adapter/lddw-words.patch"
} > "$out.ir.manifest"
