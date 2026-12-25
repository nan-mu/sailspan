#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: scripts/verify_all.sh [--with-rocq] [--with-ignored]
  Default         Run locked Rust tests for Sailspan and tools/cert-check.
  --with-rocq     Check five proof suites and the Rust/OCaml differential test
                  (Rocq 9.2, Stdlib and ocamlc).
  --with-ignored  Also run the exhaustive Rust oracles in release mode.
                  Set SAILSPAN_STAGE2_HOST and SAILSPAN_STAGE2_EFFECTS together
                  to include read-only archive replay. No QEMU guest is started.
EOF
}

with_rocq=false
with_ignored=false
for option in "$@"; do
    case "$option" in
        --with-rocq) with_rocq=true ;;
        --with-ignored) with_ignored=true ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown option: $option" >&2; usage >&2; exit 2 ;;
    esac
done

cd "$(dirname "${BASH_SOURCE[0]}")/.."
if "$with_rocq"; then
    if ! command -v rocq >/dev/null && [[ -x "$HOME/.opam/sf/bin/rocq" ]]; then
        export PATH="$HOME/.opam/sf/bin:$PATH"
    fi
    for tool in rocq ocamlc; do
        if ! command -v "$tool" >/dev/null; then
            echo "Missing $tool. Activate an opam switch with Rocq 9.2, Stdlib and OCaml." >&2
            exit 1
        fi
    done
fi

# Keep both Cargo builds out of the checkout unless the caller selects a cache.
if [[ -z "${CARGO_TARGET_DIR:-}" ]]; then
    build=$(mktemp -d)
    trap 'rm -rf "$build"' EXIT
    export CARGO_TARGET_DIR="$build"
fi
export RUST_MIN_STACK="${RUST_MIN_STACK:-33554432}"

echo '== Sailspan =='
cargo test --locked
echo '== Standalone certificate checker =='
cargo test --locked --manifest-path tools/cert-check/Cargo.toml

if "$with_rocq"; then
    echo '== Stage 1 =='
    ./proof/stage1/check.sh
    echo '== Stage 2, Sail model, end-to-end, checker and Rust/OCaml differential =='
    # Stage 2 is a Rust harness. The other three targets invoke their own
    # proof/{sail-model,end-to-end,checker}/check.sh in temporary directories.
    cargo test --locked --test stage2_proofs --test sail_model_proofs \
        --test end_to_end_proofs --test cert_checker -- --ignored --nocapture --test-threads=1
fi

if "$with_ignored"; then
    echo '== Exhaustive Rust oracles =='
    cargo test --locked --release --lib --test tree_verification -- --ignored --nocapture
    if [[ -n "${SAILSPAN_STAGE2_HOST:-}" && -n "${SAILSPAN_STAGE2_EFFECTS:-}" ]]; then
        echo '== Archived effects reports and marker controls =='
        cargo test --locked --release --example stage2_archive -- --ignored --nocapture --test-threads=1
    else
        echo 'Skipping archive replay. Set both SAILSPAN_STAGE2_HOST and SAILSPAN_STAGE2_EFFECTS to enable it.'
    fi
fi
