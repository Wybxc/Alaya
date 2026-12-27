#!/usr/bin/env bash
# Run one independent acceptance group or all the regular checks locally.
set -euo pipefail
cd "$(dirname "$0")/.."

core() {
    cargo fmt --all --check
    cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
    cargo clippy --locked -p svr-borrow --all-targets -- -D warnings
    # m3 exercises both providers and the same generic trait client.
    cargo test --workspace --all-features --locked --exclude svr-borrow --exclude svr-spec
    cargo build --locked -p alaya -p svr-examples -p svr-search --bin alaya-elab --bin alaya-solve --bin svr-search
    bash scripts/extract.sh
    bash scripts/build-lean.sh
    python3 scripts/check_pins.py
    lake env python3 scripts/books.py
    lake env lean scripts/CheckAxioms.lean 2>&1 | awk -f scripts/lean-output.awk
    lake env lean scripts/ProviderControls.lean 2>&1 | awk -f scripts/lean-output.awk
    lake env python3 scripts/m2.py
    lake env python3 scripts/compose.py
    python3 scripts/m3.py
}

links() {
    cargo fetch --locked
    lake build svr-link Alaya.Language.Permissions Svr.DependencyAudit Svr.Model.Selection 2>&1 | awk -f scripts/lean-output.awk
    python3 scripts/check_pins.py
    lake env python3 scripts/m4.py
}

comparison() {
    cargo build --locked -p alaya -p svr-examples --bin alaya-elab
    lake build svr-proof svr-link LimitExports TypingBook Alaya.Examples.TreeFacts 2>&1 | awk -f scripts/lean-output.awk
    lake env lean scripts/TreeSchema.lean
    lake env python3 scripts/books.py --comparison
    lake env python3 scripts/comparison.py
}

case "${1:-all}" in
    core) core ;;
    links) links ;;
    comparison) comparison ;;
    compiler) python3 scripts/compiler.py ;;
    all) core; links ;;
    *) echo 'usage: bash scripts/verify.sh [core|links|compiler|comparison|all]' >&2; exit 2 ;;
esac
