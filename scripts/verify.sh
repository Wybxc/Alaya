#!/usr/bin/env bash
# Each group also runs in a separate CI job on a fresh checkout.
set -euo pipefail
cd "$(dirname "$0")/.."

proofs() (
    lake build
    lake test
    cargo test --locked -p alaya -p alaya-core -p strategies
    cargo check --locked -p alaya --no-default-features
    cargo check --locked -p alaya --no-default-features --features syntax
    lake build alaya-proof
    cargo build --locked -p alaya -p cargo-alaya
    python3 scripts/programs.py
    python3 scripts/books.py
    cargo alaya -p proofs --example definitions --module bounds --no-search
    for suite in controls derivations placement; do
        lake env python3 "scripts/$suite.py"
    done
    mkdir -p target/alaya
    lake env lean --run Checker/Request.lean > target/alaya/claim.json
    cargo run --locked -p strategies --example solve < target/alaya/claim.json > target/alaya/proof.json
    lake exe alaya-check target/alaya/claim.json target/alaya/proof.json
)

core() (
    cargo fmt --all --check
    cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
    cargo clippy --locked -p borrowing --all-targets -- -D warnings
    cargo test --locked -p expression-search -p alaya-macros --features alaya-macros/spec -p substitution
    cargo build --locked -p alaya -p expression-search --bin alaya-elab --bin alaya-solve --bin expression-search
    cargo alaya extract
    cd svr
    bash scripts/build-lean.sh
    lake env python3 scripts/books.py
    lake env lean scripts/CheckAxioms.lean 2>&1 | awk -f scripts/lean-output.awk
    lake env lean scripts/ProviderControls.lean 2>&1 | awk -f scripts/lean-output.awk
    lake env python3 scripts/replay.py
    lake env python3 scripts/compose.py
    python3 scripts/borrowing.py
)

links() (
    cargo fetch --locked
    cargo build --locked -p cargo-alaya
    python3 scripts/modules.py
    cd svr
    lake build svr-link Alaya.Language.Metatheory.Permissions Svr.DependencyAudit Svr.Model.Selection 2>&1 | awk -f scripts/lean-output.awk
    lake env python3 scripts/links.py
)

compiler() (
    cargo build --locked -p cargo-alaya
    python3 svr/scripts/compiler.py
)

comparison() (
    cargo build --locked -p alaya --bin alaya-elab
    cd svr
    lake build svr-proof svr-link LimitExports TypingBook Alaya.Examples.TreeFacts 2>&1 | awk -f scripts/lean-output.awk
    lake env lean scripts/TreeSchema.lean
    lake env python3 scripts/books.py --comparison
    lake env python3 scripts/comparison.py
)

extended() (
    lake build alaya-proof Alaya.Language.Metatheory
    cargo build --locked -p alaya -p cargo-alaya
    python3 scripts/programs.py --differential
    lake env python3 scripts/language.py
)

case "${1:-all}" in
    proofs) proofs ;;
    core) core ;;
    links) links ;;
    compiler) compiler ;;
    comparison) comparison ;;
    extended) extended ;;
    all) proofs; core; links; compiler ;;
    *) echo 'usage: cargo alaya verify [proofs|core|links|compiler|comparison|extended]' >&2; exit 2 ;;
esac
