#!/usr/bin/env bash
# Each group also runs in a separate CI job on a fresh checkout.
set -euo pipefail
cd "$(dirname "$0")/.."

examples() (
    python3 -u validation/scripts/examples.py
    python3 -u -m validation.tests.guides
    # These research programs use their own source-linked semantics.
    # Keep their scope explicit and separate from Rust CFG coverage.
    cargo alaya extract
    lake build Validation.Runtime.Correct TransformProof 2>&1 | awk -f validation/scripts/lean-output.awk
    echo 'Checked the recursive simplification and substitution models against their Rust sources.'
)

proofs() (
    lake build
    lake test
    cargo test --locked -p alaya -p alaya-ir -p alaya-elab -p alaya-search -p strategies
    cargo check --locked -p alaya --no-default-features
    cargo check --locked -p alaya --no-default-features --features syntax
    lake build alaya-proof svr-proof Svr.DependencyAudit
    cargo build --locked -p alaya -p cargo-alaya
    python3 scripts/programs.py
    python3 scripts/verification.py
    if ! discovery=$(python3 -m unittest validation.tests.test_examples 2>&1); then
        printf '%s\n' "$discovery" >&2
        exit 1
    fi
    echo 'Checked Cargo workspace discovery and rejection of incomplete example coverage.'
    cargo alaya build -p pure --example inline --release --deny-unverified --locked
    lake env lean tests/programs/Inline.lean
    cargo alaya -p borrowing --lib --deny-unverified --locked
    cargo alaya -p borrowing --lib --features raw --deny-unverified --locked
    python3 scripts/books.py
    cargo alaya -p proofs --example definitions --module bounds --no-search
    for suite in controls derivations placement; do
        lake env python3 "scripts/$suite.py"
    done
    mkdir -p target/alaya
    lake env lean --run validation/lean/Validation/Checker/Request.lean > target/alaya/claim.json
    cargo run --locked -p strategies --bin solve < target/alaya/claim.json > target/alaya/proof.json
    lake exe alaya-check target/alaya/claim.json target/alaya/proof.json
)

core() (
    cargo fmt --all --check
    cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
    cargo clippy --locked -p borrowing --all-targets -- -D warnings
    cargo test --locked -p expression-search -p alaya-macros --features alaya-macros/spec -p validation-tests
    cargo build --locked -p alaya -p expression-search --bin alaya-elab --bin alaya-solve --bin expression-search
    cargo alaya extract
    python3 validation/scripts/borrowing.py
    bash validation/scripts/build-lean.sh
    lake env python3 validation/scripts/books.py
    lake env lean validation/tests/CheckAxioms.lean 2>&1 | awk -f validation/scripts/lean-output.awk
    lake env lean validation/tests/ProviderControls.lean 2>&1 | awk -f validation/scripts/lean-output.awk
    lake env python3 validation/scripts/replay.py
    lake env python3 validation/scripts/compose.py
)

links() (
    cargo fetch --locked
    cargo build --locked -p cargo-alaya
    python3 scripts/modules.py
    lake build svr-link Alaya.Language.Metatheory.Permissions Svr.DependencyAudit Validation.Model.Selection 2>&1 | awk -f validation/scripts/lean-output.awk
    lake env python3 validation/scripts/links.py
)

compiler() (
    cargo build --locked -p cargo-alaya -p alaya-validation
    python3 validation/scripts/compiler.py
)

comparison() (
    cargo build --locked -p alaya --bin alaya-elab
    lake build svr-proof svr-link LimitExports TypingBook Validation.Math.TreeFacts 2>&1 | awk -f validation/scripts/lean-output.awk
    lake env lean validation/tests/TreeSchema.lean
    lake env python3 validation/scripts/books.py --comparison
    lake env python3 validation/scripts/comparison.py
)

extended() (
    lake build alaya-proof svr-proof Svr.Semantics Alaya.Language.Metatheory
    cargo build --locked -p alaya -p cargo-alaya
    python3 scripts/programs.py --differential
    lake env python3 scripts/language.py
)

case "${1:-all}" in
    examples) examples ;;
    proofs) proofs ;;
    core) core ;;
    links) links ;;
    compiler) compiler ;;
    comparison) comparison ;;
    extended) extended ;;
    all) examples; proofs; core; links; compiler ;;
    *) echo 'usage: cargo alaya verify [examples|proofs|core|links|compiler|comparison|extended]' >&2; exit 2 ;;
esac
