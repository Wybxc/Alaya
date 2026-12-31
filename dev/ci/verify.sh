#!/usr/bin/env bash
# Each group is runnable independently on a clean checkout.
set -euo pipefail
cd "$(dirname "$0")/../.."

# Each independent Cargo workspace owns its locked dependency versions.
# Warm the registry before tests stage sources and disable network access.
fetch() {
    local manifest
    for manifest in "$@"; do
        cargo fetch --locked --manifest-path "$manifest/Cargo.toml"
    done
}

tests_env() {
    lake -d tests env "$@" 2>&1 | awk -f dev/ci/lean-output.awk
}

examples() (
    python3 -u -m tests.integration.examples.verify
    python3 -u -m tests.integration.examples.guides
    python3 -m unittest tests.integration.examples.test_examples
)

proofs() (
    lake build
    lake -d tests test
    # The standalone replay files must use the same Lake packages as these imports.
    lake -d tests build test-batch Svr.DependencyAudit Noel.Carol.Tactics
    lake -d examples/laws build laws-proof
    cargo test --workspace --all-features --locked
    cargo check --locked -p alaya --no-default-features
    cargo check --locked -p alaya --no-default-features --features syntax
    cargo build --locked -p alaya -p cargo-alaya
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example inline --release --deny-unverified --locked
    tests_env lean tests/differential/programs/Inline.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example correctness --release --deny-unverified --locked
    tests_env lean tests/differential/programs/Correctness.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example recursion --release --deny-unverified --locked
    tests_env lean tests/differential/programs/Recursion.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example partial_move --release --deny-unverified --locked
    tests_env lean tests/differential/programs/PartialMove.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example arrays --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Arrays.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example shared --release --deny-unverified --locked
    tests_env lean tests/differential/programs/Shared.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example atomics --release --deny-unverified --locked
    tests_env lean tests/differential/programs/Atomics.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example captures --release --deny-unverified --locked
    tests_env lean tests/differential/programs/Captures.lean
    cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example map --release --deny-unverified --locked
    tests_env lean tests/differential/programs/Map.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example transfer --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Spatial.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example inline_proofs --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Local.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example operations --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Operations.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example replace --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Replace.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example shared_slices --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/SharedSlices.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example mixed --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Mixed.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example mixed_loop --release --deny-unverified --no-search --locked
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example serve --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Serve.lean
    tests_env lean tests/differential/programs/MixedLoop.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example scan --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Scan.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example map_into --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/MapInto.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example buffer --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Buffer.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example mini_vec --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/MiniVec.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example reverse --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Predicates.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example owned --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Owned.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example first_mut --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/FirstMut.lean
    cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example boxes --release --deny-unverified --no-search --locked
    tests_env lean tests/differential/programs/Boxes.lean
    tests_env lean tests/differential/programs/BadPredicates.lean
    tests_env python3 -u -m tests.differential.programs.predicates
    tests_env python3 -u -m tests.differential.programs.spatial_calls
    tests_env python3 -u -m tests.integration.language.books
    cargo alaya --manifest-path examples/proofs/Cargo.toml --example definitions --module bounds --no-search --locked
    for suite in controls derivations placement spatial segments inline judgments; do
        tests_env python3 -u -m "tests.integration.language.$suite"
    done
)

regression() (
    cargo build --locked -p alaya -p cargo-alaya
    lake build alaya-proof Svr.DependencyAudit
    python3 -u -m tests.regression.verification
    python3 -u -m tests.differential.programs.verify
    python3 -u -m tests.differential.programs.operations
    python3 -u -m tests.differential.programs.layout
    local borrowing=(--manifest-path examples/borrowing/Cargo.toml --lib --deny-unverified --locked)
    cargo alaya "${borrowing[@]}"
    cargo alaya "${borrowing[@]}" --features raw
)

extract() (
    cargo run --locked --manifest-path tests/Cargo.toml -p compiler-probe
)

core() (
    for dir in . dev/xtask examples examples/laws examples/limits examples/search-tree tests; do
        cargo fmt --all --manifest-path "$dir/Cargo.toml" --check
        cargo clippy --workspace --all-targets --all-features --locked --manifest-path "$dir/Cargo.toml" -- -D warnings
    done
    cargo clippy --locked --manifest-path examples/Cargo.toml -p borrowing --all-targets -- -D warnings
    cargo test --locked --manifest-path tests/Cargo.toml -p integration-tests
    cargo build --locked -p alaya --bin alaya-elab --bin alaya-solve
    extract
    python3 -u -m tests.integration.borrowing.verify
    bash dev/ci/build-lean.sh
    tests_env python3 -u -m tests.integration.laws.books
    tests_env lean tests/lean/CheckAxioms.lean
)

links() (
    fetch . tests examples/search-tree examples/limits
    cargo build --locked -p cargo-alaya
    python3 -u -m tests.integration.modules
    lake -d tests build svr-link Alaya.Language.Metatheory.Permissions Svr.DependencyAudit CompilerTest.Selection 2>&1 | awk -f dev/ci/lean-output.awk
    tests_env python3 -u -m tests.integration.limits.verify
)

compiler() (
    fetch . examples examples/laws tests
    cargo build --locked -p cargo-alaya
    cargo build --locked --manifest-path tests/Cargo.toml -p compiler-probe
    python3 -u -m tests.differential.compiler.verify
)

isolation() (
    python3 -u -m tests.regression.layers
    python3 -u -m tests.regression.isolation 2>&1 | awk -f dev/ci/lean-output.awk
)

comparison() (
    cargo build --locked -p alaya --bin alaya-elab
    lake -d examples/laws build laws-proof
    lake -d tests build svr-link LimitExports TypingBook Support.TreeFacts 2>&1 | awk -f dev/ci/lean-output.awk
    tests_env lean tests/integration/laws/TreeSchema.lean
    tests_env python3 -u -m tests.integration.laws.books --comparison
    tests_env python3 -u -m tests.integration.laws.comparison
)

extended() (
    lake build alaya-proof Svr.Semantics Alaya.Language.Metatheory
    lake -d examples/laws build laws-proof
    cargo build --locked -p alaya -p cargo-alaya
    python3 -u -m tests.differential.programs.verify --differential
    tests_env python3 -u -m tests.integration.language.language
    lake build Svr.DependencyAudit
    lake -d tests build SvrTest.Chain
    tests_env python3 -u -m tests.differential.programs.roundtrip
)

case "$1" in
    examples|proofs|core|links|compiler|regression|isolation|comparison|extended|extract) "$1" ;;
    all) isolation; compiler; examples; proofs; regression; core; links ;;
    *) echo "Unknown group '$1'. See cargo xtask help." >&2; exit 2 ;;
esac
