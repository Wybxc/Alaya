#!/usr/bin/env bash
# Limit concurrent memory-heavy kernel checks to one set of targets at a time.
set -euo pipefail
cd "$(dirname "$0")/../.."

build() {
    local package=$1
    shift
    lake -d "$package" build "$@" 2>&1 | awk -f dev/ci/lean-output.awk
}

build examples/laws laws-proof
build experiments/expression-transforms svr-check MoveControls ComposeBook Polynomial TransformProof
build tests Alaya.Language.Metatheory.Acceptance Integration BenchControls ModelControls PointerControls
build tests TreeBook TransportBook
# The borrowing and link runners separately build their client/provider proofs.
