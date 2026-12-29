#!/usr/bin/env bash
# Limit fan-out between memory-heavy kernel checks. No second default build.
set -euo pipefail
cd "$(dirname "$0")/../.."

build() {
    lake build "$@" 2>&1 | awk -f validation/scripts/lean-output.awk
}

build svr-check svr-proof Alaya.Language.Metatheory.Acceptance
build Validation ValidationTests BorrowExperiment ComposeBook Polynomial
build TreeBook TransportBook
# The link test compiles the actual LimitLink root in isolated public and
# private environments. Use `lake build LimitLink` for the reviewed inputs.
