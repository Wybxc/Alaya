#!/usr/bin/env bash
# Limit fan-out between memory-heavy kernel checks. No second default build.
set -euo pipefail
cd "$(dirname "$0")/.."

build() {
    lake build "$@" 2>&1 | awk -f scripts/lean-output.awk
}

build svr-check svr-proof Alaya.Language.Acceptance
build Svr BorrowExperiment ComposeBook
build TreeBook TransportBook
# The M4 test compiles the actual LimitLink root in isolated public and
# private environments. A plain lake build can also install it offline.
