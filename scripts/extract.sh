#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cargo run --locked -p svr-driver -- crates/runtime/src out/driver crates/transform/src/lib.rs
cmp out/driver/owned.json fixtures/m2/owned.json
cmp out/driver/substitution.json fixtures/transform/substitution.json
