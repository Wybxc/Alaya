#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cargo run --locked -p svr-driver -- crates/runtime/src out/driver
cmp out/driver/owned.json fixtures/m2/owned.json
