#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cargo run --locked -p svr-driver -- crates/runtime/src out/driver crates/transform/src/lib.rs
cargo run --locked -p svr-spec -- models > out/driver/models.json
cargo run --locked -p svr-spec -- selectors > out/driver/selectors.json
python3 - <<'PYTHON'
import json
from pathlib import Path

for path in ("m2/owned.json", "transform/substitution.json", "models.json", "selectors.json"):
    expected = Path("fixtures") / path
    actual = Path("out/driver") / expected.name
    if json.loads(actual.read_text()) != json.loads(expected.read_text()):
        raise SystemExit(f"{expected} differs from the current Rust declarations in {actual}")
PYTHON
