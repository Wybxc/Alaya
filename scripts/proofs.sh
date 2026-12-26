#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --locked -p svr-proof -p svr-examples
lake build svr-proof svr-link LimitExports
dir=out/fundamentals
mkdir -p "$dir"
check=.lake/build/bin/svr-proof
"$check" catalog > "$dir/profile.json"
target/debug/svr-examples "$dir/profile.json" > "$dir/embedded.json"
target/debug/svr-elab "$dir/profile.json" crates/examples/src/core.rs > "$dir/program.json"
cmp "$dir/embedded.json" "$dir/program.json"
cmp "$dir/program.json" proofs/fundamentals/program.json
"$check" plan "$dir/program.json" > "$dir/jobs.json"
target/debug/svr-solve "$dir/jobs.json" > "$dir/evidence.json"
cmp "$dir/evidence.json" proofs/fundamentals/evidence.json
lake env "$check" check "$dir/program.json" "$dir/evidence.json"
lake env python3 scripts/proof_tests.py

dir=out/simplification
mkdir -p "$dir"
"$check" catalog > "$dir/profile.json"
target/debug/svr-examples "$dir/profile.json" simplification > "$dir/embedded.json"
target/debug/svr-elab "$dir/profile.json" crates/examples/src/simplification.rs > "$dir/program.json"
cmp "$dir/embedded.json" "$dir/program.json"
cmp fixtures/m2/law.program.json "$dir/program.json"
"$check" plan "$dir/program.json" > "$dir/jobs.json"
target/debug/svr-solve "$dir/jobs.json" > "$dir/evidence.json"
cmp fixtures/m2/law.evidence.json "$dir/evidence.json"
"$check" source "$dir/evidence.json" > "$dir/law.proof.rs"
cmp fixtures/m2/law.proof.rs "$dir/law.proof.rs"
lake env "$check" check "$dir/program.json" "$dir/evidence.json" > "$dir/report.json"
python3 scripts/check_law.py
lake env python3 scripts/closed.py
lake env python3 scripts/closed_module.py
lake env lean "$PWD/scripts/ProviderControls.lean" 2>&1 | awk -f scripts/lean-output.awk

dir=out/lambda
mkdir -p "$dir"
"$check" --profile stlc catalog > "$dir/profile.json"
target/debug/svr-elab "$dir/profile.json" crates/examples/src/stlc.rs > "$dir/program.json"
cmp "$dir/program.json" proofs/lambda/program.json
"$check" --profile stlc plan "$dir/program.json" > "$dir/jobs.json"
target/debug/svr-solve "$dir/jobs.json" > "$dir/evidence.json"
cmp "$dir/evidence.json" proofs/lambda/evidence.json
lake env "$check" --profile stlc check "$dir/program.json" "$dir/evidence.json" > "$dir/report.json"
lake env python3 scripts/stlc_tests.py

dir=out/trees
mkdir -p "$dir"
"$check" --profile trees catalog > "$dir/profile.json"
target/debug/svr-elab "$dir/profile.json" crates/examples/src/trees.rs > "$dir/program.json"
cmp "$dir/program.json" proofs/trees/program.json
"$check" --profile trees plan "$dir/program.json" > "$dir/jobs.json"
target/debug/svr-solve "$dir/jobs.json" > "$dir/evidence.json"
cmp "$dir/evidence.json" proofs/trees/evidence.json
lake env "$check" --profile trees check "$dir/program.json" "$dir/evidence.json" > "$dir/report.json"

lake env python3 scripts/authored.py
lake env python3 scripts/witness.py
lake env python3 scripts/composition.py
lake env python3 scripts/programs.py
lake env python3 scripts/functions.py
lake env python3 scripts/policies.py
lake env python3 scripts/calculations.py
lake env python3 scripts/structural.py
lake env python3 scripts/induction.py
lake env python3 scripts/typing_proofs.py
lake env python3 scripts/nesting.py
lake env python3 scripts/styles.py
