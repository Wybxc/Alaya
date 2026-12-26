#!/usr/bin/env bash
# Sequence independent kernel-heavy roots on memory-constrained machines.
# The final default build still checks the entire package and all inputs.
set -euo pipefail
cd "$(dirname "$0")/.."

for root in svr-check svr-proof svr-link Svr.Runtime.Reference Svr.Runtime.Correct \
    Svr.Replay.Installed ProofBook TreeBook EvidenceBook WitnessBook CompositionBook FunctionBook CalculationBook StructuralBook InductionBook NestingBook TransformProof ComposeBook LambdaBook TypingBook \
    LimitExports LimitClient LimitLink BorrowExperiment Svr; do
    echo "Building $root"
    lake build "$root"
done
lake build
