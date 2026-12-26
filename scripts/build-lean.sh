#!/usr/bin/env bash
# Sequence independent kernel-heavy roots on memory-constrained machines.
# The final default build still checks the entire package and all inputs.
set -euo pipefail
cd "$(dirname "$0")/.."

for root in svr-check svr-proof svr-link Svr.Runtime.Reference Svr.Runtime.Correct \
    Svr.Replay.Installed ProofBook TreeBook EvidenceBook WitnessBook CompositionBook FunctionBook CalculationBook BranchBook StructuralBook CaptureBook DecisionBook InductionBook EnvironmentBook FocusedBook NestingBook ReplacementBook TransformProof ComposeBook LambdaBook TypingBook TransportBook \
    LimitExports LimitClient LimitLink BorrowExperiment Svr; do
    echo "Building $root"
    lake build "$root" 2>&1 | awk -f scripts/lean-output.awk
done
lake build 2>&1 | awk -f scripts/lean-output.awk
