# Independent replay

The [verifier](../../experiments/expression-transforms/lean/Transforms/Replay/Targets.lean) chooses arithmetic equalities
under an arbitrary environment. It writes the claims before the Rust tool
runs. Each proof route has its own obligations.

* The rewrite route checks an Alaya derivation with only `Int.add_zero`
  permitted. It needs no theorem about Rust execution.
* The execution route checks the source, input bounds, actual result, call
  depth and theorem ID. It reconstructs both sides of the original claim,
  uses `Transforms.Runtime.correct` and requires the interpreter equation to reduce.
  A mathematically equal answer that the implementation did not produce
  fails this check.

[Polynomial.lean](../../experiments/expression-transforms/proofs/replay/Polynomial.lean) relates the polynomial claim
to its native quantified statement in both directions. Its negative
controls bypass the executable diagnostics. The [fresh-process driver](../../experiments/expression-transforms/tests/replay.py)
also removes the producer before replay and tests a missing theorem, changed
target, invalid representations and insufficient depth. Alaya checks
malformed instructions and references in the shared rewrite checker.

Default acceptance replays the minimal case used by the negative controls
and the polynomial that exercises all constructors. The verifier supplies
the statements. It checks each proposed derivation, so a change in search
order can produce different valid evidence. Use `--replay-only` to
recheck the stored evidence without running a producer.

```sh
lake -d experiments/expression-transforms build svr-check Transforms.Runtime.Correct
cargo build --manifest-path experiments/Cargo.toml --locked -p expression-search
lake -d experiments/expression-transforms env python3 experiments/expression-transforms/tests/replay.py
lake -d experiments/expression-transforms env python3 experiments/expression-transforms/tests/replay.py --replay-only
```

## Replacing the proof of the smart constructor

[The addition branch](../../examples/laws/src/simplify_law.rs) unfolds
simplification, evaluates smart addition, applies the two induction
hypotheses and folds evaluation back up. [The helper](../../examples/laws/src/smart_add.rs)
proves the smart addition equation by cases. Its catalog excludes the
very law it is proving.

[The implementation theorem](../../experiments/expression-transforms/lean/Transforms/Runtime/Correct.lean) checks the
[program](../../experiments/expression-transforms/proofs/simplify_law/program.json) and [evidence text](../../experiments/expression-transforms/proofs/simplify_law/proof.rs)
against an independent mathematical statement. Its dependency audit traces
both branches of the verified helper and excludes the upstream shortcut.
[Provider controls](../../experiments/expression-transforms/tests/ProviderControls.lean) keep the consumer
and permissions fixed. An unavailable provider fails lookup. A provider
with a different statement fails kernel checking. The upstream theorem
can discharge the same assignment in the separate comparison environment.

```sh
lake -d examples/laws build laws-proof
lake -d experiments/expression-transforms build Transforms.Runtime.Correct
cargo build --locked -p alaya
cargo build --manifest-path examples/laws/Cargo.toml --locked
lake -d tests env python3 -m tests.integration.laws.books
lake -d experiments/expression-transforms env lean experiments/expression-transforms/tests/ProviderControls.lean
```

## Measuring the routes

```sh
mkdir -p target
lake -d experiments/expression-transforms env python3 experiments/expression-transforms/tests/replay.py --samples 5 --record target/replay.json
```

`--samples` or `--record` adds the intermediate addition and product
workloads. The harness alternates the routes. Checker time includes validation, kernel
submission, installation and auditing. Process time also includes startup,
imports and decoding. Compare the two shared proof programs and evidence
texts once, then charge each run receipt separately. The reports under
[measurements](../../benchmarks/results) describe earlier experiments. No byte or
timing threshold is required for acceptance. See [runtime semantics](runtime.md)
for the execution assumptions.
