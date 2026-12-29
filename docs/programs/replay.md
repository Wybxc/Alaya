# Independent replay

The [verifier](../../validation/lean/Validation/Replay/Targets.lean) chooses arithmetic equalities
under an arbitrary environment. It writes the claims before the Rust tool
runs. Each proof route has its own obligations.

* The rewrite route checks an Alaya derivation with only `Int.add_zero`
  permitted. It needs no theorem about Rust execution.
* The execution route checks the source, input bounds, actual result, call
  depth and theorem ID. It reconstructs both sides of the original claim,
  uses `Svr.Owned.correct` and requires the interpreter equation to reduce.
  A mathematically equal answer that the implementation did not produce
  fails this check.

[Polynomial.lean](../../validation/proofs/replay/Polynomial.lean) relates the polynomial claim
to its native quantified statement in both directions. Its negative
controls bypass the executable diagnostics. The [fresh-process driver](../../validation/scripts/replay.py)
also removes the producer before replay and tests a missing theorem, changed
target, invalid representations and insufficient depth. Alaya checks
malformed instructions and references in the shared rewrite checker.

Default acceptance replays the minimal case used by the negative controls
and the polynomial that exercises all constructors. The verifier supplies
the statements. It checks each proposed derivation, so a change in search
order can produce different valid evidence. Use `--replay-only` to
recheck the stored evidence without running a producer.

```sh
lake build svr-check
cargo build --locked -p expression-search
lake env python3 validation/scripts/replay.py
lake env python3 validation/scripts/replay.py --replay-only
```

## Replacing the proof of the smart constructor

[The addition branch](../../examples/laws/src/simplify_law.rs) unfolds
simplification, evaluates smart addition, applies the two induction
hypotheses and folds evaluation back up. [The helper](../../examples/laws/src/smart_add.rs)
proves the smart addition equation by cases. Its catalog excludes the
very law it is proving.

[The implementation theorem](../../validation/lean/Validation/Runtime/Correct.lean) checks the
[program](../../validation/proofs/simplify_law/program.json) and [evidence text](../../validation/proofs/simplify_law/proof.rs)
against an independent mathematical statement. Its dependency audit traces
both branches of the verified helper and excludes the upstream shortcut.
[Provider controls](../../validation/tests/ProviderControls.lean) keep the consumer
and permissions fixed. An unavailable provider fails lookup. A provider
with a different statement fails kernel checking. The upstream theorem
can discharge the same assignment in the separate comparison environment.

```sh
lake build svr-proof Validation.Runtime.Correct
cargo build --locked -p alaya -p laws
lake env python3 validation/scripts/books.py
lake env lean validation/tests/ProviderControls.lean
```

## Measuring the routes

```sh
mkdir -p out
lake env python3 validation/scripts/replay.py --samples 5 --record out/replay.json
```

`--samples` or `--record` adds the intermediate addition and product
workloads. The harness alternates the routes. Checker time includes validation, kernel
submission, installation and auditing. Process time also includes startup,
imports and decoding. Compare the two shared proof programs and evidence
texts once, then charge each run receipt separately. The reports under
[measurements](../../validation/measurements) describe earlier experiments. No byte or
timing threshold is required for acceptance. See [runtime semantics](runtime.md)
for the execution assumptions.
