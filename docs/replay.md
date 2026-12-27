# Independent replay

The [verifier](../Svr/Replay/Targets.lean) chooses arithmetic equalities
under an arbitrary environment. It writes the claims before the Rust tool
runs. Each proof route has its own obligations.

* The rewrite route checks an Alaya derivation with only `Int.add_zero`
  permitted. It needs no theorem about Rust execution.
* The execution route checks the source, input bounds, actual result, call
  depth and theorem ID. It reconstructs both sides of the original claim,
  uses `Svr.Owned.correct` and requires the interpreter equation to reduce.
  A mathematically equal answer that the implementation did not produce
  fails this check.

[Installed.lean](../Svr/Replay/Installed.lean) relates the polynomial claim
to its native quantified statement in both directions. Its negative
controls bypass the executable diagnostics. The [fresh-process driver](../scripts/m2.py)
also removes the producer before replay and tests a missing theorem, changed
target, invalid representations and insufficient depth. Alaya checks
malformed instructions and references in the shared rewrite checker.

```sh
lake build svr-check
cargo build --locked -p svr-search
lake env python3 scripts/m2.py
lake env python3 scripts/m2.py --replay-only
```

## Replacing the proof of the smart constructor

[The addition branch](../crates/examples/src/simplify_law.rs) unfolds
simplification, evaluates smart addition, applies the two induction
hypotheses and folds evaluation back up. [The helper](../crates/examples/src/smart_add.rs)
proves the smart addition equation by cases. Its catalog excludes the
very law it is proving.

[The implementation theorem](../Svr/Runtime/Correct.lean) checks the
[program](../fixtures/m2/explicit.program.json) and [evidence text](../fixtures/m2/explicit.proof.rs)
against an independent mathematical statement. Its dependency audit traces
both branches of the verified helper and excludes the upstream shortcut.
[Provider controls](../scripts/ProviderControls.lean) keep the consumer
and permissions fixed. An unavailable provider fails lookup. A provider
with a different statement fails kernel checking. The upstream theorem
can discharge the same assignment in the separate comparison environment.

```sh
lake build svr-proof Svr.Runtime.Correct
cargo build --locked -p alaya -p svr-examples
lake env python3 scripts/books.py
lake env lean scripts/ProviderControls.lean
```

## Measuring the routes

```sh
mkdir -p out
lake env python3 scripts/m2.py --samples 5 --record out/m2.json
```

The harness alternates the routes. Checker time includes validation, kernel
submission, installation and auditing. Process time also includes startup,
imports and decoding. Compare the two shared proof programs and evidence
texts once, then charge each run receipt separately. The reports under
[measurements](../measurements) describe earlier experiments. No byte or
timing threshold is required for acceptance. See [runtime semantics](runtime.md)
for the execution assumptions.
