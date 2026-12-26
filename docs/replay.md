# Independent replay

The four [targets](../Svr/Replay/Targets.lean) are arithmetic equalities under
a universally quantified environment. The test runner asks the verifier to
write those inputs. Search does not supply a claim or select the verification
route.

* The rewrite route checks an Alaya derivation with only `Int.add_zero` in
  the allowlist. It proves equality independently of the Rust execution.
* On the run route the Rust tool reifies the left side, executes
  `svr_runtime::simplifier::simplify`, and submits the input, returned tree,
  call depth and theorem ID. The checker reconstructs both sides with exact
  syntax comparison. It builds a proof term applying `Svr.Owned.correct`
  through `use_run`. Reflexivity must typecheck at the representation test
  and the concrete interpreter equation. The expected type is the **original**
  `Alaya.Proof.Claim.holds Alaya.Collections.lib claim`. Its reduction runs
  Alaya's type and scope checks and uses its denotation. Host equality tests
  provide early diagnostics only.

[Installed.lean](../Svr/Replay/Installed.lean) makes the two proofs available
as Lean theorems. It checks the polynomial goal against a native quantified
proposition in both directions and inspects the execution proof for the
implementation theorem. Its kernel-only negative controls bypass all early
diagnostics, including the native execution check. The cases include a
mathematically equivalent output that this implementation never returned.
In the isolated CLI test the module defining the implementation theorem is
also omitted from a fresh import environment. A missing entry must be
reported, while the rewrite route works in that environment.

## Shared proof

Start with the [Rust induction](../crates/examples/src/simplify_law.rs).
The addition case has four lines. It unfolds simplification, evaluates
the smart constructor, uses the two smaller calls, and folds evaluation
back up. The second line accounts for dropping the simplified right
child when it is zero.

[Correct.lean](../Svr/Runtime/Correct.lean) now reads a completely explicit
proof program. It requires the canonical text of the derivations determined
by that program and independently rechecks those derivations. The verifier
owns a [catalog of twelve rules](../Svr/Runtime/Law.lean). The law uses ten.
There is no `eval_simplify` assumption. The [old proof](../crates/examples/src/simplification.rs)
is an independently replayed comparison. See the [five full scripts](../corpus/simplifier/README.md).

| Once per shared law | Original search script | Installed explicit script |
| --- | ---: | ---: |
| Fixed program IR, bytes | 1,300 | [9,692](../fixtures/m2/explicit.program.json) |
| Canonical Rust evidence, bytes | 11,628 | [3,894](../fixtures/m2/explicit.proof.rs) |
| JSON for round-trip tests, bytes | 12,367 | [3,835](../fixtures/m2/explicit.evidence.json) |
| Checked obligations | 4 | 16 |
| Solver requests | 4 | 0 |

The JSON receipt is a test output. Only the first two rows enter the
implementation proof. The explicit version moves work into program IR,
so the evidence size alone would be a misleading comparison. Neither
file is sent with a per-run certificate.

```sh
lake build svr-proof Svr.Runtime.Correct
cargo build --locked -p svr-proof -p svr-examples
lake env python3 scripts/closed.py
```

[The test](../scripts/closed.py) recreates both inputs, checks them with
no executable search path and also checks a different valid proof of the
same statement. Interchanging their evidence fails. Changing both files
to agree on an ill-typed proof still fails in Alaya. The [Lean results](expressions.md#one-explicit-program)
explain what is recovered from a successful check.

## Replacing the proof of the smart constructor

Read the [helper](../crates/examples/src/smart_add.rs) alongside the
[consumer](../crates/examples/src/simplify_law.rs). The helper's `if`
tests the syntax of its right argument. Its small `vanished` calculation
explains why a literal zero contributes nothing to the sum.
The consumer needs neither branch. It uses the equality through the
same `Expr::eval_smartAdd()` call in both experiments.

* The `zero` profile provides only the [constructor equations](../Svr/Runtime/Smart.lean)
  for dropping a literal zero and keeping another tree, an integer
  identity, evaluation equations and structural rules.
  `Smart.no_shortcut` excludes `Expr.eval_smartAdd`. No sibling proof
  or simplifier theorem is registered. See [five versions](../corpus/zero/README.md).
* [SmartProof](../Svr/Runtime/SmartProof.lean) uses `checkClosed` on the
  [helper program](../proofs/smart_add/program.json) and its
  [canonical Rust proof](../proofs/smart_add/proof.rs), then binds
  the resulting theorem to the public rule. The helper uses 7,654 bytes
  of fixed program IR and 2,722 bytes of evidence. Its 2,582-byte JSON
  receipt is for round-trip testing. The two checked programs together
  use 23,962 shared input bytes, with 11 and 16 obligations respectively.
* `simplify` selects this provider. `simplify-baseline` selects the
  earlier theorem in Alaya. [`Basis.provider_catalog`](../Svr/Proof/Provider.lean)
  proves equality of the public profile JSON for any such change of
  native name. `provider_rules` preserves every ID, type parameter count
  and proposition. Neither theorem guarantees that a replacement exists
  or has the right type. Every consumer is checked anew.
* The executable comparison reproduces the same Rust input, 48,835-byte
  plan, permissions and canonical proof with both providers.
  [The separate process](../scripts/ProviderControls.lean) deliberately
  lacks the new provider but has the original theorem. Selecting the
  missing name fails. Binding the right ID to `keep_add` fails at the
  kernel on the addition row. The original provider still succeeds.
* [The declaration audit](../scripts/CheckAxioms.lean) follows the actual
  dependencies of the execution and substitution examples through
  `Svr.Owned.correct`, both constructor equations and the checked helper.
  It excludes the original `evalSmartAdd`. The per-rewrite polynomial
  proof is checked for independence from both providers and the runtime
  theorem. This dependency inspection is an executable check in Lean.

```sh
lake env lean scripts/ProviderControls.lean
lake env python3 scripts/styles.py zero simplifier
```

## Measurement with the linked helper

The [recorded runs](../measurements/m2-linked.json) use the public
[provider experiment](https://github.com/Wybxc/self-verified-rust/commit/a48325964b74031b675b8ff50323da21c1a0273e)
on Darwin arm64 with Lean 4.34.1. The producer ran once and was removed.
For each claim the harness alternated the routes across five trials.
Each trial ran in its own process with a restricted executable path.
Other builds and tests were running on this machine, so these medians
describe this sample only. Check time includes validation, kernel
submission, installation and dependency audit. Process time also
includes startup, decoding and imports. Both columns are in milliseconds.

| Goal | Input → output nodes | Claim bytes | Rewrite bytes | Run bytes | Rewrite check / process | Run check / process |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| single | 3 → 1 | 484 | 714 | 79 | 480.91 / 1096.11 | 485.83 / 1093.66 |
| addition | 9 → 3 | 904 | 3985 | 135 | 664.19 / 1493.18 | 665.47 / 1516.99 |
| product | 9 → 3 | 1129 | 5464 | 137 | 579.41 / 1252.16 | 654.17 / 1311.55 |
| polynomial | 23 → 7 | 2000 | 24712 | 263 | 754.36 / 1477.78 | 788.77 / 1550.70 |

For the polynomial, charging both shared program inputs once gives
24,225 bytes on the run route, compared with 24,712 bytes for the
rewrite certificate. This comparison omits the common claim and the
size of the checker, extracted program and compiled proofs. It describes
the evidence interface only. Timing excludes producing the receipts
and building the shared theorems. The shorter per-goal evidence did
not yield lower median check times here. The audited assumptions on
both paths were `propext`, `Quot.sound` and `Classical.choice`. The
[execution assumptions](runtime.md) still apply to the run route.

```sh
cargo build -p svr-search --locked
lake env python3 scripts/m2.py --samples 5 --record out/m2-linked.json
```

## Earlier measurement

Before the switch to the explicit script, the recorded [samples](../measurements/m2.json) were taken on Apple Silicon
with the checker and Rust proof program from `b9a3c64`. Each check used an isolated process with an
empty executable search directory and the same independently supplied claim.
The order alternated across five trials. Times below are medians in ms.
Check time covers validation, kernel submission, installation and dependency
audit. Process time additionally covers startup, file decoding and imports.

| Goal | Input → output nodes | Claim bytes | Rewrite bytes | Run bytes | Rewrite check / process | Run check / process |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| single | 3 → 1 | 484 | 714 | 79 | 297.49 / 680.55 | 306.08 / 689.25 |
| addition | 9 → 3 | 904 | 3985 | 135 | 331.09 / 715.62 | 342.88 / 727.34 |
| product | 9 → 3 | 1129 | 5464 | 137 | 356.74 / 740.61 | 363.92 / 751.42 |
| polynomial | 23 → 7 | 2000 | 24712 | 263 | 386.76 / 780.25 | 401.43 / 792.81 |

The run path saves per-goal bytes. It was slightly slower here. Shared costs
include 1,300 bytes of fixed model Proof IR, 12,367 bytes of model
evidence, and compiling the implementation proofs once. The [older
samples](../measurements/m2-upstream.json) from `cc467bc` used a separate
13,168-byte upstream derivation. Neither compilation nor producer time is
charged to a replay.
Both routes use the standard Lean logical foundations in the audit. The extra
interpretation assumptions of the execution claim are listed in
[runtime semantics](runtime.md). A successful rewrite alone carries no such
execution claim.

```sh
lake env python3 scripts/m2.py --replay-only --samples 5 --record out/m2.json
```
