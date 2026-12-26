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

[Correct.lean](../Svr/Runtime/Correct.lean) now derives the simplifier's
general law from 1,300 bytes of fixed program IR and 11,628 bytes of
[canonical Rust evidence](../fixtures/m2/law.proof.rs). The independent
Lean reader reconstructs all four leaf proofs. The 12,367-byte JSON
file remains a reproducibility check on the producer. It is neither
imported by this theorem nor required alongside the Rust proof text.
`scripts/proofs.sh` regenerates both formats and compares them byte for byte.

## Measurement

The recorded [samples](../measurements/m2.json) were taken on Apple Silicon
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
