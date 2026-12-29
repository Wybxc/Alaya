# Acceptance and test cleanup

Start with the smallest check that can catch the change. Run the full suite
for changes across the execution and public API boundary. Run the commands on this page from the repository root.

| Change | First local check | Failure to investigate |
| --- | --- | --- |
| [Models or trait methods](models.md) | `cargo run --manifest-path tests/Cargo.toml --locked -p compiler-probe -- contracts`, then `cargo xtask extract` for both provider choices | Unsupported projection, wrong instance or missing resource |
| Rust type or trait binding | [`cargo xtask test compiler`](compiler.md) | Wrong concrete type, dispatch, arguments or return place |
| Runtime, MIR or visitor | `cargo xtask extract`, then `lake -d experiments/expression-transforms build Transforms.Runtime.Correct TransformProof` | Source mismatch, move fault or failed refinement |
| Mathematical proof | `lake -d tests env python3 -m tests.integration.laws.books`, then the corresponding Lean root | The author's program or closed proof differs from the installed inputs |
| Borrowing | `python3 -m tests.integration.borrowing.verify` | The client changed across providers, or an execution or resource law failed |
| Cross-crate dependency | `cargo xtask test links` | Stale evidence, public dependency, or return operand |
| Shared proof language | [Alaya's focused tests](../testing.md) | A pure inference, permission, replay or source-reading error |

## Default checks

The [workflow](../../.github/workflows/ci.yml) runs seven independent jobs.
`cargo xtask test` runs the same groups locally in sequence. Select one
group with `cargo xtask test GROUP`.

| Group | Main checks |
| --- | --- |
| `examples` | [Discover](../../tests/integration/examples/verify.py) downstream targets, require checked bodies or theorems, and [run the guides](../../tests/integration/examples/guides.py) in a new Cargo workspace. |
| `proofs` | Build Lean libraries and test roots, test Rust crates, replay authored proofs, and [trace an inline VC](../../tests/differential/programs/Inline.lean) to its release-mode CFG theorem. |
| `core` | Format and lint each workspace, compare fresh compiler data, link [borrow providers](../../tests/integration/borrowing), audit kernel dependencies and check the [recursive visitors](../../experiments/expression-transforms). |
| `links` | Link search-tree and [limits](cross-crate.md) separately, replace implementations, mutate interfaces and reject stale evidence. |
| `compiler` | Mutate typed models, calls, source branches and operands in [disposable workspaces](../../tests/differential/compiler/verify.py). |
| `regression` | Check [downstream programs](../../tests/differential/programs/verify.py), default function coverage, proof markers, permissions and [damaged artifacts](../../tests/regression/verification.py). |
| `isolation` | Check [dependency edges](../../tests/regression/layers.py), rebuild with only tool sources and run a [fresh project](../../tests/regression/isolation.py) with a separate client. |

## Refresh reviewed inputs

First run `cargo xtask test core` or `cargo xtask test links` to build
the required tools. A deliberate source change can cause the artifact
comparison at the end of the group to fail. To regenerate the corresponding
review inputs, use the relevant command from the repository root.

```sh
lake -d tests env python3 -m tests.integration.laws.books --write
lake -d tests env python3 -m tests.integration.limits.verify --write
```

Review the diff and repeat the group without `--write`. The limits test
uses the [search variants](../../tests/integration/limits/variants/enclose).
The ordinary example is checked directly with `cargo alaya`.

## What belongs in each group

Keep a direct positive example and a counterexample for each independent
claim. A true final proposition can mask an invalid intermediate step, a
wrong provider, an escaped witness or a different execution. Keep those
failures with the layer that can observe them. Check a failure's phase or
the relevant rule, avoiding complete diagnostic snapshots.

A closed implementation proof needs its program and canonical text. A proof with holes also needs an independent verifier for each
proposed answer. Lake tracks external inputs at the modules that read
them, so changing a visitor fixture leaves borrowing proofs cached.

The [comparison group](../../tests/integration/laws/corpus) covers alternate presentations, the
tree schema and additional logical witness controls. Run it for changes
to those mechanisms with `cargo xtask test comparison` or dispatch
the workflow with `extended` selected. Use [replay measurements](replay.md)
to study costs separately. Machine timings and historical reports do not
decide correctness.

When retiring a test, identify which incorrect implementation it catches.
If the same error is covered by a stronger check, remove the duplicate.
If the tested form is gone, keep any surviving invariant on current input.
Keep failures that expose different trust boundaries even if the examples
prove the same statement.
