# Acceptance and test cleanup

Start with the smallest check that can catch the change. Run both ordinary
jobs before landing changes across the execution and public API boundary.

| Change | First local check | Failure to investigate |
| --- | --- | --- |
| [Models or trait methods](models.md) | `bash scripts/extract.sh`, then `lake build Svr.Model.Visitors BorrowExperiment LimitProvider` | Unsupported projection, wrong instance or missing resource |
| Rust type or trait binding | [`bash scripts/verify.sh compiler`](compiler.md) | Wrong concrete type, dispatch, arguments or return place |
| Runtime, MIR or visitor | `bash scripts/extract.sh`, then `lake build Svr.Runtime.Correct TransformProof` | Source mismatch, move fault or failed refinement |
| Mathematical proof | `lake env python3 scripts/books.py`, then the corresponding Lean root | The author's program or closed proof differs from the installed inputs |
| Borrowing | `python3 scripts/m3.py` | The client changed across providers, or an execution or resource law failed |
| Cross-crate dependency | `bash scripts/verify.sh links` | Stale evidence, public dependency, or return operand |
| Shared proof language | [Alaya's focused tests](https://github.com/Wybxc/Alaya/blob/main/docs/testing.md) | A pure inference, permission, replay or source-reading error |

## Default checks

The [workflow](../.github/workflows/ci.yml) runs two jobs in parallel.
`bash scripts/verify.sh` runs the same pair locally in sequence.

* `core` builds the Rust tools, checks the source and model projections, installs the
  runtime and borrowing theorems and checks fresh author input. It audits
  proof dependencies and axioms, tests missing and wrong providers and
  replays the simplifier, visitor composition and provider replacement.
  The same generic trait client runs under both borrowing configurations.
* `links` builds the linker, tests private and public changes in separate
  Cargo snapshots, and checks both clients with no provider in their
  import path. The final kernel proof connects both to the actual Rust
  provider and checks its selected by-value method. See the [link checks](cross-crate.md).

The [compiler workflow](../.github/workflows/compiler.yml) runs independently
on changes to the compiler adapter or its inputs. The [pinned nightly](compiler.md)
is only needed for that check. Its isolated negative case swaps two Rust
types with the same mathematical model.

On a new checkout the focused commands use binaries from `core`. To prepare
just the proof tools, run `cargo build --locked -p alaya -p svr-examples` and
`lake build svr-proof`. After an intentional source change, regenerate the
review inputs with `lake env python3 scripts/books.py --write` or
`lake env python3 scripts/m4.py --write` for the limits crates. Inspect the
diff and build the consuming theorem. CI never rewrites these inputs.

## What belongs in each group

Keep a direct positive example and a counterexample for each independent
claim. A true final proposition can mask an invalid intermediate step, a
wrong provider, an escaped witness or a different execution. Keep those
failures with the layer that can observe them. Check a failure's phase or
the relevant rule, avoiding complete diagnostic snapshots.

The pure grammar, source construction and library examples have moved to
Alaya. The retired syntax, counts of proof lines and jobs, document copies,
identical certificate encodings and repeated demonstrations have no gate
here. One closed implementation proof needs its program and canonical
text. A proof with holes also needs an independent verifier for each
proposed answer. Lake tracks external inputs at the modules that read
them, so changing a visitor fixture leaves borrowing proofs cached.

The [comparison group](../corpus) covers alternate presentations, the
tree schema and additional logical witness controls. Run it for changes
to those mechanisms with `bash scripts/verify.sh comparison` or dispatch
the workflow with `comparison` selected. Use [replay measurements](replay.md)
to study costs separately. Machine timings and historical reports do not
decide correctness.

When retiring a test, identify which incorrect implementation it catches.
If the same error is covered by a stronger check, remove the duplicate.
If the tested form is gone, keep any surviving invariant on current input.
Keep failures that expose different trust boundaries even if the examples
prove the same statement.
